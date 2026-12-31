(* The `.qppm → .qec` pass chain.  docs/design/QPPM_TO_QEC_PASSES.md §2 and §8.

     S1 admit      Qppm_admission.prepare / select            (existing)
     S3 desugar    Lower_desugar
     S4 select     Lower_select                                QPPM core → VQEC
     S5 order      [order] below                               from VQEC live call edges
     S6 resolve    Lower_resolve                               VQEC → VQECᴿ   (def-use)
     S7 allocate   Lower_alloc                                 VQECᴿ → QEC    (storage)
     S8 assemble   [assemble] below                            declarations, headers, gates

   S5 runs after S4 because a call in the dead arm of a literal `if` is never lowered and
   must not delay its caller; VQEC marks those arms.  Each gadget is resolved once and then
   allocated; a self-recursive gadget is allocated twice, first against a zero-width stub of
   itself to measure one level, then against its solved recurrence.

   This is the production path: `Qec_lowering` compiles every program
   this chain covers with it, and falls back to `Rules1.compile` only for an optional pass the
   chain does not implement.  A multi-code layout runs here too, its gadgets
   placed by `Data_footprint`.
   On every covered input the chain produces the same file as R1 (tools/r1_corpus_oracle.ml
   --chain). *)

open Gexpr
open Qec_ast
module V = Lower_ir
open Lower_gadget
open Prepared_selection

(* The gadgets a call chain from the program body [pb] reaches. *)
let reached_gadgets (f : Qppm_ast.qppm_file) (pb : Qppm_ast.ast) : (string, unit) Hashtbl.t =
  let reached = Hashtbl.create 16 in
  let rec calls p =
    match p with
    | Qppm_ast.App (a, b) | Qppm_ast.Ite (_, a, b) ->
        calls a;
        calls b
    | Qppm_ast.ForRange (_, _, _, b)
    | Qppm_ast.ForRangeH (_, _, _, b)
    | Qppm_ast.ForRangeDown (_, _, b)
    | Qppm_ast.Cond (_, b)
    | Qppm_ast.CondNot (_, b)
    | Qppm_ast.Embed (_, b) ->
        calls b
    | Qppm_ast.Call (g, _, _) -> visit g
    | _ -> ()
  and visit g =
    if not (Hashtbl.mem reached g) then begin
      Hashtbl.replace reached g ();
      match List.find_opt (fun (h : Qppm_ast.gadget) -> h.gname = g) f.gadgets with
      | Some h -> calls h.gbody
      | None -> ()
    end
  in
  calls pb;
  reached

let rec compile_prepared (p : prepared_selection) : Rules1.result =
  let code = p.code and fam = p.fam and layout = p.layout in
  let f = Qppm_admission.source p.analysis in
  (* The selection context is never retained: each allocation attempt starts with
     fresh mutable context fields and discovers records through the existing resolver. *)
  let c =
    {
      (Lowering_context.ctx_of_code ~fam code) with
      layout;
      effects = Qppm_admission.effects p.analysis;
      call_signatures = p.call_signatures;
    }
  in
  let declared = Qppm_admission.declared p.analysis in
  let vgadgets = p.vgadgets and vbody = p.vbody in
  (* The optional VQEC passes (Optional_passes). *)
  let readout p = if Lower_readout.enabled ~layout then Lower_readout.apply ~code:c.code p else p in
  (* `fuse-fanout` under a layout: the family's code must be the ancilla code (Lower_fuse.match_fan) *)
  let family_ok family =
    match layout with
    | None -> true
    | Some fs -> (
        try Code_layout.code_for fs ~ancilla:c.code family = c.code with Code_layout.Invalid _ -> false)
  in
  (* `reset-read`: the code of the read qubit's family (the file's code without a layout) *)
  let reset_code family =
    match layout with
    | None -> Some c.code
    | Some fs -> (
        try Some (Code_layout.code_for fs ~ancilla:c.code family) with Code_layout.Invalid _ -> None)
  in
  (* `cover-fanout`: the family a block can be laid over, as `Lower_alloc` decides it at the layout *)
  let cover_ok v lo hi mask (t : Qec_ast.lfactor) =
    Alloc_covers.fan_cover ~layout ~ancilla:c.code
      {
        Qec_ast.fbinder = v;
        flo = lo;
        fhi = hi;
        fmask = mask;
        ffactor = t;
        finput = false;
        fsrc = None;
        frec = None;
      }
    <> None
  in
  let passes p =
    readout (Lower_fuse.apply ~family_ok ~one_logical:(c.code.Code.k = 1) ~reset_code ~cover_ok p)
  in
  let vgadgets =
    List.map
      (fun (g : V.gadget) ->
        Lower_fuse.current_unit := g.name;
        { g with body = passes g.body })
      vgadgets
  in
  Lower_fuse.current_unit := "program";
  let vbody = Option.map passes vbody in
  (* S5 + S6 + S7 *)
  let lg = Compile_profile.stage "qec resolve and allocate gadgets" (fun () -> order c declared vgadgets) in
  (* Diagnosis lays an unlowered gadget out on its own, from zero cursors: its reason is the
     refusal its first run meets. *)
  let reason_for (lg : lenv) (g : V.gadget) : (string * string) option =
    if find lg g.name <> None then None
    else
      match lower_body c declared lg g.body with
      | _ -> Some (g.name, "not reached by the fixpoint (internal)")
      | exception Lowering_context.Refuse1 e -> Some (g.name, e)
      | exception Gexpr.Refused e -> Some (g.name, e)
  in
  let refusals =
    Compile_profile.stage "qec diagnose refusals" (fun () -> List.filter_map (reason_for lg) vgadgets)
  in
  (* Settle each recorded reason against the final environment: a caller's re-derivation
     reads its callee's reason, and the chain can be any depth. *)
  let refusals =
    let rec settle (rs : (string * string) list) (fuel : int) =
      if fuel <= 0 then rs
      else begin
        List.iter (fun (nm, why) -> Gadget_table.note_failure nm why) rs;
        let rs' =
          Compile_profile.stage
            (Printf.sprintf "qec settle round, %d refused, fuel %d" (List.length rs) fuel)
            (fun () -> List.filter_map (reason_for lg) vgadgets)
        in
        if rs' = rs then rs' else settle rs' (fuel - 1)
      end
    in
    Compile_profile.stage "qec settle refusals" (fun () -> settle refusals (List.length f.gadgets + 1))
  in
  (let reached = Option.map (reached_gadgets f) f.prog_body in
   List.iter
     (fun (name, why) ->
       Compile_profile.note
         (Printf.sprintf "REFUSED %s%s: %s" name
            (match reached with Some r when not (Hashtbl.mem r name) -> " (unreachable)" | _ -> "")
            why))
     refusals);
  let zero : Resource_frame.t =
    { syndrome = Lit 0; physical = Lit 0; logical = Lit 0; records = Lit 0; source = Lit 0 }
  in
  let body, dr, finish =
    Compile_profile.stage "qec lower program body" (fun () ->
        match vbody with
        | None -> (Skip, drops_zero, zero)
        | Some b -> (
            match lower_body c declared lg b with
            | result -> result
            | exception Lowering_context.Refuse1 e -> refuse "program body: %s" e
            | exception Gexpr.Refused e -> refuse "program body: %s" e))
  in
  let result =
    Compile_profile.stage "qec assemble" (fun () ->
        assemble ~layout ~fam ~code ~f ~finish ~lg ~body ~dr ~refusals)
  in
  (* Unreachable gadgets under a layout.  A gadget no call chain from the program body reaches never
     runs.  Under a multi-family layout one whose operands cannot be placed (its wires are over its
     own formals, bounded by no caller) is dropped from the output, with its reason on stderr,
     instead of failing the program; it is not part of what the program executes.  Without a
     layout, or when the gadget is reachable, nothing changes. *)
  match (layout, f.prog_body) with
  | Some _, Some pb ->
      let reached = reached_gadgets f pb in
      let dead = List.filter (fun (n, _) -> not (Hashtbl.mem reached n)) result.Rules1.refusals in
      if dead = [] then result
      else begin
        List.iter
          (fun (n, why) -> Printf.eprintf "Unreachable gadget %s is not lowered and is dropped: %s\n%!" n why)
          dead;
        let names = List.map fst dead in
        {
          result with
          Rules1.refusals = List.filter (fun (n, _) -> not (List.mem n names)) result.Rules1.refusals;
          file =
            {
              result.Rules1.file with
              Qec_ast.gadgets =
                List.filter
                  (fun (g : Qec_ast.gadget) -> not (List.mem g.Qec_ast.gname names))
                  result.Rules1.file.Qec_ast.gadgets;
            };
        }
      end
  | _ -> result

(** L6: every declaration is derived from the lowered units and the final cursors. *)
and assemble ~layout ~fam ~code ~(f : Qppm_ast.qppm_file) ~(finish : Resource_frame.t) ~(lg : lenv) ~body ~dr
    ~refusals : Rules1.result =
  (* S-ACCX routing pairs read out by `dead-port-read`: per-readout complementary pairs, as R1 emits. *)
  let body = Qec_pairs.split_qec_pairs body in
  let total =
    let t = List.fold_left (fun a (l : lowered) -> drops_add a l.drops) dr lg in
    { t with Qec_ast.anc_unprepared = !Operand_lowering.unprepared_total }
  in
  let lanc_blocks = fold finish.logical in
  let prog_blocks =
    match layout with
    | Some fs -> Code_layout.block_count fs
    | None -> (
        match f.prog_qubits with
        | Some e ->
            let per = Lowering_context.data_per_block code in
            fold (Div (Add (of_gexpr e, Lit (per - 1)), Lit per))
        | None -> Lit 1)
  in
  let gadgets =
    List.map
      (fun (l : lowered) ->
        {
          Qec_ast.gname = l.name;
          gformals =
            Call_summary.declaration ~code:code.Code.name ~data_blocks:prog_blocks ~logical_blocks:lanc_blocks
              l.summary;
          gbody = Qec_pairs.split_qec_pairs l.body;
          grequires = [];
          gmagic_in = [];
          gtotals =
            {
              t_qubits = prog_blocks;
              t_bits =
                Qec_totals.max_idx (Call_summary.widths l.summary).syndrome
                  (Call_summary.widths l.summary).records;
              t_anc = (Call_summary.widths l.summary).physical;
            };
        })
      lg
  in
  (* The merged-code declarations the body actually uses, never a fixed list. *)
  let widths = Hashtbl.create 8 in
  let rec scan = function
    | Skip | Call _ -> ()
    | Stmt (MergeOp (t, _)) | Stmt (CondMerge (_, t, _)) ->
        let k = List.length t in
        if k >= 1 then Hashtbl.replace widths k ()
    | Stmt _ -> ()
    | Seq (a, b) ->
        scan a;
        scan b
    | ForRange (_, _, _, b) | Guard (_, b) -> scan b
  in
  scan body;
  List.iter (fun g -> scan g.Qec_ast.gbody) gadgets;
  let merged_decls =
    Hashtbl.fold
      (fun k () acc ->
        (match layout with
        | None -> (Code.merged_type_name code k, code.Code.name, k)
        | Some _ -> (Qec_families.merged_name k, Qec_families.operand_base, k))
        :: acc)
      widths []
    |> List.sort compare
  in
  let tot =
    {
      t_qubits = prog_blocks;
      t_bits = Qec_totals.max_idx finish.syndrome finish.records;
      t_anc = finish.physical;
    }
  in
  let result =
    {
      Rules1.file =
        {
          params = f.Qppm_ast.params;
          witness = (match f.Qppm_ast.witness_decl with Some w -> w | None -> []);
          codes =
            (match layout with
            | None -> [ code ]
            | Some fs ->
                List.sort_uniq
                  (fun a b -> compare a.Code.name b.Code.name)
                  ((code :: Code_layout.codes fs) @ Alloc_state.cover_codes ()));
          merged_decls;
          gadgets;
          prog_formals =
            (match layout with
            | None ->
                [
                  FFam (code.Code.name, prog_blocks, fam); FFam (code.Code.name, lanc_blocks, "LogicalAncilla");
                ]
            | Some fs -> Code_layout.formals fs @ [ FFam (code.Code.name, lanc_blocks, "LogicalAncilla") ]);
          prog_q = (match f.prog_qubits with Some _ -> Some prog_blocks | None -> None);
          prog_c =
            Some
              (Qec_totals.max_idx
                 (match f.prog_bits with Some e -> of_gexpr e | None -> Lit 0)
                 tot.Qec_ast.t_bits);
          prog_anc = Some tot.Qec_ast.t_anc;
          body;
          ftotals = tot;
          fsurgery = [];
        };
      recursion_contracts = List.filter_map (fun (l : lowered) -> l.recursion) lg;
      recursion_layouts =
        List.filter_map
          (fun (l : lowered) ->
            Option.map (fun report -> (report, Call_summary.widths l.summary)) l.recursion)
          lg;
      drops = total;
      refusals;
      pitched = List.sort compare (Hashtbl.fold (fun k () acc -> k :: acc) Gadget_table.pitched []);
      bounds = List.sort_uniq compare !Gadget_table.bound_obligations;
      unresolved =
        List.sort compare (Hashtbl.fold (fun k () acc -> k :: acc) Record_exports.unresolved_slots []);
    }
  in
  let result =
    match layout with
    | None -> result
    | Some fs ->
        let blocks = Code_layout.block_families fs in
        let extra = List.tl blocks |> List.map (fun b -> Var b.Code_layout.bname) in
        let rec calls = function
          | Call (name, args) -> Call (name, args @ extra)
          | Seq (a, b) -> Seq (calls a, calls b)
          | ForRange (v, lo, hi, b) -> ForRange (v, lo, hi, calls b)
          | Guard (g, b) -> Guard (g, calls b)
          | p -> p
        in
        let first = List.hd blocks in
        let formals xs =
          List.map
            (function
              | FFam (_, _, name) when name = fam -> FFam (first.bcode.name, first.bblocks, name) | x -> x)
            xs
          @ List.map
              (fun (b : Code_layout.block_family) -> FFam (b.bcode.name, b.bblocks, b.bname))
              (List.tl blocks)
        in
        let file =
          {
            result.file with
            body = calls result.file.body;
            gadgets =
              List.map
                (fun g -> { g with gformals = formals g.gformals; gbody = calls g.gbody })
                result.file.gadgets;
          }
        in
        let inferred =
          Compile_profile.stage "qec assemble: totals" (fun () ->
              Qec_totals.totals_env file.gadgets file.body)
        in
        let declared = Option.value file.prog_c ~default:file.ftotals.t_bits in
        {
          result with
          file =
            { file with ftotals = { file.ftotals with t_bits = Qec_totals.max_idx declared inferred.t_bits } };
        }
  in
  (match
     Compile_profile.stage "qec assemble: admit families" (fun () ->
         match layout with
         | None -> Result.map (fun _ -> ()) (Qec_data_capacity.admit result.file)
         | Some _ -> (
             try
               ignore (Qec_families.admit ~allow_default:false result.file);
               Ok ()
             with Qec_families.Invalid message -> Error message))
   with
  | Ok _ -> ()
  | Error message -> refuse "%s" message);
  (* the unproved layout obligations, as `requires` conjuncts (Qec_families.carry_obligations) *)
  let result =
    match layout with
    | None -> result
    | Some _ ->
        Compile_profile.stage "qec assemble: carry obligations" (fun () ->
            { result with file = (Qec_families.carry_obligations result.file).Qec_families.file })
  in
  (match
     Compile_profile.stage "qec assemble: global capacity" (fun () ->
         Qec_global_capacity.validate result.file)
   with
  | Ok () -> ()
  | Error message -> refuse "%s" message);
  (match
     Compile_profile.stage "qec assemble: scalar scope" (fun () -> Qec_scalar_scope.validate result.file)
   with
  | Ok () -> ()
  | Error message -> refuse "%s" message);
  result

(** One admitted-source attempt, retaining the existing uncached entry point. *)
let compile_analyzed ?fam ?layout code analysis =
  compile_prepared (prepare_analyzed ?fam ?layout code analysis)

(** Public entry, same contract as `Rules1.compile`. *)
let compile ?fam ?layout code source =
  let run () =
    (* a gadget two families need is cloned, one copy per family (Clone_by_family); unchanged otherwise *)
    let source =
      match layout with
      | Some fs ->
          let cloned, log =
            try Compile_profile.stage "layout clone families" (fun () -> Clone_by_family.apply fs source)
            with Clone_by_family.Refused why -> refuse "%s" why
          in
          List.iter (Printf.eprintf "Clone by family: %s\n%!") log;
          cloned
      | None -> source
    in
    let analysis = try Qppm_admission.prepare source with Qppm_admission.Refused why -> refuse "%s" why in
    let prepared = ref None in
    Rules1.with_source_register (fun () ->
        try
          match layout with
          | None -> compile_analyzed ?fam code analysis
          | Some _ ->
              let p =
                match !prepared with
                | Some p ->
                    Compile_profile.stage "qec reuse selection" (fun () -> restore_selection p);
                    p
                | None ->
                    let p = prepare_analyzed ?fam ?layout code analysis in
                    (* A failed prelude is never cached.  First-attempt reset ordering
                   remains in prepare_analyzed; only later attempts replay it. *)
                    prepared := Some p;
                    p
              in
              compile_prepared p
        with Lowering_context.Refuse1 why ->
          refuse "%s" (Qppm_hygiene.source_diagnostic source (Qppm_admission.source analysis) why))
  in
  match layout with None -> run () | Some _ -> Gexpr.with_physical_fold_cache run

(** The program body's VQEC as L3 and L4 produce it inside [compile], for fragment censuses
    (tools/r1_corpus_oracle.ml --census). [None] for a file without a body. *)
let body_vqec ?(fam = "LogicData") (code : Code.block) (source : Qppm_ast.qppm_file) : V.prog option =
  let analysis = Qppm_admission.prepare source in
  let selected = Qppm_admission.select code analysis in
  let code = Qppm_admission.selected_code selected in
  let f = Qppm_admission.source (Qppm_admission.selected_source selected) in
  let c = Lowering_context.ctx_of_code ~fam code in
  Option.map
    (fun b -> Lower_select.select (selection_env c ~gadget:false) (Lower_desugar.desugar b))
    f.prog_body

(** Every gadget's VQEC, as [compile] selects it (for fragment censuses). *)
let gadgets_vqec ?(fam = "LogicData") (code : Code.block) (source : Qppm_ast.qppm_file) : V.gadget list =
  let analysis = Qppm_admission.prepare source in
  let selected = Qppm_admission.select code analysis in
  let code = Qppm_admission.selected_code selected in
  let f = Qppm_admission.source (Qppm_admission.selected_source selected) in
  let c = Lowering_context.ctx_of_code ~fam code in
  List.map (select_gadget c) f.gadgets
