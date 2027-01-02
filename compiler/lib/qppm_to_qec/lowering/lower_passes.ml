(* The `.qppm → .qec` pass chain.  docs/design/QPPM_TO_QEC_PASSES.md §2 and §8.

     S1 admit      Qppm_admission.prepare / select            (existing)
     S3 desugar    Lower_desugar
     S4 select     Lower_select                                QPPM core → VQEC
     S5 order      Lower_gadget.order                          from VQEC live call edges
     S6 resolve    Lower_resolve                               VQEC → VQECᴿ   (def-use)
     S7 allocate   Lower_alloc                                 VQECᴿ → QEC    (storage)
     S8 assemble   File_assembly                               declarations, headers, gates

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

open Qec_ast
module V = Lower_ir
open Lower_gadget
open Prepared_selection

(* The optional VQEC passes (`Optional_passes`) on a body. *)
let optional_passes ~layout ~(code : Code.block) (body : V.prog) : V.prog =
  (* the code of a family's blocks; of any family without a layout *)
  let code_of family =
    match layout with
    | None -> Some code
    | Some families -> (
        try Some (Code_layout.code_for families ~ancilla:code family) with Code_layout.Invalid _ -> None)
  in
  (* `cover-fanout`: the family a block can be laid over, as `Lower_alloc` decides it at the layout *)
  let cover_ok fbinder flo fhi fmask ffactor =
    Alloc_covers.fan_cover ~layout ~ancilla:code
      { fbinder; flo; fhi; fmask; ffactor; finput = false; fsrc = None; frec = None }
    <> None
  in
  let fused =
    Lower_fuse.apply (* `fuse-fanout`: the family's code must be the ancilla code (`Lower_fuse.match_fan`) *)
      ~family_ok:(fun family -> code_of family = Some code)
      ~one_logical:(code.k = 1) ~reset_code:code_of ~cover_ok body
  in
  if Lower_readout.enabled ~layout then Lower_readout.apply ~code fused else fused

(* Under a layout, [result] without the gadgets that could not be lowered and that no call from the program body
   reaches: their wires are over their own formals, which no caller bounds, and they never run. Each is named on
   stderr. *)
let without_unreached ~(reached : string -> bool) (result : Lowered_file.result) : Lowered_file.result =
  let dead, refusals = List.partition (fun (name, _) -> not (reached name)) result.refusals in
  List.iter
    (fun (name, why) -> Printf.eprintf "Unreachable gadget %s is not lowered and is dropped: %s\n%!" name why)
    dead;
  let gadgets = List.filter (fun (g : gadget) -> not (List.mem_assoc g.gname dead)) result.file.gadgets in
  { result with refusals; file = { result.file with gadgets } }

let compile_prepared (p : prepared_selection) : Lowered_file.result =
  let program = p.program in
  let source = Admitted_program.source program and declared = Qppm_admission.declared program.analysis in
  (* Each attempt begins with a fresh context, and resolution finds the records again. *)
  let c = Admitted_program.context program in
  let passes = optional_passes ~layout:program.layout ~code:c.code in
  let vgadgets =
    List.map
      (fun (g : V.gadget) ->
        Lower_fuse.current_unit := g.name;
        { g with body = passes g.body })
      p.vgadgets
  in
  Lower_fuse.current_unit := "program";
  let vbody = Option.map passes p.vbody in
  let lg = Compile_profile.stage "qec resolve and allocate gadgets" (fun () -> order c declared vgadgets) in
  let refusals =
    Compile_profile.stage "qec diagnose refusals" (fun () ->
        Gadget_table.refusals vgadgets
          ~name:(fun (g : V.gadget) -> g.name)
          ~lowered:(fun name -> find lg name <> None)
          ~lower:(fun g -> ignore (lower_body c declared lg g.body)))
  in
  let reached =
    match source.prog_body with
    | None -> fun _ -> true
    | Some body ->
        let names = Qppm_call_scope.reached_gadgets source body in
        fun name -> Qppm_call_scope.Names.mem name names
  in
  List.iter
    (fun (name, why) ->
      Compile_profile.note
        (Printf.sprintf "REFUSED %s%s: %s" name (if reached name then "" else " (unreachable)") why))
    refusals;
  let text, lost, finish =
    Compile_profile.stage "qec lower program body" (fun () ->
        match vbody with
        | None -> (Skip, drops_zero, Resource_frame.zero)
        | Some body -> (
            match lower_body c declared lg body with
            | lowered -> lowered
            | exception (Lowering_context.Refuse1 why | Gexpr.Refused why) -> refuse "program body: %s" why))
  in
  let result =
    Compile_profile.stage "qec assemble" (fun () ->
        (* the routing pairs that `dead-port-read` reads out: a complementary pair for each readout *)
        let split = Qec_pairs.split_qec_pairs in
        let units =
          List.map
            (fun (l : lowered) : File_assembly.unit_ ->
              {
                name = l.name;
                summary = l.summary;
                body = split l.body;
                drops = l.drops;
                recursion = l.recursion;
              })
            lg
        in
        File_assembly.assemble program ~covers:(Alloc_state.cover_codes ()) ~refusals units
          { text = split text; lost; finish })
  in
  if program.layout = None then result else without_unreached ~reached result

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

(* The source that admission selects for [code], and a context to lower it in, for fragment censuses. *)
let census_start ~fam code source =
  let code, analysis = Admitted_program.select code (Qppm_admission.prepare source) in
  (Qppm_admission.source analysis, Lowering_context.ctx_of_code ~fam code)

(** The program body's VQEC as L3 and L4 produce it inside [compile] (tools/r1_corpus_oracle.ml --census).
    [None] for a file without a body. *)
let body_vqec ?(fam = "LogicData") (code : Code.block) (source : Qppm_ast.qppm_file) : V.prog option =
  let source, c = census_start ~fam code source in
  Option.map
    (fun body -> Lower_select.select (selection_env c ~gadget:false) (Lower_desugar.desugar body))
    source.prog_body

(** Every gadget's VQEC, as [compile] selects it. *)
let gadgets_vqec ?(fam = "LogicData") (code : Code.block) (source : Qppm_ast.qppm_file) : V.gadget list =
  let source, c = census_start ~fam code source in
  List.map (select_gadget c) source.gadgets
