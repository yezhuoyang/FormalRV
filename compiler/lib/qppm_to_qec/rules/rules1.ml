(* Rule table R1 :  .qppm  →  .qec

   Every constructor of the OCaml QPPM AST has a row or a
   named refusal.  There is no catch-all — a catch-all is what lets a new
   constructor lower to `Skip`, costing nothing, the day it is added.

     R1.1  nop            → Skip
     R1.2  app            → mk_seq (skip-absorbing)
     R1.3  forRange       → ForRange, same binder, same bounds, body once
     R1.4  forRangeH      → ForRange (same: foldr and foldl give the same trips)
     R1.5  forRangeDown   → ascending nest + one-trip binder, order-faithful
     R1.6  ite            → Iverson-bracketed one-trip loops
     R1.7  call           → Call — one node, never inlined
     R1.8  cond           → complete Guard body, or direct CondFrame
     R1.9  measP          → the scoped surgery block
     R1.10 meas           → canonical singleton Z surgery
     R1.11 prepMagic T/CCZ→ explicit allocation and encoded Magic delivery
     R1.12 prepMagic Y+   → explicit allocation and stabilizer-state preparation
     R1.13 ppmRot         → retained PpmRot with its resource fields
     R1.14 frameP         → Frame
     R1.15 frameC         → REFUSED: the OCaml representation omits its signed angle
     R1.16 gate | rot     → REFUSED: requires gate-to-PPM lowering first
     R1.17 embed          → checked data placement, preserving child control structure

   FormalRV/Compile/README.md documents the proof boundary: CanonicalProduct
   and CanonicalSurgery verify local constructions, not an executable mirror
   of this complete OCaml lowering. *)

open Gexpr
open Qppm_ast
open Qec_ast
open Lowering_context
open Record_exports
open Operand_lowering
open Measurement_lowering
open Gadget_table
open Fused_two_qubit
open Fused_fanout
open Fused_ccz
open Ccz_lowering
open Fused_toffoli
open Statement_lowering
open Gadget_lowering

(* The entry point.  Returns the ledger: A6's rule is that a drop
   which is not counted is the defect, and this is the only signature that
   returns the count. *)

type result = {
  file : qec_file;
  recursion_contracts : Recursive_contract.report list;
  recursion_layouts : (Recursive_contract.report * Recursive_contract.resources) list;
  drops : drops;
  refusals : (string * string) list (* gadget name, reason *);
  pitched : string list (* loops laid out at a bound, not their width *);
  bounds : bound_obligation list;
  unresolved : string list;
}
(* guards whose producer is in another unit *)

let compile_analyzed ?(fam = "LogicData") ?plans ?layout (code : Code.block)
    (analysis : Qppm_admission.analyzed) : result =
  let selected =
    try Qppm_admission.select code analysis with Qppm_admission.Refused why -> refuse "%s" why
  in
  let code = Qppm_admission.selected_code selected in
  let analysis = Qppm_admission.selected_source selected in
  let f = Qppm_admission.source analysis in
  Option.iter
    (fun fs ->
      Code_layout.reset_obligations ();
      (try
         Code_layout.validate fs;
         Code_layout.validate_width ~params:f.Qppm_ast.params fs f.prog_qubits
       with Code_layout.Invalid s -> refuse "%s" s);
      List.iter
        (fun (family : Code_layout.family) ->
          if family.code.name = code.name && family.code <> code then
            refuse "layout: code %s conflicts with the selected ancilla code" code.name)
        fs;
      if plans <> None then refuse "multi-code layout has no native-plan proof exporter yet")
    layout;
  let fam = match layout with Some (_ :: _ as fs) -> Code_layout.data_family fs | _ -> fam in
  if String.equal fam "LogicalAncilla" then
    refuse
      "data family `LogicalAncilla` aliases the reserved magic-state family; choose a distinct data family";
  let call_signatures =
    try
      ignore (Call_summary.signature ~parameters:[] ~data_family:fam ~logical_family:"LogicalAncilla");
      List.map
        (fun (g : Qppm_ast.gadget) ->
          ( g.gname,
            Call_summary.signature ~parameters:g.gparams ~data_family:fam ~logical_family:"LogicalAncilla" ))
        f.gadgets
    with Call_summary.Refused why -> refuse "%s" why
  in
  let wf = Code.check_wf code in
  if not wf.Code.wf_ok then
    refuse "declared stabilizer code is not well formed: %s" (String.concat "; " wf.Code.wf_notes);
  unprepared_total := 0;
  (* The failure table is process-global, so a second job in the same process
     would inherit the first's stale reasons.  Cleared per compile. *)
  Hashtbl.reset failed;
  Hashtbl.reset pitched;
  guard_stack := [];
  Hashtbl.reset guarded_marks;
  cur_frame := 0;
  (* a second compile in one process (prepare_qec lowers twice for --opt surgery-windows) reports its own fusion
     tallies. The mark and frame counters are not restarted: their ids name guarded ports across compiles, and
     a restarted id would meet a stale one (recursive_record_context); they are never printed. *)
  List.iter
    (fun r -> r := 0)
    [
      reset_read_count;
      reset_read_obligations;
      fused_cx_count;
      fused_cz_count;
      fused_cx_obligations;
      fused_hcxh_count;
      fused_cx_pair_count;
      fused_fanout_count;
      fused_ccz_count;
      fused_h_count;
      autoccz_count;
      fused_toffoli_count;
    ];
  bound_obligations := [];
  Hashtbl.reset unresolved_slots;
  let c =
    { (ctx_of_code ~fam code) with layout; effects = Qppm_admission.effects analysis; call_signatures }
  in
  let declared = Qppm_admission.declared analysis in
  (* Lower every gadget we can; record by name the ones we cannot. *)
  let lg = lower_to_fix ?plans c declared f.gadgets (List.length f.gadgets + 1) [] in
  (* A diagnosis must not move the program.  `lower_in` mutates its context
     — `syn_next`, `anc_next`, `lanc_next`, `c_next`, `blk_next`, `anc_env` all
     advance as the body is walked — and the re-derivations below exist only to
     recover a refused gadget's reason.  Running them on `c`, the program's own
     context, would advance the program's cursors by a body that is not in the program:
     a refusal raises part way through, so `c` would be left holding whatever prefix of
     the refused gadget had already been laid out, and every band of the program
     body lowered afterwards would start at that offset.  Silently, because the refused
     gadget's numbers look like plausible ones.
     `probe ()` is a throwaway copy.  Every field of `ctx` holds an immutable
     value (`idx`, a list, an int), so `{ c with ... }` is a full snapshot and no
     mutation of the copy can reach `c`.  `depth` is the one immutable field, so
     it is what re-binds. *)
  let probe () = { c with depth = c.depth } in
  let reason_for (lg : lenv) (g : Qppm_ast.gadget) : (string * string) option =
    if lenv_find lg g.gname <> None then None
    else
      match with_frame (fun () -> lower_in (probe ()) declared lg 0 g.gbody) with
      | _ -> Some (g.gname, "not reached by the fixpoint (internal)")
      | exception Refuse1 e -> Some (g.gname, e)
      | exception Gexpr.Refused e -> Some (g.gname, e)
  in
  let refusals = List.filter_map (reason_for lg) f.gadgets in
  (* The reason a caller reports must be the callee's *final* reason, not a
     transient one.  `failed` is written during `lower_to_fix`, one entry per
     gadget per pass, and a gadget is visited in declaration order — so a caller
     declared before its callee always reads the callee's previous-pass reason.
     On `GroverLegacy` that would make the report say "the call graph is CYCLIC" about
     `andChain`, a gadget that lowers perfectly well, while the actual obstacle
     — `!rev!andChain` at GroverLegacy.qppm:51, the only `!rev!` site in the whole
     corpus — has a dedicated arm two hundred lines up.
     A wrong diagnosis is worse than none: it sends the
     reader to a gadget that is fine.

     `refusals` above is the re-derived reason for each unlowered gadget, taken
     against the final environment, so seeding the table from it makes every
     recorded reason the settled one.  Iterated to a fixpoint because a caller's
     re-derivation reads its callee's entry, and the chain can be any depth. *)
  let refusals =
    let rec settle (rs : (string * string) list) (fuel : int) =
      if fuel <= 0 then rs
      else begin
        List.iter (fun (nm, why) -> note_failure nm why) rs;
        (* Same throwaway context: this loop runs up to |gadgets|+1 times, so on
           `c` it would multiply the cursor pollution above by the fuel. *)
        let rs' = List.filter_map (reason_for lg) f.gadgets in
        if rs' = rs then rs' else settle rs' (fuel - 1)
      end
    in
    settle refusals (List.length f.gadgets + 1)
  in
  let body, dr =
    match f.prog_body with
    | None -> (Skip, drops_zero)
    | Some b -> (
        let capture = Option.map (fun emit -> emit None) plans in
        match lower_in ?capture c declared lg 0 b with
        | p, d, _ -> (Qec_pairs.split_qec_pairs p, d)
        | exception Refuse1 e -> refuse "program body: %s" e
        | exception Gexpr.Refused e -> refuse "program body: %s" e)
  in
  let total =
    let t = List.fold_left (fun a l -> drops_add a l.ldrops) dr lg in
    { t with Qec_ast.anc_unprepared = !unprepared_total }
  in
  (* How many encoded ancilla blocks the program brought online - the cursor's final
     value, exactly as every other declared total is taken from its allocator. *)
  let lanc_blocks = fold c.lanc_next in
  (* Round the declared logical width up to whole code blocks, including k > 1. *)
  let prog_blocks =
    match layout with
    | Some fs -> Code_layout.block_count fs
    | None -> (
        match f.prog_qubits with
        | Some e ->
            let per = data_per_block code in
            fold (Div (Add (of_gexpr e, Lit (per - 1)), Lit per))
        | None -> Lit 1)
  in
  (* Headers declare capacities, not the number of syntactically distinct address
     expressions. A loop over data[i] has one expression but can use every block.
     Use the typed data-family capacity and the actual allocation cursors. *)
  let gadgets =
    List.map
      (fun l ->
        {
          Qec_ast.gname =
            l.lname
            (* The last two formals are typed registers - the data blocks and
                   the encoded ancillas - and each prints as `<Type>[N] <name>`. *);
          gformals =
            Call_summary.declaration ~code:code.Code.name ~data_blocks:prog_blocks ~logical_blocks:lanc_blocks
              l.lsummary;
          gbody = l.lbody;
          grequires = [];
          gmagic_in = [];
          gtotals =
            {
              t_qubits = prog_blocks;
              t_bits =
                Qec_totals.max_idx (Call_summary.widths l.lsummary).syndrome
                  (Call_summary.widths l.lsummary).records;
              t_anc = (Call_summary.widths l.lsummary).physical;
            };
        })
      lg
  in
  (* The merged-block declarations the body actually uses.  Derived from the
     program, never a fixed list: a `merged3` that no merge produces is a code
     block declared for nothing. *)
  let widths = Hashtbl.create 8 in
  let batches = Hashtbl.create 4 in
  let rec scan = function
    | Skip | Call _ -> ()
    | Stmt (MergeBatch (ts, Some _)) -> Hashtbl.replace batches (List.length ts) ()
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
        (* k - 1 logicals, matching the merge site.  Declared and emitted must
           agree or the block a merge binds is not the block `codes:` declares. *)
        (match layout with
        | None -> (Code.merged_type_name code k, code.Code.name, k)
        | Some _ -> (Qec_families.merged_name k, Qec_families.operand_base, k))
        :: acc)
      widths []
    |> (fun l ->
    Hashtbl.fold (fun t () acc -> (Printf.sprintf "batch%d" t, code.Code.name, t) :: acc) batches l)
    |> List.sort compare
  in
  (* The header must declare enough, and the source's number is not enough.

     `.qppm` writes `program[q: 3, c: 3]`: three classical bits, meaning three outcome slots -
     the algorithm's answers.  The compiled body also writes syndrome, 48 bits per call site,
     into the same declared width.  The reader checks the header against what the body writes
     and refuses a file whose header says `c: 3` while the body writes syndrome up to bit 48 -
     a correct complaint about a header that under-declares by a factor of sixteen.

     So the emitted header declares the max of the source's own number and the computed total.
     Over-declaring is the safe direction for a bound whose job is to contain indices; under-
     declaring is a program whose registers do not hold what it writes.

     The same applies to `anc`: the body allocates ancilla patches at every merge. *)
  let tot = { t_qubits = prog_blocks; t_bits = Qec_totals.max_idx c.syn_next c.c_next; t_anc = c.anc_next } in
  let result =
    {
      file =
        {
          (* carried from the `.qppm`, not invented: the source declares its own parameters
           and its own legal point, and both must survive to the layer that prices them *)
          params = f.Qppm_ast.params;
          witness = (match f.Qppm_ast.witness_decl with Some w -> w | None -> []);
          codes =
            (match layout with
            | None -> [ code ]
            | Some fs ->
                List.sort_uniq (fun a b -> compare a.Code.name b.Code.name) (code :: Code_layout.codes fs));
          merged_decls;
          gadgets
          (* `Surface[N] Q`, not `Q[1] Q`: the first slot is the code type the `codes:` section
         declares, and the count is the program's logical width. *)
          (* The encoded ancilla is declared, with its code: the QEC type of every logical
         ancilla in use is declared.  Without it the
         header says what code the data is in and leaves the reader to guess what the
         magic factory emits into - and `merge_anc_band` would price the corridor
         with the data code's distance for want of anywhere else to look. *);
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
      recursion_contracts = List.filter_map (fun l -> l.lrecursion) lg;
      recursion_layouts =
        List.filter_map
          (fun l -> Option.map (fun report -> (report, Call_summary.widths l.lsummary)) l.lrecursion)
          lg;
      drops = total;
      refusals;
      pitched = List.sort compare (Hashtbl.fold (fun k () acc -> k :: acc) pitched []);
      bounds = List.sort_uniq compare !bound_obligations;
      unresolved = List.sort compare (Hashtbl.fold (fun k () acc -> k :: acc) unresolved_slots []);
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
        (* Match the conservative bound recovered from the printed QEC. This keeps
       direct and separate-stage mapped compilation reproducible, including loops. *)
        let inferred = Qec_totals.totals_env file.gadgets file.body in
        let declared = Option.value file.prog_c ~default:file.ftotals.t_bits in
        {
          result with
          file =
            { file with ftotals = { file.ftotals with t_bits = Qec_totals.max_idx declared inferred.t_bits } };
        }
  in
  (match
     match layout with
     | None -> Result.map (fun _ -> ()) (Qec_data_capacity.admit result.file)
     | Some _ -> (
         try
           ignore (Qec_families.admit result.file);
           Ok ()
         with Qec_families.Invalid message -> Error message)
   with
  | Ok _ -> ()
  | Error message -> refuse "%s" message);
  (* the unproved layout obligations, as `requires` conjuncts (Qec_families.carry_obligations) *)
  let result =
    match layout with
    | None -> result
    | Some _ -> { result with file = (Qec_families.carry_obligations result.file).Qec_families.file }
  in
  (match Qec_global_capacity.validate result.file with Ok () -> () | Error message -> refuse "%s" message);
  (* Close the emitted scalar interface before publishing the `.qec`, by the
     admission the staged compiler applies, including dormant branches and service
     quantities. *)
  (match Qec_scalar_scope.validate result.file with Ok () -> () | Error message -> refuse "%s" message);
  result

(* Public source compilation always crosses the admission/analysis boundary. *)
let with_source_register (run : unit -> 'a) : 'a =
  let widen () =
    let wanted = List.filter (fun r -> not (List.mem r !store_regs)) !store_wanted in
    store_regs := List.sort_uniq compare (!store_regs @ wanted);
    wanted <> []
  in
  let rec go () =
    store_wanted := [];
    match run () with
    | result -> if widen () then go () else result
    | exception e -> if widen () then go () else raise e
  in
  (* FORMALRV_KEEP_RECORDS=C[,M]: the registers a program is known to need kept, from the start: the
     artifact the retries would reach, without the first attempt (IonQ's GCD record, read by its
     division and multiplication, needs C; its first attempt takes hours) *)
  store_regs :=
    List.filter_map
      (fun r ->
        match String.trim r with "C" | "c" -> Some Qppm_ast.C | "M" | "m" -> Some Qppm_ast.M | _ -> None)
      (String.split_on_char ',' (Option.value ~default:"" (Sys.getenv_opt "FORMALRV_KEEP_RECORDS")));
  Fun.protect
    ~finally:(fun () ->
      store_regs := [];
      store_wanted := [])
    go

(* Public source compilation always crosses the admission/analysis boundary. *)
let compile ?fam ?plans ?layout code source =
  (* No call is ever inlined: a gadget reads only its own records. *)
  let analysis = try Qppm_admission.prepare source with Qppm_admission.Refused why -> refuse "%s" why in
  let run () =
    try compile_analyzed ?fam ?plans ?layout code analysis
    with Refuse1 why ->
      refuse "%s" (Qppm_hygiene.source_diagnostic source (Qppm_admission.source analysis) why)
  in
  with_source_register run
