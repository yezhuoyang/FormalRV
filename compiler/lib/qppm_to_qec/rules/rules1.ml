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

include Lowered_file

(* The state of this rule table. The mark and frame counters go on: their ids name guarded ports across the compiles of
   one process, and an id used again would meet a stale one (`recursive_record_context`). They are never printed. *)
let reset_state () =
  forget_last_attempt ();
  guard_stack := [];
  Hashtbl.reset guarded_marks;
  cur_frame := 0;
  List.iter
    (fun tally -> tally := 0)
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
    ]

let compile_analyzed ?(fam = "LogicData") ?plans ?layout (code : Code.block)
    (analysis : Qppm_admission.analyzed) : result =
  let code, analysis = Admitted_program.select code analysis in
  if layout <> None then begin
    Code_layout.reset_obligations ();
    if plans <> None then refuse "multi-code layout has no native-plan proof exporter yet"
  end;
  let program = Admitted_program.check ~fam ?layout code analysis in
  reset_state ();
  let source = Admitted_program.source program and declared = Qppm_admission.declared analysis in
  let c = Admitted_program.context program in
  let gadgets = source.gadgets in
  let lg = lower_to_fix ?plans c declared gadgets (List.length gadgets + 1) [] in
  let refusals =
    Gadget_table.refusals gadgets
      ~name:(fun (g : Qppm_ast.gadget) -> g.gname)
      ~lowered:(fun name -> lenv_find lg name <> None)
      ~lower:(fun g ->
        (* a copy of the context, whose every field holds an immutable value *)
        let probe = { c with depth = c.depth } in
        ignore (with_frame (fun () -> lower_in probe declared lg 0 g.gbody)))
  in
  let text, lost =
    match source.prog_body with
    | None -> (Skip, drops_zero)
    | Some body -> (
        let capture = Option.map (fun emit -> emit None) plans in
        match lower_in ?capture c declared lg 0 body with
        | text, lost, _ -> (Qec_pairs.split_qec_pairs text, lost)
        | exception (Refuse1 why | Gexpr.Refused why) -> refuse "program body: %s" why)
  in
  let units =
    List.map
      (fun (l : lowered) : File_assembly.unit_ ->
        { name = l.lname; summary = l.lsummary; body = l.lbody; drops = l.ldrops; recursion = l.lrecursion })
      lg
  in
  File_assembly.assemble program ~refusals units { text; lost; finish = resource_cursors c }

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
