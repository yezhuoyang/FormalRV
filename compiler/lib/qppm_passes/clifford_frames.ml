(* `clifford-frames` (.qppm -> .qppm, optional): the compile-time Clifford frame of Pauli-based computation in each
   gadget body (`Pbc_frame`, docs/design/CLIFFORD_FRAME_PBC.md, stage 1).  An unconditional quarter rotation (a
   CNOT's three, an S) is not executed: later measurements, rotations and frames are measured conjugated by it,
   and what is left is flushed at the body's exit, a call or a loop, synthesized from the tableau with at most as
   many quarters.  Distinct wires come from each gadget's `requires`.

   CainXu2026 F11 ("Cliffords are pushed to the end and turn later measurements into heavier products"): the
   frame here is per gadget and flushed at its boundaries, which is the part the paper's construction needs from
   the compiler; a frame across calls and loops is stage 2 of the design note and not built.  `Pbc_frame` is
   checked by its own cases (analysis/system_sensitivity/beverland_psspc_test); this pass adds the state
   vector on CainXu2026's gadgets (compiler/test/qppm_passes/clifford_frames_tests.ml).  Not proved in Lean as a traversal
   (FrameConjugation.lean proves the identities). *)
open Qppm_ast

let enabled () = !(Optional_passes.clifford_frames.cell) || !(Optional_passes.frame_families.cell)

type result = {
  file : qppm_file;
  report : Frame_quarters.report;
  refused : (string * string) list;
  exports : (string * int) list;
  copies : (string * string) list;
}

let apply ~(source : string) (file : qppm_file) : result =
  let families = !(Optional_passes.frame_families.cell) in
  let contracts = !(Optional_passes.frame_contracts.cell)
  and entries = !(Optional_passes.frame_entries.cell) in
  let pre = Requires.of_qppm_text source in
  let report = ref Frame_quarters.empty_report and refused = ref [] in
  let first = match file.gadgets with g :: _ -> g.gname | [] -> "program" in
  (* one body's pass; `frame-contracts` and `frame-entries` are Frame_contracts.across, as in the PSSPC generator *)
  let pass ~name ~copy ~(crossing : Frame_contracts.crossing option) ~export ~initial body =
    if (not copy) && name = first then (
      report := Frame_quarters.empty_report;
      refused := []);
    let clauses = Option.value ~default:[] (List.assoc_opt name pre) in
    let distinct = Frame_quarters.distinct_from_requires clauses in
    let bounds = Code_layout.facts_of_requires clauses in
    let import = Option.map (fun (c : Frame_contracts.crossing) -> c.import) crossing
    and entry = Option.map (fun (c : Frame_contracts.crossing) -> c.entry) crossing in
    (* with contracts the program keeps no final frame: it would act after the program's last operation and change
       no record, and materializing it would refuse every export it holds *)
    let discard_final_quantum = contracts && name = "program" in
    match
      Pbc_frame.apply_generated ~distinct ~bounds ~families ~discard_final_quantum ?import ?entry ?export
        ~initial body
    with
    | body, r ->
        if not copy then report := Frame_quarters.combine !report r;
        body
    | exception Frame_quarters.Refused why when not copy ->
        refused := (name, why) :: !refused;
        body
  in
  let crossed =
    Frame_contracts.across ~contracts ~entries ~gadgets:file.gadgets ~pass
      (List.map (fun (g : gadget) -> (g.gname, g.gbody)) file.gadgets
      @ if contracts then Option.fold ~none:[] ~some:(fun b -> [ ("program", b) ]) file.prog_body else [])
  in
  let n = List.length file.gadgets in
  let gadgets =
    List.mapi (fun i (g : gadget) -> { g with gbody = List.nth crossed.bodies i }) file.gadgets
    @ crossed.copies
  in
  let prog_body =
    if contracts then Option.map (fun _ -> List.nth crossed.bodies n) file.prog_body else file.prog_body
  in
  {
    file = { file with gadgets; prog_body };
    report = !report;
    refused = List.rev !refused;
    exports = crossed.exports;
    copies = crossed.copy_of;
  }
