(* Quarters that together make a Pauli are recognized as one, also when they are not adjacent. *)

open Formalrv_compile
open Gexpr
open Qppm_ast
open Psspc_checks

let () =
  let z = quarter [ factor Z 0 ] and x = quarter [ factor X 0 ] in
  let exposed, _, _ =
    Ppmc.rots_to_ppm_from (Lit 0) (Lit 0) [ z.rotation; x.rotation; x.rotation; z.rotation ]
  in
  let first, _ = Pbc_frame.apply_generated exposed in
  let repeated = Beverland_psspc.transform (source exposed) in
  check "a nonadjacent Pauli frame is recognized directly at its boundary"
    (Passes.flat first = FrameP [ factor X 0 ]
    && Beverland_psspc.remaining_quarters repeated = 0
    && List.assoc "program" repeated.frame_passes = 1
    && Passes.flat (Option.get repeated.transformed.prog_body) = FrameP [ factor X 0 ]);
  check "single-pass Pauli recovery counts eliminated capsules without revisiting them"
    (repeated.frame_report.absorbed = 4
    && repeated.cumulative_frame_report.absorbed = 4
    && repeated.frame_report.materialized = 0
    && repeated.cumulative_frame_report.materialized = 0);
  List.iter
    (fun axis ->
      let q = quarter axis in
      let rotations = [ z.rotation; q.rotation; q.rotation; z.rotation ] in
      let body, _, _ = Ppmc.rots_to_ppm_from (Lit 0) (Lit 0) rotations in
      let pending =
        List.rev_map (fun rotation -> Frame_quarters.{ rotation; original = Nop; ctx = Plain }) rotations
      in
      check "signed generator images recover the full one- or two-wire Pauli"
        (Frame_quarters.pauli_frame pending = Some axis);
      let output, report = Pbc_frame.apply_generated (seq_all [ body; Call ("opaque", [], MapId) ]) in
      check "Pauli recovery retains an unknown call after the exact correction"
        (Passes.flat output = seq_all [ FrameP axis; Call ("opaque", [], MapId) ]
        && report.materialized = 0 && report.cancelled = 4))
    [ [ factor Y 0 ]; [ factor X 0; factor X 1 ] ];
  let unknown_a = { (factor Z 0) with qubit = Var "unknown_a" }
  and unknown_b = { (factor X 0) with qubit = Var "unknown_b" } in
  check "Pauli recovery refuses an unresolved alias instead of identifying names"
    (Frame_quarters.pauli_frame
       [ quarter [ unknown_a ]; quarter [ unknown_b ]; quarter [ unknown_b ]; quarter [ unknown_a ] ]
    = None);
  check "a genuine Hadamard frame is not mistaken for a Pauli"
    (Frame_quarters.pauli_frame
       (List.rev_map
          (fun rotation -> Frame_quarters.{ rotation; original = Nop; ctx = Plain })
          (Ppmc.h_rots_sym (Lit 0)))
    = None);
  let retained = Beverland_psspc.transform (source h) in
  check "no-progress repetition retains the quantum-output frame and terminates"
    (List.assoc "program" retained.frame_passes = 1
    && Passes.flat (Option.get retained.transformed.prog_body) = Passes.flat h);
  let opaque = Beverland_psspc.transform (source (seq_all [ z.original; Call ("opaque", [], MapId) ])) in
  check "repetition preserves an unresolved call boundary"
    (List.assoc "program" opaque.frame_passes = 1
    && Beverland_psspc.remaining_quarters opaque = 1
    && List.mem_assoc "call boundary" opaque.frame_report.boundaries)
