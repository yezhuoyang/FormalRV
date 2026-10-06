# Points from the VM owner for V0, D4 and D5 (2026-10-06)

Input to the phase-0 gate; V0.md goes to the VM owner for correction before it goes to the owner.

1. The tree VM is `9351f04a` (ftq_vm/ocaml/resource_vm.ml). Patches H (peak staircase) and I (reuse by
   translation) are gated and about to install; a fourth soundness hole (cross-trip record readiness) was found
   on 2026-10-06 and a fix is being prototyped. Line numbers will move: V0 must cite function names as well as
   lines.
2. A route-before-gate rule (`--require-routes`, prototype in
   `compiler/_scratch/ge2021-gaps-20261002/vm_routes`, its `DESIGN_routes.md`) recognises planar round helpers
   from their printed body, deliberately narrowly (straight-line, w x w, no cat checks). A merged-window round
   helper for an LP code will not be recognised and would need routes under that flag. Read that design before
   fixing the helper shape (bears on D6 and on V1's form (a)/(b)).
3. D5 (derived reaction time): the VM requires `decoder_window_rounds` (since 91483ed3) and derives a decode's
   duration as the latency alone if the syndrome bits fit the latency at the decoder bandwidth, else latency +
   input time. Fields: `decoders`, `decoder_latency_ns`, `classical_data_bandwidth`, `decoder_window_rounds`.
   A size-dependent decode cost beyond that is a machine/VM language addition: it needs the owner's approval
   with a design. The compiler side (`derive-decoders`) is the staged compiler owner's.
4. Any VM change goes through the standard gate (591 corpus x 4 configurations, the suite, a GE2021 full run)
   and a differential generator in `ftq_vm/differential/`. D4's cost must include that.
