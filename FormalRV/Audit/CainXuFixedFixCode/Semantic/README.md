# CainXuFixedFixCode: semantic scope

[Guide](../README.md) · [Resource findings](../Resource/README.md) · [The baseline's proofs](../../CainXu2026/Semantic/README.md)

The study proves nothing about the Cain–Xu program anew. It shows that its source and its logical stage are the
baseline's, so that the baseline's theorems are theorems about this folder's files. Build:
`lake build FormalRV.Targets.CainXuFixedFixCode`.

| Module | What it proves |
|---|---|
| [`Compilation/ArtifactIsCainXu.lean`](Compilation/ArtifactIsCainXu.lean) | The parses of `CainXuFixedFixCode.prog` (gadgets, program) and of `CainXuFixedFixCode.qppm` are CainXu2026's, by `rfl` (`source_gadgets_eq`, `source_program_eq`, `artifact_eq`). Hence `artifact_is_the_compilation`: the `.qppm` is the verified pass chain's compilation of the `.prog` (`compileKW false .plainOpen`, with `S-CCX` and `S-CCX-OPEN`) |

## What no Lean theorem covers

| Step | Evidence in its place |
|---|---|
| LP24's checks are those of its seed in the baseline's layout | OCaml: `lp_canonical relate` compares the generated checks with the baseline's declaration as sets (`same_checks`); the seed is `A_lp24` of `FormalRV/QEC/Instances.lean`, read with its exponents conjugated because `FrontendAlgebraic.liftedProduct` lays a circulant out as the shift by `-e` |
| The canonical basis: the criterion on the seed, the 1,456 pairs, the 24 residual pairs | OCaml: `Lp_canonical` computes them and `Code.check_wf` checks the declaration (commutation, rank, symplectic pairing); `compiler/test/qec_admission/lp_canonical_tests.ml`; the change of basis to the baseline's labels is symplectic ([`Resource/Code/relation.json`](../Resource/Code/relation.json)) |
| The lowering of the logical stage to code blocks, serial or with windows | the lowering's own admission checks; for a window, the surgery certificate on its declared rows |
| A window measures its products and its residual rows and nothing else, with complete frame corrections | OCaml: `Qec_surgery_certificate` (A-S1 to A-S6), on the ideal circuit |
| The windowed stage of a gadget does the logical operations of its serial stage | OCaml: `Qec_window_trace` (`bin/window_trace.exe`): the same measurements, preparations, frame updates and record reads on every logical qubit, outcome and source cell, in the same order where two share one; run on every windowed stage of this study ([what it compares](../../../../docs/design/CANONICAL_LP_SURGERY.md#the-windowed-stage-against-the-serial-stage)). Not a Lean theorem |
| The residual labels a window measures hold no wire of the program | checked by the window pass on the stage it rewrites (`Surgery_windows_pass.residual_idle`: every label named on a block is below 1,456), for a stage lowered with `--wires-per-block 1456`; OCaml, test `lp_windows`; no Lean theorem |
| A window preserves the code distance | OCaml: `Lp_surgery.certify` checks the hypotheses of the paper's theorem at an assumed distance; the theorem is cited ([the construction](../../../../docs/design/CANONICAL_LP_SURGERY.md#fault-distance-obligations)) |
| The timed listing | the staged compiler's checks and the resource VM's verdict |

`FormalRV/QEC/Instances.lean` defines `lp24` from `A_lp24` and proves its length, 5,278; it does not elaborate the
code's CSS condition or its dimension. Here the commutation of the checks, the rank (`k = 1,480`) and the pairing
of the logical rows are checked in OCaml on the declaration. A Lean statement of the canonical-basis criterion
for `A_lp24` (the rank of `B(A[:, {0,3,6}])` is the rank of `B(A)`, 271) would tie this study's basis to that
module; it is not written.
