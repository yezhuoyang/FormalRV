# CainXuFixedSmallerCode: semantic scope

[Guide](../README.md) · [Resource findings](../Resource/README.md) · [The baseline's proofs](../../CainXu2026/Semantic/README.md)

The study proves nothing about the Cain–Xu program anew. It shows that its source and its logical stage are the
baseline's, so that the baseline's theorems are theorems about this folder's files. Build:
`lake build FormalRV.Targets.CainXuFixedSmallerCode`.

| Module | What it proves |
|---|---|
| [`Compilation/ArtifactIsCainXu.lean`](Compilation/ArtifactIsCainXu.lean) | The parses of `CainXuFixedSmallerCode.prog` (gadgets, program) and of `CainXuFixedSmallerCode.qppm` are CainXu2026's, by `rfl` (`source_gadgets_eq`, `source_program_eq`, `artifact_eq`). Hence `artifact_is_the_compilation`: the `.qppm` is the verified pass chain's compilation of the `.prog` (`compileKW false .plainOpen`, with `S-CCX` and `S-CCX-OPEN`) |

## What no Lean theorem covers

| Step | Evidence in its place |
|---|---|
| The code: `LP36.qec` is the lifted-product code of its seed, with a canonical basis | OCaml: `Lp_canonical` builds it from the seed and `Code.check_wf` checks the declaration (commutation, rank, symplectic pairing); `compiler/test/lp_canonical.ml` |
| The lowering of the logical stage to code blocks (`.qppm` to `.qec`), serial or with windows | the lowering's own admission checks; for a window, the surgery certificate on its declared rows |
| A window measures its products and nothing else, with complete frame corrections | OCaml: `Qec_surgery_certificate` (A-S1 to A-S6), on the ideal circuit |
| The windowed stage of a gadget does the logical operations of its serial stage | OCaml: `Qec_window_trace` (`bin/window_trace.exe`): the same measurements, preparations, frame updates and record reads on every logical qubit, outcome and source cell, in the same order where two share one; run on every windowed stage of this study ([what it compares](../../../../docs/design/CANONICAL_LP_SURGERY.md#the-windowed-stage-against-the-serial-stage)). Not a Lean theorem |
| A window preserves the code distance | OCaml: `Lp_surgery.certify` checks the hypotheses of the paper's theorem; the theorem is cited ([the construction](../../../../docs/design/CANONICAL_LP_SURGERY.md#fault-distance-obligations)) |
| The timed listing (`.qec` to `.sysprog`) | the staged compiler's checks and the resource VM's verdict |

The canonical basis and the surgery are not formalized in Lean. `FormalRV/QEC/FrontendAlgebraic.lean` defines the
lifted product, and `FormalRV/QEC/Instances.lean` holds Cain–Xu's seeds, but not this code's seed: a Lean
statement of the criterion and of the thickened chain complex would be the next proof layer.
