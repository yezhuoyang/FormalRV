# CainXuFixedSmallerCode: semantic scope

[Guide](../README.md) · [Resource findings](../Resource/README.md) · [The baseline's proofs](../../CainXu2026/Semantic/README.md)

The study proves nothing about the Cain–Xu program anew. It shows that its source and its logical stage are the
baseline's, so that the baseline's theorems are theorems about this folder's files, and it instantiates the
baseline's bound under stochastic faults at the budget of this study's run. Build:
`lake build FormalRV.Targets.CainXuFixedSmallerCode`.

| Module | What it proves |
|---|---|
| [`Compilation/ArtifactIsCainXu.lean`](Compilation/ArtifactIsCainXu.lean) | The parses of `CainXuFixedSmallerCode.prog` (gadgets, program) and of `CainXuFixedSmallerCode.qppm` are CainXu2026's, by `rfl` (`source_gadgets_eq`, `source_program_eq`, `artifact_eq`). Hence `artifact_is_the_compilation`: the `.qppm` is the verified pass chain's compilation of the `.prog` (`compileKW false .plainOpen`, with `S-CCX` and `S-CCX-OPEN`) |
| [`Compilation/StochasticSuccess.lean`](Compilation/StochasticSuccess.lean) | The budget `Σ q/(1 − q)` of the locations of the run with windows (584.8 days) is between 754.70 and 754.71 (`sc_budget_ge`, `sc_budget`), so the baseline's bound gives a success probability of at least `exp(−754.71) · 0.9897`, about 10^-328, for every realisation with that budget (`success_at_windows`): no useful statement. The block's rate is a stated input, extrapolated: Cain et al.'s fit `10^{18.5}·p^{10}` for their lifted-product code of distance 20 at `p = 10⁻³`, charged as `3.17·10⁻¹²` per block and cycle (`rate_block_law`), and 14 cycles of it for a logical measurement (`rate_L_law`). The states at the paper's rates carry at least 52.4 of the budget whatever the code (`states_budget_ge`) ([the budget, row by row](../Resource/Runtime/README.md)) |

## What no Lean theorem covers

| Step | Evidence in its place |
|---|---|
| The code: `LP36.qec` is the lifted-product code of its seed, with a canonical basis | OCaml: `Lp_canonical` builds it from the seed and `Code.check_wf` checks the declaration (commutation, rank, symplectic pairing); `compiler/test/qec_admission/lp_canonical_tests.ml` |
| The lowering of the logical stage to code blocks (`.qppm` to `.qec`), serial or with windows | the lowering's own admission checks; for a window, the surgery certificate on its declared rows |
| A window measures its products and nothing else, with complete frame corrections | OCaml: `Qec_surgery_certificate` (A-S1 to A-S6), on the ideal circuit |
| The windowed stage of a gadget does the logical operations of its serial stage | OCaml: `Qec_window_trace` (`bin/window_trace.exe`): the same measurements, preparations, frame updates and record reads on every logical qubit, outcome and source cell, in the same order where two share one; run on every windowed stage of this study ([what it compares](../../../../docs/design/CANONICAL_LP_SURGERY.md#the-windowed-stage-against-the-serial-stage)). Not a Lean theorem |
| A window preserves the code distance | OCaml: `Lp_surgery.certify` checks the hypotheses of the paper's theorem; the theorem is cited ([the construction](../../../../docs/design/CANONICAL_LP_SURGERY.md#fault-distance-obligations)) |
| The timed listing (`.qec` to `.sysprog`) | the staged compiler's checks and the resource VM's verdict |
| The block's logical error rate, and that a window fails no more often than a serial surgery | none: the rate is extrapolated from the Cain–Xu paper's fit for another code of distance 20, not simulated; the windows of the whole program are unthickened |
| The counts of the budget's locations | OCaml: `shot_count.ml` reads them from the `.qppm` and the run's duration (`export_hierarchy.exe --expected-attempts`); the Lean theorem takes them as numerals |

The canonical basis and the surgery are not formalized in Lean. `FormalRV/QEC/FrontendAlgebraic.lean` defines the
lifted product, and `FormalRV/QEC/Instances.lean` holds Cain–Xu's seeds, but not this code's seed: a Lean
statement of the criterion and of the thickened chain complex would be the next proof layer.
