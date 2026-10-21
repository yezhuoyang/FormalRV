# Jacinto, Gouzien and Sangouard 2026: resource findings

[Guide](../README.md) · [Semantic bindings](../Semantic/README.md) · [Logical proofs](Logical/README.md) · [Validation receipts](Reports/Validation.md)

**The question.** Jacinto et al. claim RSA-2048 in under 22 days on 379 networked surface-code
processors of 89,781 qubits, with 70 Bell pairs per cycle between neighbours and Bell fidelity
above 98.1% (Abstract, Conclusion). The arithmetic is Gouzien and Sangouard's windowed modular
exponentiation (arXiv:2103.06159), costed with a serial gate-by-gate model, and a monolithic
processor of 32,040,090 qubits is the reference. Which of these numbers follow from the paper's
stated inputs, and which can a FormalRV program reproduce?

**The answer.** The space numbers replay exactly. The time and success numbers rest on a
floating-point underflow: at the published distance the idle error of all logical qubits is
evaluated as exactly 0. Computed correctly, the optimum moves to distance 37 with 416 processors
of 91,501 qubits and about 22.5 days; the published point fails with probability 0.27 and takes
27.9 days in expectation. The logical program is representable: it is authored with existing adder
code, checked on small registers on every measurement branch, and lowered for the monolithic
processor down to a timed system listing. The resource VM admits that listing at a small point and
at the paper's monolithic point: 22,786,922 qubits at peak and 32.7 days, against the monolithic
column's 32,040,090 qubits and 20 d 9 h (not attributed). The network layer has no FormalRV
representation.

## Findings

| # | Finding | Evidence |
|---|---|---|
| J1 | **The idle term underflows at the published distance.** Each logical qubit fails per round with `x = 2α(p/p_th)^((d+1)/2)` (Eq. (1), `α = 0.05`, `p_th = 7.43 × 10⁻³`). At `d = 35`, `x = 2.1 × 10⁻¹⁷ < 2⁻⁵⁴`, so `1 − x` rounds to 1 in binary64 and the author code's `1 − (1 − x)^N` is exactly 0. The correct all-qubit value is 1.74 × 10⁻¹³ per round. At `d = 33` the term is also wrong by rounding; at `d ≤ 31` it is accurate. App. I and J list this idle term first in every CNOT and Toffoli. | [PaperModel.lean](Logical/PaperModel.lean) (`idle_d35_below_half_ulp`, `idle_all_qubits_d35_positive`, `idle_all_qubits_d35_upper`); [AuthorModel.json](Reports/AuthorModel.json) (`underflow`) |
| J2 | **The headline operating point changes.** With stable arithmetic the same model's optimum is `d = 37`: 414 + 2 processors of 91,501 qubits (38,053,573 in all), 74 Bell pairs per cycle per link, 22.5 days expected at `p_Bell = 0` and 22.7 days at 2%. The monolithic optimum is `d = 37` too: 35,701,528 qubits and 22.6 days. The published `d = 35` point evaluated exactly fails with probability 0.269 and takes 27.9 days in expectation. The qualitative claim survives: distributed and monolithic costs stay within a few percent. | [AuthorModel.json](Reports/AuthorModel.json) (`modes.exact`, `published_point_exact`); [PaperModel.lean](Logical/PaperModel.lean) (`corrected_processor_size`, `bell_pairs_per_round`) |
| J3 | **The space numbers reproduce, with one code-only term.** The compact-layout formula of App. H gives 89,781, 91,917 and 91,389 qubits per processor, and `tab:resource`'s 34,018,414 total, once the two factory processors are sized as in the author code: 85,436 qubits from the factory table plus a routing extension that the paper does not state, 170,977 for the pair at `d = 35` (85,488.5 each; the half qubit is the code's). `4n + 3c_pad + w_e − 1` gives 8283 logical qubits (`c_pad = 29`), i.e. 377 compute processors of 22. | [PaperModel.lean](Logical/PaperModel.lean) (`published_processor_sizes`, `two_factory_processors_d35`, `published_total_pbell_low`, `published_logical_and_processors`) |
| J4 | **The "98.1%" headline pairs two operating points.** 98.1% (`p_Bell` = 2.42%) is where the optimal distance changes. At that point the authors' own model gives 24.8 days expected, not under 22; "< 22 days" holds up to `p_Bell` ≈ 2.1%. | [AuthorModel.json](Reports/AuthorModel.json) (`modes.author["pBell=0.0242"]`) |
| J5 | **The Toffoli order of magnitude is misstated.** App. J says "on the order of 10¹⁰ Toffoli". The paper's own per-step formulas (1022 + 2076 + 61 = 3159 at `c_pad = 29`) times its 503,298.64 steps give 1.59 × 10⁹. | Formula replay in [Validation.md](Reports/Validation.md); source count with the VM run there |
| J6 | **The logical qubit count is realised by a faithful source.** The authored program uses exactly `4n + 3c_pad + w_e − 1` = 8280 logical qubits at the monolithic column's `c_pad = 28` (registers E 5, A and B 2076, C 2075, T 2048). Reusing the existing measured adder with a zero-padded addend would need 8308 and change every processor count; the source instead adds a carry tail for the padding bits. | [Jacinto2026.prog](../Jacinto2026.prog/sources) (`main.spec.prog` layout clauses); [Semantic guide](../Semantic/README.md) |
| J7 | **Smaller inconsistencies.** The main text gives α₁ = 0.98 ± 0.02 where App. G's tables and the code have 0.0979; App. K's reading guide divides by `p_fail` where the code divides by `1 − p_fail`; `t_r = 10 µs` is stated only in the code; the stored author outputs come from an older unlookup (54 CNOT and 27 AND fewer per step) than the current code and the paper's formula. | Screening notes summarised in [Validation.md](Reports/Validation.md) |
| J8 | **The logical stage's success bound is vacuous as printed.** The top row's outcome clause (2026-10-20: the exponent's readout recovers the order with probability at least `1 − ehTail − 1/2^ehB`) reaches [Jacinto2026.qppm](../Jacinto2026.qppm/sources) through the mapped normaliser, which is not the verified pass chain, so it keeps the conservative readout factor: `within probability <= 2^(2*dim) * Σ synthEps`, at `dim` in the millions. The success probability is therefore stated, and to be proved, for the source; the `.prog` → `.qppm` step is a named gap, not a transported bound. | [Validation.md](Reports/Validation.md) (the `prepare_mapped_qppm` row); `docs/design/PROG_TO_QPPM_PASSES.md` (the readout factor) |

## What is not checked, and why

| Layer | Status |
|---|---|
| System listing and VM | The verdict is for the monolithic column only: at that point ([PaperPoint](Reports/PaperPoint/), listing [Jacinto2026.sysprog](../Jacinto2026.sysprog/sources)) the VM admits the listing, `RESOURCE_VALIDATED`, peak 22,786,922 qubits and 32.7 days, against the column's 32,040,090 qubits and 20 d 9 h. The difference is not attributed: the VM schedules the compiled program on the machine's operation times, the paper costs Toffolis and CNOTs serially (App. I–J), and the qubit counts are made of different parts. The listing needs the opt-in `exact-quotients` and `table-slots` options; the VM's verdict needed the step-loop rules X7-X15 and the prefix-sum tables (Proto F7) of `docs/design/DECLARED_TRIP_CLOCKS.md`. [Validation.md](Reports/Validation.md#system-listing-and-vm-verdict) has the checks passed and the measurements. |
| Network | Processor partition, per-link Bell-pair service at `2d` pairs per seam per round, Bell noise, and surgery across seams (the paper's teleported stabiliser measurement) have no `.qec`, `.sysprog` or VM operation. No distributed listing is produced, and no monolithic result is presented as a distributed one. |
| Error model | All logical error rates come from memory experiments; the paper omits time-like and lattice-surgery errors itself. Neither the fit nor the decoder is checked. |
| Monolithic machine services | The paper fixes the qubit count, distance, cycle time, reaction time and factory; the VM also needs decoders, bandwidths and gate parallelism, which the paper does not model. They are declared non-binding ([Inputs/README.md](Inputs/README.md)). |
| Logical-measurement lowering | Non-affine placement maps (the adder on separate registers) are lowered by the opt-in mapped normaliser, which has bounded regression checks and no Lean certificate; its printed outcome tolerance is vacuous (J8). |
| Encoded lowering | `reset-read` with `pipeline-carry` runs the legacy R1 lowering (as GE2021's recorded recipe does), which records unproved operand separations as obligations rather than refusing. |
| Correctness at scale | The success bound of the top row is proved for the source from its `requires` (`jc_top_semantic_full`), both new gadgets' contracts proved, the coset initialiser's and the windowed multiplication's ([Semantic guide](../Semantic/README.md#the-success-bound-the-top-row-states)); it is not transported to the `.qppm` (J8). |

## Supporting material

| Material | Scope |
|---|---|
| [Logical/PaperModel.lean](Logical/PaperModel.lean) | Exact arithmetic on the space formulas and the idle term |
| `compiler/analysis/system_sensitivity/{jacinto_model,export_jacinto,jacinto_cases}.ml` | OCaml replay of the authors' cost model, author and stable arithmetic; the exporter writes [Reports/AuthorModel.json](Reports/AuthorModel.json), the test pins its numbers |
| `compiler/analysis/system_sensitivity/jacinto_source_cases.ml` | Sparse-statevector regression of the parsed gadgets on every measurement branch at small widths, with negative controls |
| [Inputs/](Inputs/README.md) | The monolithic machine and parameter point |
| [Reports/PaperPoint/](Reports/PaperPoint/) | The monolithic point: references to its machine, inputs and listing, the compile report, and the VM's verdict `RESOURCE_VALIDATED` (`point_folder verify --paper`) |
| [Sensitivity/](Sensitivity/README.md) | The index of the machine points: the paper point's recorded verdict; no sweep |
| [Reports/Validation.md](Reports/Validation.md) | Commands run and their results |
