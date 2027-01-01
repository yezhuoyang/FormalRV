# Zhou et al. 2025: resource findings

[Guide](../README.md) · [Semantic bindings](../Semantic/README.md) · [Logical proofs](Logical/README.md) · [Layer runtimes and success row by row](Runtime/README.md) · [Validation receipts](Reports/Validation.md)

**The question.** Zhou et al. claim RSA-2048 in 5.6 days on 19 M atoms (Abstract), with GE2021's
windowed arithmetic at new parameters (Table II), transversal gates with one syndrome-extraction (SE)
round per gate, a 1 ms reaction time and 192 CCZ factories. Which of these numbers follow from the
paper's stated inputs, and which can a FormalRV program reproduce?

**The answer.** The logical program at Table II's parameters is representable with existing code,
and its Toffoli count is **6,902,206,416**: 2.3 times the paper's stated 3 × 10⁹ CCZ. Under every
counting convention we checked, the CCZ count exceeds 3 × 10⁹, and the paper's per-CCZ error target,
derived from 3 × 10⁹, then misses its own 5% budget. The runtime arithmetic reproduces; the lookup
time and the 19 M footprint do not follow from stated inputs. Compiled with transversal logical
gates (a `.qec` primitive) to a timed listing at Table II's point, the program is admitted by the
resource VM on the machine of the seven-audit standard: 19,031,802 qubits at peak, 0.17% above the paper's 19 M atoms, and
9,019 days, not 5.6 (finding Z8). Movement is the `route` system call at a constant latency; the factories, the
decoding and the error model are assumptions.

## Findings

| # | Finding | Evidence |
|---|---|---|
| Z1 | **The CCZ count is understated.** The authored source has 6,902,206,416 Toffolis at Table II's point (`n_e = 3029`). Gidney–Ekerå's estimator `estimate_costs.py`, which the paper used for its baselines (Sec. 4.2), gives 6.60 × 10⁹ at the same parameters; their printed formulas give 5.37 × 10⁹. Using only the paper's own numbers, 1.07 × 10⁶ lookup-additions × the Cuccaro adder's 2 Toffolis per bit (Sec. 3.7) × 2048 bits = 4.38 × 10⁹. The paper's "3 × 10⁹" (Sec. 3.6) is close to GE2021's 2.7 × 10⁹ at GE2021's windows (5, 5); the paper does not say how it was obtained. Smaller windows (3, 4) roughly double the number of lookup-additions. | Source count: [ToffoliCount.lean](Logical/ToffoliCount.lean); paper-model bounds: [PaperModel.lean](Logical/PaperModel.lean); estimator: [AuthorModel.json](Reports/AuthorModel.json) |
| Z2 | **The distillation budget is exceeded.** The target 1.6 × 10⁻¹¹ per CCZ is 0.05 / 3 × 10⁹ rounded (Sec. 3.6). At that error the source's count spends 11.0% on distillation failure (formulas 8.6%, adder-only bound 7.0%), not ≤ 5%. Meeting 5% at the source count needs 7.2 × 10⁻¹² per CCZ, i.e. a cultivated T error of 5.1 × 10⁻⁷ instead of 7.7 × 10⁻⁷ under the paper's p_out = 28 p_in². | [PaperModel.lean](Logical/PaperModel.lean), [AuthorModel.json](Reports/AuthorModel.json) |
| Z3 | **The runtime arithmetic reproduces; the lookup time does not.** 1.07 × 10⁶ × (0.17 + 0.28) s = 481,500 s = 5.57 days. The 0.28 s addition is one reaction-limited Cuccaro chain of 2(96 + 43) − 1 = 277 Toffolis at 1 ms. The 0.17 s lookup exceeds the 127-Toffoli reaction limit by 43 ms that the paper does not account for. The source has 1,098,880 lookup-additions (its multiplication windows cover the runway-padded register), 2.7% more than the paper's 1.07 × 10⁶; at the paper's stage times that is 5.72 days. | [PaperModel.lean](Logical/PaperModel.lean), [AuthorModel.json](Reports/AuthorModel.json) |
| Z4 | **Table II's runway separation does not divide 2048.** `r_sep = 96` gives 22 pieces, the top one with 32 bits. Gidney–Ekerå's estimator skips any separation that does not divide n, and GE2021's runway-coset correctness theorem (`mult_coset`, hypothesis `hwrap`: the top piece holds at least `r_pad + 1` bits of N) does not apply. The paper does not say how the remainder is handled. | [Semantic guide](../Semantic/README.md); `FormalRV/Audit/GidneyEkera2021/Semantic/FullState/Runway/RwError.lean` |
| Z5 | **Eq. (6) is misprinted.** Its denominator `log²((αx + 1)Λ)` has no interior minimum in `x`; `log²(Λ/(αx + 1))`, which follows from Eq. (4), gives an optimum of 0.20, 0.32 and 0.43 SE rounds per CNOT at α = 1/6, 1/3, 1/2, consistent with Fig. 6(b). | [AuthorModel.json](Reports/AuthorModel.json) (`eq6_optimum`) |
| Z6 | **The GE2021 baseline is not reproduced.** Gidney–Ekerå's estimator at a 900 µs cycle gives 19.2 M qubits and 189 days per attempt (274 with retries) at a 9 ms reaction time, and 50.9 M and 70 days (103) at 1 ms. Fig. 2 shows about 20 M / 300 days and 64 M / 83 days. The "≈ 50×" speedup matches only the with-retries reading. | [Validation receipts](Reports/Validation.md) (the repository's copy of the estimator, run as recorded there) |
| Z8 | **The compiled schedule takes 9,019 days.** The listing at Table II's point, on the machine of the seven-audit standard ([Inputs/Standard](Inputs/Standard/README.md): qubits raised to the program's peak, the listing compiled with `classical-headroom=440000`), is `RESOURCE_VALIDATED` with peak 19,031,802 qubits and runtime 779,219,265,470,382,416 ns (on the machine before the standard, [Inputs](Inputs/README.md), 4,359 days at 18,176,493 qubits: on the standard machine each 27-round merge decode waits 19.7 ms for its input at the board's 1 bit/µs, and the check round takes 1.201 ms), every Toffoli through one auto-corrected CCZ state as in the paper, and every merge lattice surgery at full distance; the listing before it, with product measurements not fault-tolerant at full distance, took 4,376 days at 18,115,704 qubits. Per Toffoli of the source count (Z1) that is 113 ms (55 ms on the machine before), against the paper's 1 ms reaction-limited Toffoli. Layer by layer ([Runtime](Runtime/README.md)): the full program's longest path at the paper's 1 ms Toffoli is 5.445 days, 2.3% below the paper's 5.57. Attributed per gadget, on the listing before ([RUNTIME_ATTRIBUTION](Reports/RUNTIME_ATTRIBUTION.md)): a lookup-addition takes 340 s against the paper's 0.45 s, 58% of it in the unlookup, which the paper does not charge; with factory states ready within a round the compiled schedule is 3,356 days, and with routes of 1 µs as well 2,068 days (counterfactual compiles); the `|AutoCCZ>`'s couplings are lattice surgery (607 days over the 3,770-day listing of the seven-T stage, whose re-fused CCZ was consumed transversally); the rest is lattice surgery at 27 rounds of 1 ms where the paper assumes transversal gates and GHZ copies, and loops the scheduler does not overlap. A slower compiled schedule is not a lower bound on the paper's best schedule. | [PaperPoint](Reports/PaperPoint/), [Validation.md](Reports/Validation.md#system-listing-and-vm-verdict), [RUNTIME_ATTRIBUTION](Reports/RUNTIME_ATTRIBUTION.md) |
| Z7 | **The 19 M footprint is not derivable.** The paper gives no qubit formula; its Fig. 12(a) phase totals read about 17.9 M. Movement times reproduce Eq. (1): a patch-width move is 485 µs ("≈ 500 µs"). | [AuthorModel.json](Reports/AuthorModel.json) (`movement`) |

## What is not checked, and why

| Layer | Status |
|---|---|
| Transversal logical gates | Transversal CX, CZ and XCX (CX conjugated by the rotated surface code's H̄, with its layout tracked) are a `.qec` primitive ([docs/design/TRANSVERSAL_GATES.md](../../../../docs/design/TRANSVERSAL_GATES.md)); the encoded stage uses them for every two-block gate but seventeen merges: two fan-outs by lattice surgery (the paper's GHZ copies are not implemented), one Y⊗Z item, and the three couplings of each of the four `|AutoCCZ>` sites, which R1 lowers by surgery (its transversal coupling, `Transversal_rules.transversal_ccz`, covers a plain CCZ state only). The transversal S (a mid-round fold) is not implemented. |
| Timing | The machine's operation times are the paper's where stated ([Inputs](Inputs/README.md)); the syndrome rounds come from the compiler's lowering, not from the paper's one SE round per gate; storage SE every 8 ms and the paper's pipelined measurement are not modelled. Movement is the `route` system call at a constant 500 µs. |
| Decoding | Correlated decoding across transversal gates, its decoding volume and the error model of Eq. (4) are assumptions of the paper; neither the decoder nor the fit is checked. |
| Factories | 8T→CCZ on the [[8,3,2]] code with cultivated inputs, up to 192 instances: footprint, latency and acceptance are partly unstated (Sec. 3.6). |
| Physical footprint | 19 M atoms is a figure-level result; no formula to replay. |
| Factoring success | Proved for the logical stage ([Semantic/Compilation](../Semantic/Compilation/README.md)): at Table II, under independent stochastic faults at the paper's rates over the locations of the listing of record, a run recovers with probability at least 0.0010 (`StochasticSuccess.success_at_point`); the success probability row by row, from the paper's CCZ budget down to the System deadline, is in [Runtime](Runtime/README.md#success-probability-row-by-row). The source row is proved on the actual runway family (`Driver.source_contract`); the rates and location counts are stated inputs. |

## Supporting material

| Material | Scope |
|---|---|
| [Reports/RUNTIME_ATTRIBUTION.md](Reports/RUNTIME_ATTRIBUTION.md) | The listing before's 4,376 days per gadget (products measured by ladders and cats; the listing of record's 9,019 days on the machine of the seven-audit standard, 4,359 on the machine before, are not attributed per gadget yet) against the paper's 5.6 days, with two counterfactual compiles ([Inputs/Counterfactual_ready_magic](Inputs/Counterfactual_ready_magic/README.md), [Inputs/Counterfactual_ready_magic_fast_route](Inputs/Counterfactual_ready_magic_fast_route/README.md)) |
| [Runtime/](Runtime/README.md) | The layer runtimes as longest paths (paper 5.57 d, program 5.445 d, PPM 6,720 d, QEC 411.9 d, System 9,018.7 d on the machine of the seven-audit standard), their written assumptions and bounds (`HierarchicalRuntime.lean`), and the success probability row by row from the paper's CCZ budget (0.953) to the System deadline (0.00026) |
| [Logical/ToffoliCount.lean](Logical/ToffoliCount.lean) | The parsed driver priced for every parameter point by GE2021's existing gadget lemmas, and its Toffoli field at Table II's point |
| [Logical/PaperModel.lean](Logical/PaperModel.lean) | Rational arithmetic on the paper's stated values and Gidney–Ekerå's formulas |
| `compiler/analysis/system_sensitivity/{zhou_model,export_zhou,zhou_cases}.ml` | OCaml replay of the stated arithmetic; the exporter writes [Reports/AuthorModel.json](Reports/AuthorModel.json), the test pins its numbers |
| [Inputs/](Inputs/README.md) | The machine and parameter point of Table II |
| [Reports/PaperPoint/](Reports/PaperPoint/) | The paper's point: references to its machine, inputs and listing, the compile report, and the VM's verdict `RESOURCE_VALIDATED` (`point_folder verify --paper`) |
| [Sensitivity/](Sensitivity/README.md) | The index of the machine points: the paper point's recorded verdict; no sweep |
| [Reports/Validation.md](Reports/Validation.md) | Commands run and their results |
