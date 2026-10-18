# Pinnacle first milestone — 17 October 2026

Current status pointer (18 October 2026); the milestone report below remains historical.

**Full-stack implementation milestone completion: 37.5% (3/8), as of
18 October 2026.** See the [shared completion rubric and remaining milestones](Validation.md#completion-percentage).
This is the overall audit status, not this component's proof coverage or a time estimate.

## Result and scope

We have started the Pinnacle audit without changing FormalRV syntax. The installed evidence consists of an OCaml equation replay, finite declarations for the actual GB code family, and a separate source-level accumulator component regression. None is a full-paper resource audit.

The source is [Pinnacle v2, 5 May 2026](https://arxiv.org/html/2602.11457v2). The inspected local `Library/2602.11457/source/main.tex` has SHA-256 `6F12F451CE263F77EA17EDDB066669DC34F0785EEDC4521C42E70DB24F35F8A9`. The vendored source is not required to execute the replay; the primary paper remains the source of its conditional equations.

| Serial witness, code cycle 1 us | Physical error 1e-3 | Physical error 1e-4 |
|---|---:|---:|
| Processing code [n,k,d] | [510,16,24] | [254,14,16] |
| Engine code [n,k,d] | [510,16,24] | [126,12,10] |
| s, f, ell, w1, w3, w4 | 16,30,20,8,3,4 | 15,30,19,7,3,4 |
| Input qubits m / work qubits kappa | 1152 / 144 | 1162 / 140 |
| Approximate prime count, rounded up | 14,746 | 17,894 |
| Processing units rho | 1 | 1 |
| Total physical qubits | **93,600** | **52,659** |
| Conditional expected shots | 18.3955 | 17.2337 |
| Conditional expected time | **28.7133 days** | **15.2933 days** |

These are our explicit parameter witnesses. Table V supplies rounded budgets, not optimizing tuples, so we do not assert that these are the authors' tuples. The search covers only rho=1 and the published ranges for s, f, ell, w3 and w4. It does not reproduce all 32 table cells or prove the full parallel optimum. Both implemented prime-rounding conventions coincide for these two witnesses; they differ for other configurations.

The high-error footprint decomposes into 9 processing blocks × 1,620 = 14,580 qubits, one 5,430-qubit magic engine, 72 memory blocks × 1,020 = 73,440 qubits, and a 150-qubit port. The low-error footprint uses 10 × 860 processing qubits, 1,807 engine qubits, 83 × 508 memory qubits and an 88-qubit port. These are the paper's GB architectures, not surface-code replacements.

## Source bindings and interpretations

The [GB catalog](../Inputs/README.md) preserves the five published cyclic stabilizer sets. Its producer reuses existing row reduction, kernel and solver APIs; the shared `Code.check_wf` checks the resulting stabilizer ranks and complete logical pairing. The logical basis is algebraic, not the paper's sparse seed basis. Thus it is suitable for code-space validation, but does not justify the gadget/bridge sizes used as conditional inputs by the numerical replay. Distances remain stated paper parameters.

All five code checks and the shared declaration-parser roundtrip passed. Stabilizer ranks are 22, 52, 114, 240 and 494 for the five increasing block sizes; the checker rejects corrupted logical pairings and an incorrect declared k. The catalog SHA-256 is `70dcfc91ca6f84d4e84cff6941c219e7ea05c9d56750e86f3e304bd08295f2e9`. The [machine-readable report](PinnacleCodes.json) records the full dimensions and scope.

| Source location | Implemented obligation | Boundary |
|---|---|---|
| V.1, Table I | Five actual GB stabilizer declarations and complete algebraic logical pairing; separate block/gadget/bridge footprint replay | Distances, sparse gadgets and fault tolerance are paper inputs; these checks do not prove them |
| V.2.2 | Engine footprints 5,430/1,807 and reaction-aware periods 26/18 cycles | Fidelity and 10%/2% rejection rates remain assumed |
| V.3, fitted-parameter table | Logical-measurement fit 6.2/k × (p/0.0158)^(d/2+0.47) | Extrapolated fit and independent-error product are not certified physical bounds |
| VI.2.2, equation kappa | Working-register size, rounding to whole processing blocks | No compiled allocation yet |
| VI.2.3, Table IV | Ten T-count and logical-cycle rows; their sum Sigma | Analytical costs, not emitted-gate counts |
| VI.2.3 | Binary-tree Lambda, final uncompute, memory replication, batch ceilings, engine rejection factor | No checked overlap, fanout or physical schedule |
| VI.2.3, shot and success equations | Deviation, logical failure, magic-state exposure and expected repetitions | Explicit notation/rounding choices below |
| VI.2.4, Table V | Serial search for a feasible 30-day point | Does not identify the published optimizer or reconstruct the full frontier |

The replay makes the following assumptions visible in its JSON output:

1. **Modulus versus bit length.** The algorithm section defines N_RSA as the integer being factored, but the printed shot equation uses `1 - 2 N_RSA sqrt((s+2)/(2^(f+1) s w1))`. A literal RSA-2048 modulus makes this factor negative. We interpret that occurrence as the bit length n=2048, consistent with the inherited cost model. This needs reconciliation before turning it into a semantic success claim.
2. **Integer dimensions.** Input width is the sum of the two separate exponent-register ceilings in Gidney's author cost model. Pinnacle's approximate `|P| ≈ n m/(ell w1)` is evaluated with both `ceil(n*m/(ell*w1))` and the inherited whole-window form `ceil(n*ceil(m/w1)/ell)`. Actual prime availability and residue capacity have not been certified.
3. **Success accounting.** We use kappa for the working-register part of N, the published logical-measurement fit, p_T=1e-11, and the paper's product formula for no logical/magic error. Its T-count upper bound is substituted in that formula. A stable logarithmic calculation preserves the low-error exposure, which ordinary floating subtraction would round away. The resulting expectation is conditional on that error model, not a FormalRV stochastic-success theorem.
4. **Magic supply.** The stated rejection rates 10% and 2% are inputs. They are not derived from the cultivation footnote. Throughput and service availability of real distillation hardware are not established by the footprint calculation.

## Discrepancies requiring reconciliation

These are source-level consistency findings, not claims that the physical headline is refuted.

- In V.2.2 the first engine-error line contains `6 p_rot p_m^2` with `p_m=p^r`; the next printed line replaces it with `6 p^r p_rot`. At the low-error RSA values (p_rot=5.3e-5,p=1e-4,r=1), those two expressions give **8.390695e-12** and **3.1805210695e-8**. The replay retains both expressions in its diagnostic; it does not silently pick a certified fidelity.
- The cultivation footnote's expression `(1-(1-1/gamma)^xi)^15`, described as a rejection probability, is the all-15-success probability under independent attempts with individual success 1/gamma. The main replay therefore uses the separately stated rejection rates. The interpretation and independence assumptions need checking against the cultivation source.
- Table V's high-error 1-us week/day entries are **135k/381k**, while nearby prose says **139k/400k**. Use a precise table/version locator when quoting a point.
- The 5,430-qubit engine is introduced for the 1e-11 RSA target, but its displayed subscript repeats 1e-9. The low-error engine intentionally uses a different code distance from the processing blocks; conflating them would overcharge its footprint.

## Next implementation obligations

| Obligation | Existing route | Work still required |
|---|---|---|
| Gidney residue arithmetic | Reuse established source and shared arithmetic modules | Extract reusable per-prime entry points with the current owners; importing the whole paper currently selects its first top-level program |
| Parallel accumulation | Existing loops, calls, CNOT and reverse operations; [component regression](../../../../Examples/Pinnacle/README.md) | General rho, actual modular accumulator, cleanup bindings and optimized adder costs; no inference of parallel time from a serial source trace |
| GB logical operations | Actual finite GB declarations now implemented with existing code checks | Author's sparse seed gadgets, cyclic shifts, four bridges and joint logical-measurement construction; a code matrix alone is insufficient |
| Memory pipeline and frame cleaning | Existing explicit resources and dependencies | Validate shared-input access, availability, inter-unit operations and restoration at actual scale |
| Magic engine | Existing factory contracts can express conditional supply | Faithful distillation/cultivation construction, fidelity and rejection reconciliation, output storage and consumption timing |
| System audit | Existing six service dimensions and independent OCaml VM | A generated physical listing, actual machine inputs, decoder/routing/feedforward demand and explicit resource budgets |
| Success/semantics | Existing proof and source-binding framework | Conditional theorem for the real source, prime/capacity evidence and failure/repetition assumptions |

No demonstrated blocker presently requires new syntax. Missing reusable implementation and missing proof obligations are not themselves syntax deficiencies. Any actual language extension must be presented separately for the user's approval.

## Reproduction and checks

From `compiler/`, use the OCaml 5 environment described by the compiler guide:

```text
dune exec analysis/system_sensitivity/pinnacle_cases.bc
dune exec analysis/system_sensitivity/export_pinnacle.exe -- ../FormalRV/Audit/Pinnacle/Resource/Reports/AuthorModel.json
```

[AuthorModel.json](AuthorModel.json) is generated by OCaml and includes fixed-parameter runs at rho=1,2,8,81, both prime policies, the serial searches, and the engine-equation diagnostic. The tests exercise published footprint values, all ten subroutine totals, discrete boundary behavior, factory cycle compatibility, rate stability and invalid-input rejection. The [Semantic guide](../../Semantic/README.md) records the separate source regression and its limitations.

The source regression passes all 3,107 valid basis inputs for (bits,N)=(2,3),(3,5),(3,7), checks every workspace bit and the intended top-level program entry, and rejects a wrong cleanup whose root sum is still correct. The installed PPM stage matches fresh compiler output byte for byte (joined MD5 `84f1f0c318e6f530a5bd214c527f0509`). These finite checks do not replace a general semantic proof. The repository duplication guard passes all ten categories. The existing audit-layout guard covers the four established paper entries; Pinnacle's new guide/Resource/Semantic organization is inspected separately because extending a Python checker is prohibited by the owner rule.

The global `check_audit_layout.py` run was stopped after approximately ten minutes without a verdict while traversing the existing audit tree; no global layout PASS is claimed. The new source-stage comparison, code catalog and three OCaml test executables completed successfully. Generated PPM member files preserve the compiler's separator blank lines so their joined bytes remain identical to its output.

## Second paper selected for the next full reconstruction

The recommended next paper is **Beverland et al. 2022, the gate-based surface-code RSA-2048 instance**, [arXiv:2211.07629v1](https://arxiv.org/abs/2211.07629v1), especially Appendices D and F. Its explicit compiler, factory, QEC and hardware assumptions make it relevant to a cross-layer audit, with less new architecture machinery than Zhou's transversal execution or Jacinto's networked surgery.

Its published `(ns,1e-4)` gate-based point reports 8.72 million physical qubits and 17 h 43 min, with code distance 13 and 18 two-level 15-to-1 factories. Reuse is substantive but incomplete: it uses Gidney–Ekerå arithmetic with carry runways removed and window sizes 5; PSSPC also requires external synthesis ancillas, Clifford conjugation/elimination and fast-block packing. Existing Pauli and surface-code primitives do not by themselves prove that transformation or packing.

A fresh bounded joint-ZZ existing-interface probe passed `.qppm` to `.qec` to `.sysprog` and the native VM. Its surface distance was 3, its source SHA-256 was `010b8648019c97a572b3737b31e1bfbc861ad4de006a0b76ff02778ce58e9db0`, its generated System SHA-256 was `001c4d99406503afe3562c199ba5e78f49214ad0da78c3144752c0afcb77d024`, and its scratch machine admitted a 42-qubit, 241,610-ns bound. This is only an interface probe; neither its workload nor its resource result is a Beverland reconstruction. A deliberately mismatched request for distance 13 was refused rather than overriding the source code declaration.

The next step is to pin Beverland's actual arithmetic trace and PSSPC layout, not to relabel the probe. Ha–Lee–Heo 2022 would require Beauregard/Pavlidis phase-arithmetic families; Ha–Lee–Heo 2024 requires ECC arithmetic. They remain eligible literature entries even though they offer less immediate implementation reuse.
