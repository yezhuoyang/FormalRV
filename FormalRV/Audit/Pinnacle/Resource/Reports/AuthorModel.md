# Replay of the paper's resource equations

[Resource audit](../README.md) · [Validation](Validation.md)

An OCaml program evaluates the resource equations of Sections V and VI of the paper. This page gives the serial points
it finds, how it reads the equations where the text is ambiguous, and the discrepancies in the text. The replay does not
use the compiled program and is not an audited schedule.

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

The [code catalog](../Inputs/README.md) declares the five codes of Table I and says what is checked about them. Their
distances, and the gadget and bridge sizes that the equations use, are the paper's.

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

1. **Modulus versus bit length.** The algorithm section defines N_RSA as the integer being factored, but the printed shot equation uses `1 - 2 N_RSA sqrt((s+2)/(2^(f+1) s w1))`. A literal RSA-2048 modulus makes this factor negative. We interpret that occurrence as the bit length n=2048, consistent with the inherited cost model. A semantic success claim needs this reconciled first.
2. **Integer dimensions.** Input width is the sum of the two separate exponent-register ceilings in Gidney's author cost model. Pinnacle's approximate `|P| ≈ n m/(ell w1)` is evaluated with both `ceil(n*m/(ell*w1))` and the inherited whole-window form `ceil(n*ceil(m/w1)/ell)`. Actual prime availability and residue capacity have not been certified.
3. **Success accounting.** We use kappa for the working-register part of N, the published logical-measurement fit, p_T=1e-11, and the paper's product formula for no logical/magic error. Its T-count upper bound is substituted in that formula. A stable logarithmic calculation preserves the low-error exposure, which ordinary floating subtraction would round away. The resulting expectation is conditional on that error model, not a FormalRV stochastic-success theorem.
4. **Magic supply.** The stated rejection rates 10% and 2% are inputs. They are not derived from the cultivation footnote. Throughput and service availability of real distillation hardware are not established by the footprint calculation.

## Discrepancies requiring reconciliation

These are source-level consistency findings, not claims that the physical headline is refuted.

- In V.2.2 the first engine-error line contains `6 p_rot p_m^2` with `p_m=p^r`; the next printed line replaces it with `6 p^r p_rot`. At the low-error RSA values (p_rot=5.3e-5,p=1e-4,r=1), those two expressions give **8.390695e-12** and **3.1805210695e-8**. The replay retains both expressions in its diagnostic; it does not silently pick a certified fidelity.
- The cultivation footnote's expression `(1-(1-1/gamma)^xi)^15`, described as a rejection probability, is the all-15-success probability under independent attempts with individual success 1/gamma. The main replay therefore uses the separately stated rejection rates. The interpretation and independence assumptions need checking against the cultivation source.
- Table V's high-error 1-us week/day entries are **135k/381k**, while nearby prose says **139k/400k**. Use a precise table/version locator when quoting a point.
- The 5,430-qubit engine is introduced for the 1e-11 RSA target, but its displayed subscript repeats 1e-9. The low-error engine intentionally uses a different code distance from the processing blocks; conflating them would overcharge its footprint.

## Reproduce

From `compiler/`, use the OCaml 5 environment described by the compiler guide:

```text
dune exec analysis/system_sensitivity/pinnacle_cases.exe
dune exec analysis/system_sensitivity/export_pinnacle.exe -- ../FormalRV/Audit/Pinnacle/Resource/Reports/AuthorModel.json
```

[AuthorModel.json](AuthorModel.json) is generated by OCaml and includes fixed-parameter runs at rho=1,2,8,81, both prime policies, the serial searches, and the engine-equation diagnostic. The tests exercise published footprint values, all ten subroutine totals, discrete boundary behavior, factory cycle compatibility, rate stability and invalid-input rejection. The [Semantic guide](../../Semantic/README.md) records the separate source regression and its limitations.
