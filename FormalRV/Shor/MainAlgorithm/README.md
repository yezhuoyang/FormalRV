# FormalRV/Shor/MainAlgorithm — the SQIR-ported Shor order-finding success-probability chain

The core correctness proof for Shor's order-finding subroutine: given a modular-multiplier
oracle, the quantum-phase-estimation (QPE) circuit measures an outcome from which the order
`r` is recovered with success probability `≥ κ/(log₂ N)⁴`. This is a Lean 4 port of the SQIR
(Coq) `Shor.v` development — every declaration lives in `namespace FormalRV.SQIRPort`, and file
docstrings cite the Coq source lines (e.g. `Coq: Shor.v:1193`, `Shor.v:1073`). It splits the
Lean-proved quantum + continued-fraction + post-processing chain from the two external deep
inputs (the QPE 4/π² peak and the Mertens-style totient bound).

## Canonical entry point

Read the fully-conditional headline first, then its axiom-instantiated form:

- **`FormalRV.SQIRPort.Shor_correct_var_conditional`** — [SuccessProbability/SpecializedShorVersion.lean](SuccessProbability/SpecializedShorVersion.lean) (line 84): for any oracle satisfying `ModMulImpl`, `probability_of_success … ≥ κ / (Nat.log2 N)⁴`, taking the QPE-peak (`h_QPE_MMI_correct`) and totient-lower-bound (`h_phi_n_over_n_lowerbound`) obligations as explicit hypotheses.
- The axiom-instantiated headline **`FormalRV.SQIRPort.Shor_correct_var`** lives *outside* this folder, in [../PostQFT/PostQFTCompletion.lean](../PostQFT/PostQFTCompletion.lean) (line 224), where the two hypotheses are discharged by `QPE_MMI_correct` and `phi_n_over_n_lowerbound`.
- The constant **`FormalRV.SQIRPort.κ`** = `4·exp(−2)/π² ≈ 0.0548` is defined in [QuantumAndContinuedFractions/ShorStatesAndHeadlineStatements.lean](QuantumAndContinuedFractions/ShorStatesAndHeadlineStatements.lean) (line 91), with `κ_pos` alongside.

**Status is owned by the parent [../README.md](../README.md)** (§Status / §Key theorems): it records that `Shor_correct_var` / `QPE_MMI_correct` are axiom-free (`propext`/`Classical.choice`/`Quot.sound`) and which residual `axiom`s sit off the proof path. Do not restate status here; every file in this folder also carries `#verify_clean` markers.

## Map (four sub-aggregators, imported in dependency order by [MainAlgorithm.lean](../MainAlgorithm.lean))

- `QuantumAndContinuedFractions/` — QPE / quantum primitives, order + modexp defs, the I/O states (`Shor_final_state`, `probability_of_success`, `ModMulImpl`, `BasicSetting` in `ShorStatesAndHeadlineStatements.lean`), `r_found`, `κ`, and the QPE-peak / Khinchin bridges.
- `ContinuedFractionBridge/` — equivalence of the `cf_aux` Euclidean state machine with mathlib's `GenContFract.of` (`cf_aux_full_matches_mathlib_strong`), convergent denominators, Fibonacci/termination bounds.
- `PostProcessingAndMeasurement/` — the `r_found` recovery branches, partial-measurement basis/orthogonality, and `QPE_MMI_correct_from_orbit` (the peak-probability step from the modular-orbit decomposition).
- `SuccessProbability/` — the headline `Shor_correct_var_conditional` (`SpecializedShorVersion.lean`), Tier-3 number-theory / circuit obligations, QPE-eigenstate dim-casts, and the modular-multiplier interface.

## Naming

Load-bearing audit vocabulary (Real/Faithful/Measured/Weld/…) is defined once in the repo-root
[GLOSSARY.md](../../../docs/reference/GLOSSARY.md). Folder-specific convention: everything is in the flat
`namespace FormalRV.SQIRPort` (the SQIR/Coq port), and the on-disk path was formerly the
non-descriptive `Shor/Shor/Part1..4.lean`.

## Related

- [../PostQFT/](../PostQFT) — ideal inverse-QFT matrix and the discharged `QPE_MMI_correct` / `Shor_correct_var`.
- [../OrderFinding/](../OrderFinding) — the modular-multiplier eigenstates / orbit decomposition and the elementary totient bound this chain consumes.
- [../README.md](../README.md) — the `FormalRV.Shor` layer overview (headline theorems, worked `7ˣ mod 15` example, status).
