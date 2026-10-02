# FormalRV — API Index

The ~20 declarations a fresh agent should **search first** (before grepping the whole repo). Grouped by
role. Per the plan (C5), this index is **cross-validated in CI** against `Audit/HEADLINES.lean` (the
build-gated ledger) and `claims.yaml` — every name here must exist and, for headlines, appear in the
ledger. Do not hand-edit a name here without updating both.

Dependency direction: internal theorems → **Public** → `Audit/HEADLINES` (a consumer/verifier, never a
dependency of Public).

## Paper headline capstones (the build-gated ledger — `Audit/HEADLINES.lean`)
| Theorem (FQN) | Meaning |
|---|---|
| `Audit.GidneyEkera2021.GE2021FromZeroEndToEnd.ge2021_from_zero_end_to_end` | GE2021, from \|0…0⟩: literal circuit, quantum success + s-run + E(shots) + recovery + factoring. |
| `Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity.ehMul_from_zero_measured_density_success_BennettRev` | Measured-density success on the literal measured Bennett pipeline at the count-optimal oracle. |
| `Audit.GidneyEkera2021.EHMeasuredUnaryPCSCFused.ge2021_measuredUnaryPCSC_fused_factors_at_paper_count` | Factoring **at the paper's Toffoli count** (fused semi-classical measured-unary oracle). |
| `Audit.GidneyEkera2021.EHResourceRealCircuitPhys.ge2021_realCircuit_multiRun_separating_end_to_end_phys` | Physical from-\|0…0⟩ resource circuit: multi-run separating success, end to end. |
| ~~`CFS.gidney25_welded_EH_end_to_end_unconditional`~~ | **WITHDRAWN 2026-07-25 — DELETED, VACUOUS.** Gidney 2025 has **no** end-to-end correctness headline. The contradiction is gated as `CFS.ehWelded_hypotheses_are_inconsistent`; the same bundle is proved to kill 7 further gated theorems in `CFS.MaskVacuity` (incl. the A2 endpoint `ehPhiUnit_A2_transfer_unconditional`). |
| `Audit.Gidney2025.MarginalCongr.gidney25_coherentOracle_claim2_ledger_unified` | One theorem/one object: the efficient circuit factors RSA-2048 **and** its oracle costs the exact Toffoli vector. |
| `Audit.CainXu2026.cainxu_compiled_unconditional_ledger` | Compiled physical Shor from \|0…0⟩ factors N, well-typed, full resource vector — unconditional. |

## Vanilla / textbook Shor + the certified obligation
| Theorem (FQN) | Meaning |
|---|---|
| `SQIRPort.Shor_correct_var` / `…Shor_correct_verified_no_modmult_axioms` | Order-finding succeeds ≥ κ/(log₂N)⁴ with a constructive modular multiplier; axioms = the 3 standard only. (`Shor/Main.lean`, `Shor/PostQFT/PostQFTCompletion.lean`) |
| `Shor.GidneyInPlace.Capstone.E2RunwayShorFinal.gidney_inplace_coset_shor_succeeds_fully_unconditional` | Coset in-place multiplier: fully-unconditional success vs the explicit Shor floor. |
| `Verifier.…verified_guarantees` / `VerifiedShorOnCode` | The airtight Shor-on-LP-code obligation contract (`Verifier/ShorSpec.lean`). |

## The load-bearing backend seam + reusable contracts (start here for arithmetic work)
| Declaration (FQN) | Role |
|---|---|
| `Arithmetic.MCPBridge.Shor_correct_parametric_modmult` | **The parametric seam.** Success bound over any `f : Nat → BaseUCom` satisfying `ModMulImpl`. Two backends ride it today. |
| `SQIRPort.MultiplyCircuitProperty` / `SQIRPort.ModMulImpl` | The semantic spec (Prop-only) of a modular multiplier / per-QPE-iterate family. |
| `ModMult.Internal.Family.f_modmult_circuit_verified_bits` (+ `…_MMI`) | The verified reference modmult family — the target of the f-seam adapter (plan B1.9). |
| `Shor.VerifiedShor.VerifiedModMulFamily` (+ `.shorCorrect`, `correct_general_via_interface`) | The swappable mod-mul family contract; headline factors through it. |
| `Shor.VerifiedShor.ControlledModAddImpl` / `ControlledModAddLayout` | The controlled-mod-add contract (the Cuccaro micro-contract pilot's subject). |
| `Arithmetic.Adder` (+ `cuccaroAdder`, `gidneyAdder`) | The adder contract with two real backends — the low-risk micro-contract template. |
| `Framework.CostModel` / `Framework.ResourceEstimate` | The resource contract, proven once over any instance. |
| `System.…SpaceTimeInvariant` / `PPMScheduleCert` | The schedule/invariant certificate framework. |
| `Resource.HasResourceCount` | The IR-agnostic honest-counter interface (`Resource/Interface.lean`). |

## Frozen program layer (Phase 1A — greenfield, does not exist yet)
`ShorLanguage.Syntax` · `Shor.Program.orderFindingProgram` · `Shor.Program.Spec` (`ShorPre`/`ShorPost`) ·
`Shor.Program.AuditManifest` — see plan B1 and `docs/reference/ARCHITECTURE.md` §3. These are the frozen boundary
(CODEOWNERS-gated).
