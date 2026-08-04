# GE2021 coherent-QFT program — GLOBAL SPEC MAP and MILESTONE PLAN

**Subject program (confirmed):** `ge2021IdealQFTFullShor`
(`FormalRV/Shor/Program/GE2021IdealQFT.lean:209-243`) — Gidney–Ekerå 2021 with the **coherent
(ideal) QFT**, gadget env `idealEnv := ge2021IdealQFTGadgets ++ GE2021Paper.env`.
`GadgetEnv.find` is `List.find?` ⇒ **first match wins**.

**Target:** the finished analytic proof
`Audit/GidneyEkera2021/Capstone/GE2021FromZeroEndToEnd.lean:118` (`ge2021_from_zero_end_to_end`,
about `P_phys`).

Everything below is **derived from source in this session**, not inherited. Where a prior claim was
checked and found wrong, that is marked ⚠.

---

## §0. What was verified before planning

| Fact | Method | Result |
|---|---|---|
| reachable gadget set | call-graph extraction from source | **exactly 33**, name-for-name identical to `GadgetLedger.reachableGadgets` ⇒ that hand-written list is **confirmed**, no longer `#guard`-grade |
| dependency layering | transitive closure | **9 layers, L0…L8** (below) |
| body anchoring | shape search (`lib "g"` / `.find "g"` → `= some <body>`) | **30/33**; gap = `cuccaroAdder`, `cuccaroMajChain`, `cuccaroUmaChainRev` |
| anti-vacuity discharged | `rulesOut*` theorems | **30 theorems**, covering 25/33 gadgets |
| spec discharge | `*_discharged` theorems | **31 theorems**, covering 21/33 gadgets |
| column size | theorem census | **411 theorems** across 17 modules |
| ideal-QFT read stage's true unitary | exact matrix simulation, 32 checks / 8 negative controls | `(BR_a ⊗ BR_b) ∘ twoRegQFT(a,b)` |

---

## §1. THE GLOBAL MAP — 9 layers

```
L8  gModExpIdealLoaded                                      ← stage (4) of the program
L7  gMultiplicationRwLoaded
L6  cosetPrepFromZero          gMultiplyAddRwLoaded          ← stage (1)
L5  mulInPlaceConst            gLaRwAtLoaded
L4  mulAccConst                gLaRunwayAt
L3  addConstInto  ctrlAddConst  gRunwayAdd
L2  cuccaroAdder               relocAdder
L1  cuccaroMajChain  cuccaroUmaChainRev  relocMajChain  relocUmaChainRev
    accYSwapG   ge2021Unlookup   unaryQROMSegCoh (self-recursive)   gIdealIQFT ← stage (5)
L0  cuccaroMAJ  cuccaroUMA  cxCascade  cPrepConst  cPrepMasked  copyWindowTo
    powerProduct  maskedPhaseFlips  powerProductRelease
    hadamards ← stage (2)      gExpAllMeasure ← stage (6)      gIdealIQFTRead
```

**Two independent columns.** The *arithmetic* column (L0–L8, everything under `gModExpIdealLoaded`
and `cosetPrepFromZero`) and the *QFT* column (`gIdealIQFTRead → gIdealIQFT`, plus `hadamards` and
`gExpAllMeasure`). They meet only at the top-level `⨾` spine. **This split is the plan's backbone:
the QFT column reaches `P_phys`; the arithmetic column does not and cannot** (§3).

**Unitary / channel split** (from `GadgetLedger`, 20/13): the 13 channel gadgets are the 6 that
carry `H`/`measure`/`cif` directly — `hadamards`, `gExpAllMeasure`, `gIdealIQFTRead`,
`unaryQROMSegCoh`, `ge2021Unlookup`, `powerProductRelease` — plus the 7 that reach them through
callees (`cosetPrepFromZero`, `gModExpIdealLoaded`, `gIdealIQFT`, `gMultiplicationRwLoaded`,
`gMultiplyAddRwLoaded`, `gLaRwAtLoaded`, `gLaRunwayAt`).

**The rail.** `Circ --instantiate--> Circ --toBaseCom--> BaseCom --c_eval--> Superoperator`.
The `Gate` rail is **dead for any channel gadget**: `Circ.toGate` sends H/Rz/measure/cif/prim/call/inv
to `Gate.I` and **`.ctrl _ b => b.toGate env` drops the control** (`GateLang.lean:284-296`). It is
legitimate *only* on the pure-reversible L0 leaves (`cuccaroMAJ_is_repo_gate` uses it correctly).

---

## §2. DEFECT REGISTER

| # | Severity | Defect | Evidence |
|---|---|---|---|
| D1 | **CRITICAL** | The ideal read stage's reference unitary is **wrong in three places**. `IQFTStageSpec.shiftedIQFT` (= `map_qubits (expWire+·) (IQFT nExp)`) is FALSE at the shipped stage for **two independently sufficient reasons**. | measured: C6b (block structure alone), C6c (absent bit-reversal alone), `validate_idealqft_reference_unitary.py` |
| D2 | **CRITICAL** | The correction to `P_phys`'s QFT factor is **two-sided**, and **no one-sided relabelling form exists**: `L = BR_perblock ∘ (liftedTwoRegQFT ∘ flatControlBitReverse) ∘ BR_joint`. `P_phys`'s reversal is **joint** (wire 0↦5); the stage's is **per-block** (wire 0↦3). | C5a/C5b, NC-D1/D2/D3 |
| D3 | **HIGH** | `ProgramStageLedger.ProgramIsTheNest` is **unsatisfiable** at the shipped program: `seqAll`'s spine always ends `… ⨾ skip`, the program's ends in a `forRange`. `Circ` is a plain inductive with `DecidableEq`, so no stage list works. | read `seqAll` (`ProgramStageLedger.lean:42-45`) vs `QFTSwap.ideal_program_decomposes` |
| D4 | **HIGH** | A **whole-program `realizes` against `P_phys` is FALSE, not open**: stage-4 modexp is a feed-forward channel (`unaryQROMSegCoh` applies `H;CX;H` to a *live* address wire on a mid-circuit outcome), `P_phys`'s oracle slot is a reversible `Gate`. Three prose headers assert it. | `GidneyPrograms.lean:275-279`, `Core/Gate.lean:28-34` |
| D5 | MEDIUM | **3 gadgets lack a body anchor**: `cuccaroAdder`, `cuccaroMajChain`, `cuccaroUmaChainRev`. Their specs are about local bodies never tied to the shipped env (V5). They are on the live path via `gRunwayAdd → cuccaroAdder`. | shape search, two methods agreeing |
| D6 | MEDIUM | **8 gadgets carry no discharged anti-vacuity**: `cuccaroAdder`, `mulInPlaceConst`, `maskedPhaseFlips`, `unaryQROMSegCoh`, `ge2021Unlookup`, `gRunwayAdd`, `gMultiplyAddRwLoaded`, `hadamards`. | `rulesOut*` census |
| D7 | MEDIUM | `IdealBandSeam`'s `∃ c, … = some c` blocks `none` but **not** `some Com.cskip`. | `PinnedSeam.lean:120-125` says so itself |

⚠ **Scope correction on D7's neighbour:** `free_pref_seam_is_exactly_lowering` applies only to the
**existential closure** `∃ Pref, …`. With `Pref` *pinned* the seam is strictly stronger than
lowering. So `IdealBandSeam` must be **kept and pinned**, not deleted.

---

## §3. THE HONEST REACH

### ⚠⚠ RETRACTED — D4 WAS NOT AN OBSTRUCTION. I GOT THIS WRONG.

An earlier version of this section said the arithmetic column "cannot" reach `P_phys` because D4 is
"a theorem-shaped obstruction, not a missing proof", and that a whole-program `realizes` is
**FALSE, not open**. **That inference is wrong, and it is now refuted in Lean.**

The error: I aimed at `P_phys`'s **`Gate`-valued oracle slot** and concluded that a program whose
modexp is a feed-forward channel could never match it. But the finished proof ALSO exists on a
**channel** object, and the repo already welds the two:

* `measuredUnaryPipeline : BaseCom (…)` — a genuine feed-forward channel
  (`Oracle/Measured/EHMeasuredUnaryPipeline.lean:162`)
* `P_meas_eq_P_phys` (`Oracle/Measured/EHMeasuredUnaryMultiRun.lean:299`) — **proved**,
  `#verify_clean`, **no `EHNoWrap`, no residual ancilla-cleanliness** (the `WorkspaceCleanW` premise
  is discharged internally at `EHMeasuredUnaryPipeline.lean:145`)
* `ehMul_measuredUnary_from_zero_factors_end_to_end_FULL` (:360) — the same five conjuncts as
  `ge2021_from_zero_end_to_end`, carried on the measured object

`IdealQFT/MeasuredOracleTarget.lean` turns that into the refutation, and the refutation FIRES at the
repo's real RSA configuration `N = 3599 = 59·61` (`the_refutation_fires_at_the_repo_witness`):

* `realising_phys_does_not_force_measurement_freedom` — a `BaseCom` carrying literal `Com.meas`
  nodes DOES realise `P_phys`;
* `realising_phys_does_not_force_gate_expressibility` — Gate-expressibility is NOT necessary, so
  `PhysFactorScope`'s refutation transfers **nothing** to the seam.

⚠ Both `PhysFactorScope`'s theorems and these are TRUE. **The error was the inference between
them** — "not a `Gate` channel" does not imply "cannot reach `P_phys`". That is the same
right-conclusion/wrong-cause defect the audits caught twice elsewhere in this column, committed by
me at the top level, and caught only because the user asked why a finished proof needed new
mathematics.

### THE ACTUAL REACH

`Circ.toBaseCom` produces a `BaseCom`; the finished proof has a `BaseCom` form. So the whole-program
route is **OPEN, not obstructed**, and the residue is ONE named obligation:

> `ProgramChannelMatchesMeasuredOracle` — the shipped program's lowered channel equals
> `measuredUnaryPipeline`'s at `|0…0⟩`.

With it, `programLowering_realises_phys_of_channel_matches` delivers `P_phys` for the shipped
program. It is a **circuit-identification** obligation, not analysis — i.e. exactly the refactor
this task was scoped as. `realisesPhys_congr_channel` proves the seam constrains exactly one matrix,
so no syntactic predicate can refute it; only a channel disagreement can.

---

## §4. MILESTONES

Each has a concrete exit test. **R** = required for the headline; **O** = optional.

### STATUS (updated as work lands)

| ID | State | Evidence |
|---|---|---|
| M1 | **CLOSED** | 3 body anchors + controls in `Coset/Bodies.lean`; all 33 reachable gadgets now anchored |
| M2 | **CLOSED** | `IQFTStageSpec` §1b–§4; `idealReadRef` replaces the refuted `shiftedIQFT`; module still 0 theorems (TIER 0) |
| M3 | **CLOSED** | `seqAll` gained `| [s] => s`; `StageNest.ideal_program_is_the_nest := rfl`; `PinnedSeam.seqAll_lowers` repaired to 3 cases |
| M4a | **CLOSED** | `GadgetAntiVacuityArith.lean` — 52 thms; every `rulesOut*` paired with a `_fails_at_*` control and `_hypotheses_inhabited` |
| M4b | **CLOSED** | `GadgetAntiVacuityChannel.lean` — 49 thms, on the channel rail (`comOps`, not `applyNat`) |
| M5 | **CLOSED** | `SignedLoopGen.lean` — `lowersToUnitary_seq` + `_forRange_of_body` (+ H/Down arms). ⚠ one false docstring (`mzRecord` shape) under repair |
| M8 | **CLOSED** | `ReadIndexMap.lean` — discharges all three `§1d` obligations, with the EXACT conditions derived: `ReadIndexIsNotIdentity a b ↔ (2 ≤ a ∨ 2 ≤ b)`, `ReadIndexIsNotTheJointReversal a b ↔ BothBlocksNonEmpty a b`; `readIndex_unique` pins the map |
| M11 | **PARTIAL** | `PhysFactorScope.lean` — theorems true but the headline was OVER-DETERMINED (see below); attribution under repair |
| M12 | **PARTIAL** | `BandSeamOps.lean` — strengthening is content-free AT THE SUBJECT (`IdealBandSeamOps ↔ IdealBandSeam`) and the headline's hypothesis is UNSATISFIABLE; under repair |
| M6/M7 | in progress | the read-stage lowering + unitary identity |
| M9, M10, M13, M14 | open | M9 is OFF the critical path (M6/M7/M10 are parametric in `dim`/`expWire`/`a`/`b`) |

**Build state**: root closure 2136 modules (all new work inside it, verified by census); `lake build
FormalRV.Shor.ProgramAdapters` → 6559 verifier ACCEPTS, **0 errors, 0 REJECTS**; `check_layering`,
`check_closure`, `check_claims` all exit 0.

### ⚠ TWO AUDIT REFUTATIONS WORTH RECORDING AS METHOD

1. **Over-determined refutation (M11).** `LoweringIsAGateChannel` measures *Gate-expressibility*,
   not measurement-freedom. Since `Gate` = {I,X,CX,CCX,seq} has no `H`, a single `Circ.H` already
   falsifies it — so a theorem presented as attributing failure to the ORACLE axis is in fact
   caused by the QFT axis. **A true theorem can still be misattributed**, and the anti-vacuity row
   cited a control that was itself a counterexample to the attribution.
   Also: `P_phys` is a product of FOUR factors, only one of which is `Gate`-valued — so
   "the whole program's channel is a `Gate` channel" was never the seam anyone asserted.
2. **Vacuous-at-the-subject (M12).** A strengthening can be a genuine strengthening on ARBITRARY
   programs and simultaneously *equivalent* to what it strengthens at the SUBJECT term. Here
   `IdealBandSeamOps ↔ IdealBandSeam` at `ge2021IdealQFTFullShor`, because the shipped program's
   4th stage is a bare `Circ.X` that lowers unconditionally, so `0 < comOps` is automatic.
   ⇒ **always evaluate a new guard AT the subject, not only on surrogates.**

| ID | Title | Gadgets / objects | Exit test | Dep | Effort | R/O |
|---|---|---|---|---|---|---|
| **M1** | Close the 3 missing body anchors | `cuccaroAdder`, `cuccaroMajChain`, `cuccaroUmaChainRev` | 3 `rfl` theorems `lib "g" = some <body>`, `#verify_clean` each | — | SMALL | R |
| **M2** | Repair the read-stage spec (D1) | `IQFTStageSpec` | `idealReadRef a b := (BR_a ⊗ BR_b) ∘ twoRegQFT(a,b)` in a proof-free module, with `expWire+(a+b) ≤ dim`, `0<a`, `0<b` as **fields**; plus `iqftStage_shiftedIQFT_is_refuted` naming both reasons | numerics ✅ | SMALL | R |
| **M3** | Repair `seqAll` (D3) | `ProgramStageLedger` | add `| [s] => s`; then `ProgramIsTheNest ge2021IdealQFTFullShor stages := rfl` against `ideal_program_decomposes` | — | SMALL | R |
| **M4** | Discharge the 8 missing anti-vacuity clauses (D6) | the 8 in D6 | one `rulesOut*` theorem each, each with an **attributable** control in the style of `copyWindow_rulesOutIdentity_fails_at_zero` | M1 | MEDIUM | R |
| **M5** | Generalise the loop rule to `useq` cells | `SignedLoop` | `lowersToUnitary_seq` + `lowersToUnitary_forRange_of_body`; instantiate at the **real** `cphase ⨾ H` cell and discriminate by a **named** gate (`BaseUCom.H (expWire+g)`), not by `≠ cskip` | — | MEDIUM | R |
| **M6** | The read stage lowers to the reference | `gIdealIQFTRead`, `gIdealIQFT` | `idealIQFTStage_lowersToUnitary` via `comUnitary`/`LowersToUnitary`; leaves `rfl`, loops by M5 | M2, M5 | MEDIUM | R |
| **M7** | The matrix identity | — | `uc_eval (M6's fold) = uc_eval (idealReadRef …)`, with the `dim` side condition shown **load-bearing** (at `dim < expWire+a+b` the LHS is 0 by `pad_u_ill_typed`) | M6 | LARGE | R |
| **M8** | Name the bit-reversal reconciliation (D2) | — | a named obligation `ReadIndexIsBitReversed`, discharged as a **classical index map on the record band** (not a circuit change — `Circ` has no SWAP), with the two-sided form stated explicitly | M2 | MEDIUM | R |
| **M9** | Layout-matched environment | `idealPhysEnvG` | exponent register at base 0, `bits ≥ 9`, arithmetic + disjointness guards **proved** (copy `MatchedEnvLayout`'s proof pattern); non-degeneracy proved, not `#guard`ed; ⚠ fork the `ArrEnv` (`Tbar` depends on `wExp+wMul`) | — | LARGE | R |
| **M10** | The weld to `P_phys`'s factor | — | `idealIQFTStage_is_the_phys_qft_factor`, with `0<a`, `0<b`, dimension match as **fields**, plus `phys_factor_is_not_the_identity` | M7, M8, M9 | MEDIUM | R |
| **M11** | Record D4 as an attributable theorem | — | `idealPhysInst_lowering_is_not_measFree` naming a **specific** `Com.meas` node, + `phys_oracle_slot_is_reversible`; replaces 3 prose headers | — | SMALL | R |
| **M12** | Strengthen `IdealBandSeam` (D7) | — | add `hOps : 0 < comOps c`; keep `Pref` **pinned** | — | SMALL | O |
| **M13** | Trace/positivity | — | instantiate `toBaseCom_trace_preserving` + `BaseComPositivity` so the band number is a probability | M9 | MEDIUM | O |
| **M14** | Arithmetic-column discharges | the 12 lacking `*_discharged` | one discharge each | M1, M4 | LARGE | O |

**Ordering rationale.** M1–M3 are independent one-liners that remove three known-false or
unanchored objects — do them first so nothing downstream is built on them. M2 must precede M6/M7
because proving against `shiftedIQFT` would be **proving a false statement**. M9 is required only
for M10 (the width floor binds at the final weld only, not the transport). M14 is the bulk of the
remaining work and is *not* on the critical path to the headline.

---

## §5. KEY REUSE (do not rebuild)

- `comUnitary : BaseCom dim → Option (BaseUCom dim)` — total, `none` **exactly** at `Com.meas`
  (`SignedCircBridge.lean:46-53`); `LowersToUnitary` (:108-111); `c_eval_of_comUnitary` (:67).
  **28 uses, all in the Gidney2025 column, zero in GE2021.**
  ⚠ Prefer over `flattenU`, which is total and *silently forgets every measurement*.
- `semiClassicalTwoRegIQFT_bornMarginal_lifted_holds (a b t) (0<a) (0<b)`
  (`QFT/SemiClassical/SemiClassicalTwoRegIQFT.lean:1226`) — **the mid-circuit-measure → Born
  transfer, already proved.** Refutes the "terminal Born doesn't transfer" pessimism.
- `uc_eval_map_qubits_countdown` / `_inverse_qft_phase_ladder` / `_IQFT_decomp`
  (`SemiClassicalTwoRegIQFT.lean:541-620`) — arbitrary base, arbitrary ambient dim. The relocation
  engine; `PinnedSeam.lean:955-958`'s "not built" note is **stale**.
- `idealQFT_program_lowers` / `idealQFT_lowerReadyUC` / `idealQFT_hcall_is_satisfiable`
  (`IdealQFT/Semantics.lean:127-204`) — lowering is **already discharged**.
- `QFTSwap.ideal_program_decomposes` (`rfl`) — the 7-stage split is already kernel-anchored.
- `PhaseCert` (`ProgramAdapters/PhaseCert.lean:88-101`) for the ladder — **not** `GadgetCert`,
  whose sign is a `Bool` and cannot express `exp(-iπ/2^k)`.

## §6. STANDING HAZARDS

`instantiate`, never `expand` (not capture-safe; fuels are incomparable; under-fuelling is silent).
`lowerReady`, never `comReady` (proved unsound). Non-triviality by **count** (`comOps`), never by
shape (`≠ cskip` / `useq` head prove nothing). Empty ranges lower to `Com.cskip`, so a width-0
measured gadget lowers to a *unitary*. `lowers` is totality, **not** well-typedness — `toBaseCom`
has no `< dim` check, and `uc_eval` is the **zero matrix** on an ill-typed leaf.
