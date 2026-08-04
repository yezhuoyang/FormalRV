/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MeasuredOracleTarget
  ══════════════════════════════════════════════════════════════════════════════
  ★★★★★★ **THE "CEILING" IS WRONG — SAID PLAINLY.**  The claim under test was

      *"a whole-program `realizes` against `P_phys` is FALSE, because the program's stage-4 modexp
        is a feed-forward CHANNEL while `P_phys`'s oracle slot is a reversible `Gate`."*

  Its REASON is false, and this file proves it.  A feed-forward measured `BaseCom` — one carrying
  literal `Com.meas` nodes, `measFreeB = false` — ALREADY reaches `P_phys`'s Born value, POINTWISE,
  in the finished Audit column:

  * `EHMeasuredUnaryMultiRun.P_meas_eq_P_phys` (`…/Oracle/Measured/EHMeasuredUnaryMultiRun.lean:299`)

        `P_meas S wEmax wMmax cm rest ginv y_inv_inv params wY wX nX nY hA hB`
          `= P_phys S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv hb1 … hbudget2 hstc hA hB`

    where `P_meas x` is `partialMeasDensity … (pairIdx x) (c_eval (measuredUnaryPipeline S …)
    (pureDensity (basis0 …)))` — the control marginal of the CHANNEL of a `BaseCom` whose modexp
    stage is Gidney's measured √-unlookup fold.
    HYPOTHESES (all mechanical): the schedule pins `hwX/hwY/hnXeq/hnYeq`, `hb1 : 1 ≤ cm+rest`,
    `hbudget2`, `hstc`, `hA`, `hB`, and the bundled `params : EHMulConcreteSideConditions`.  **No
    `EHNoWrap`, no ancilla-cleanliness side condition is left over** — the `WorkspaceCleanW`
    workspace hypothesis is DISCHARGED inside `measuredUnaryPipeline_channel` from
    `EHMeasuredUnaryPipeline.ehInitBasis_workspaceCleanW` (the from-|0…0⟩ init basis is clean), and
    the twin↔original oracle swap is `EHGrayBennettPipelineWeld.oracleAction_BennettRev_eq`.
  * `EHMeasuredUnaryMultiRun.ehMul_measuredUnary_from_zero_factors_end_to_end_FULL` (`:360`) then
    carries Track A's ENTIRE five-conjunct headline — s-run separating mass floor, strict
    positivity, expected-shots law, real lattice recovery, RSA factor extraction — onto the
    MEASURED object, `P := P_meas`.
  * The same is re-transported to the paper-consistent zero-ancilla select-swap object by
    `EHMeasuredUnaryPC.P_meas_PC_eq_P_meas` (`…/Oracle/MeasuredPC/EHMeasuredUnaryPC.lean:865`, extra
    hypothesis `2 ^ wEmax ≤ cm + rest`) and
    `…ehMul_measuredUnarySplitPC_from_zero_factors_end_to_end_FULL` (`:897`).

  ⇒ **Being a feed-forward channel rather than a `Gate` is NOT an obstruction to `P_phys`.**  §3
  states that as theorems, not prose: `realising_phys_does_not_force_measurement_freedom` and
  `realising_phys_does_not_force_gate_expressibility` refute the two universally-quantified
  inferences the ceiling needed, with the shipped measured pipeline as witness.

  ⚠ Note the earlier partial `EHMeasuredUnaryEndToEnd` (same directory) DOES say the multi-run
  transport is blocked and that `P_meas = P_phys` is *"ILL-POSED — different Hilbert dims"*.  That
  module is SUPERSEDED: `EHMeasuredUnaryMultiRun`'s header says so explicitly (*"That claim was
  WRONG"*), and both objects are at the ONE width `fullDimM` below.  Anyone re-deriving the ceiling
  from the older file's header is reading a retracted claim.

  ## RECONCILIATION WITH `PhysFactorScope` — nothing there is contradicted

  `PhysFactorScope.wholeProgramLowering_is_not_a_gate_channel` (and its two axis variants) remain
  TRUE, and are USED here rather than weakened.  That module is already explicit that
  `LoweringIsAGateChannel` measures `Gate`-EXPRESSIBILITY and *"is NOT `realizes P_phys`, and
  refuting it is NOT refuting `realizes P_phys`"*.  §3 supplies the converse half as a theorem: the
  seam does not IMPLY `Gate`-expressibility either, because a witness satisfying the seam provably
  fails it.  §2 proves `measFreeB (measuredUnaryPipeline S …) = false`; PhysFactorScope's own
  `phys_oracle_slot_is_reversible` proves every `gateCom dim g` has `measFreeB … = true`; hence
  `measuredUnaryPipeline_is_not_a_gate_com` — **on the MEASUREMENT axis**, precisely the axis the
  ceiling named.

  ## WHAT IS PROVED HERE

   * §2 the measured pipeline is genuinely feed-forward: a `Com.meas` is reached through the whole
     shipped nesting — shared √-release → measured lookup-add → mul-window step → window pass →
     in-place rung → modexp fold → two-base oracle → pipeline.  Hypotheses: `0 < cm + rest`,
     `0 < mulNumWin (cm+rest) wMmax`, `0 < numWindows (ℓ+m) wEmax` — all three are Track A's own
     `hb1`, `hnw0`, `hnX`.  Non-degeneracy is by a NAMED NODE (`Com.meas` of `sharedRelAux`), not by
     shape.
   * §3 `measured_channel_realises_phys` (the positive statement), and the two refutations.
   * §4 the CORRECTLY-AIMED whole-program seam `ProgramLoweringRealisesPhys`, its channel-only
     sufficient condition `ProgramChannelMatchesMeasuredOracle`, and the transport
     `programLowering_realises_phys_of_channel_matches`.  The hypothesis mentions no `Gate`
     whatsoever — that is the point.  Also `realisesPhys_congr_channel`: the seam constrains exactly
     ONE matrix, `c_eval C (pureDensity (basis0 fullDimM))`, so no syntactic predicate can refute it.
   * §5 what the seam BUYS (`realiser_inherits_the_separating_mass_floor`) and an anti-vacuity
     control (`realisesPhys_is_a_real_constraint`): under Track A's own conjunct (ii) the constraint
     is not satisfiable by an arbitrary channel.

  ## WHAT IS **NOT** PROVED — the residual, named

  `ProgramChannelMatchesMeasuredOracle` itself: that the ideal-QFT program's lowered `BaseCom` has
  the SAME channel at `|0…0⟩` as `measuredUnaryPipeline`.  That is now the ONLY thing between the
  shipped program and `P_phys`, and it is a CIRCUIT-IDENTIFICATION obligation, not analysis — the
  analysis (`EHNoWrap`, the deviation, the separating mass, the lattice recovery) is already closed
  on `P_meas`.  Nothing here asserts the seam is true.  In particular §4's `Prop`s are DEFINITIONS
  plus an implication; the only unconditional facts about the shipped program used here are
  `Semantics.idealQFT_program_lowers` (it lowers at every width) and PhysFactorScope's refutations.

  ⚠ **AND I HAVE NOT SHOWN `ProgramChannelMatchesMeasuredOracle` IS SATISFIABLE EITHER.**  It may
  well be FALSE AS LITERALLY STATED, for a shallow reason that a reader must be warned about:
  `PhysFactorScope`'s §4c note and `ReadIsTwoRegQFT` record that the shipped read stage relates to
  `P_phys`'s QFT factor **two-sidedly** — `stage = BR_perblock ∘ (liftedTwoRegQFT ∘
  flatControlBitReverse) ∘ BR_joint` — and `ReadIndexMap.readIndexMap` is exactly the residual
  index permutation, non-identity whenever `2 ≤ a ∨ 2 ≤ b`.  A bit-reversal relabelling of the
  control register does not change a channel's *existence* but DOES permute which index carries
  which Born value, so the honest expectation is that the true seam is `physMarginalOf … C ∘
  readIndexMap = P_phys`, not the un-permuted equation.  ⇒ before attacking
  `ProgramChannelMatchesMeasuredOracle`, FIX THE SPEC: decide the index convention against
  `.recycle_design/validate_idealqft_reference_unitary.py` first.  §4 is stated in the un-permuted
  form deliberately, so that this choice is VISIBLE rather than silently baked in.

  Kernel-clean: no `sorry` / `admit` / `decide` / `native_decide` / new axiom; `#verify_clean` on
  every deliverable.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope
import FormalRV.Audit.GidneyEkera2021.Oracle.Measured.EHMeasuredUnaryMultiRun
import FormalRV.Audit.GidneyEkera2021.Capstone.GE2021MeasuredWitness
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MeasuredOracleTarget

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (arrs)
open FormalRV.Shor.Program.GE2021IdealQFT (ge2021IdealQFTFullShorInst idealEnvG)
open FormalRV.Shor.ProgramAdapters.CircBaseComMeasFragment (measFreeB)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope
  (gateCom phys_oracle_slot_is_reversible)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics (idealQFT_program_lowers)
open FormalRV.Shor.MeasuredQPE (pureDensity partialMeasDensity)
open FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore (basis0)
open FormalRV.Shor.MeasuredBabbushLookupAddShared (sharedRelAux sharedWordRelease)
open FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAdd (measuredLookupAddUnary)
open FormalRV.Audit.GidneyEkera2021.EHWindowStepMeasuredUnary (expWindowStepOfAtMulMeasuredUnary)
open FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryOracleChannel
  (passMeasuredUnary ehWindowInPlaceReducedAtMulMeasuredUnary foldInPlaceMeasuredUnary
   ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary)
open FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPipeline (measuredUnaryPipeline)
open FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryMultiRun (P_meas P_meas_eq_P_phys)
open FormalRV.Audit.GidneyEkera2021.EHMulConcreteCapstone (EHMulConcreteSideConditions)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW widthsOf numWindows prefixW_widthsOf)
open FormalRV.Audit.GidneyEkera2021.EHResourcePhysNonvacuous (witnessS)
open FormalRV.Audit.GidneyEkera2021.GE2021MeasuredWitness (measured_sideConditions_witness)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (eBaseDefaultVMul expTopIdxVMul)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep (totalTC)
open FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitPhys (P_phys)
open FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitCapstone (pairIdx)
open FormalRV.Shor.EkeraHastad.EkeraEndToEnd (goodOutcomes)
open FormalRV.Shor.EkeraHastad.EHMultiRunSeparating (sepGoodTuples)

set_option autoImplicit false

/-! ## §1. THE PINNED WIDTH — the ONE dimension both objects live at.

`P_phys`'s circuit and `measuredUnaryPipeline` are BOTH at
`expTopIdxVMul wEmax wMmax (cm+rest) (prefixW (widthsOf ℓ) + prefixW (widthsOf (ℓ+m))) + 2·(cm+rest)`.
This is exactly what `EHMeasuredUnaryMultiRun`'s header means by *"NOT a cross-dim weld"*, and it is
why the older `EHMeasuredUnaryEndToEnd` "different Hilbert dims" objection is retracted. -/

/-- The GE2021 measured/physical common width. -/
def fullDimM (S : EHWeldSetting) (wEmax wMmax cm rest : Nat) : Nat :=
  expTopIdxVMul wEmax wMmax (cm + rest)
      (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
        + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
    + 2 * (cm + rest)

/-- ⚠ V5 (transcription) — **AND NOTHING MORE.**  The PROPOSITION here is `x = x`; its entire
content is that the type ASCRIPTION `… : BaseCom (fullDimM …)` elaborates, i.e. that
`measuredUnaryPipeline`'s width is defeq to `fullDimM`.  If the pipeline's width drifted this would
stop elaborating and every statement below would break rather than silently retype.  Do not quote it
as a mathematical fact. -/
theorem measuredUnaryPipeline_typechecks_at_fullDimM (S : EHWeldSetting)
    (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv) :
    measuredUnaryPipeline S wEmax wMmax cm rest ginv y_inv_inv params
      = (measuredUnaryPipeline S wEmax wMmax cm rest ginv y_inv_inv params
          : BaseCom (fullDimM S wEmax wMmax cm rest)) := rfl

/-! ## §2. ⚠★★★★★★ THE WITNESS IS GENUINELY FEED-FORWARD — a `Com.meas` LOCATED in the shipped
measured pipeline.

Every step is a `Bool` identity on `measFreeB`, so the chain is ATTRIBUTABLE: if any layer stopped
containing a measurement, its lemma would stop elaborating.  This is what makes §3 a statement about
the MEASUREMENT axis rather than about Hadamards. -/

/-- The base case — the NAMED NODE.  Gidney's shared √-release peels one word bit as
`H ; measure`, so a single unpeeled bit already puts a literal `Com.meas` in the tree. -/
theorem sharedRelAux_succ_not_measFree (dim : Nat) (pos : Nat → Nat) (w W : Nat) (T : Nat → Nat)
    (k : Nat) (m : Nat → Bool) :
    measFreeB (sharedRelAux dim pos w W T (k + 1) m) = false := rfl

/-- The whole shared word release measures, as soon as the word has a bit (`0 < W`). -/
theorem sharedWordRelease_not_measFree (dim : Nat) (pos : Nat → Nat) (w W : Nat) (T : Nat → Nat)
    (hW : 0 < W) : measFreeB (sharedWordRelease dim pos w W T) = false := by
  obtain ⟨k, rfl⟩ : ∃ k, W = k + 1 := ⟨W - 1, by omega⟩
  exact sharedRelAux_succ_not_measFree dim pos w (k + 1) T k _

/-- GE2021's measured lookup-add (`self-clean read ; Cuccaro add ; √-release`) measures. -/
theorem measuredLookupAddUnary_not_measFree (w w1 w2 bits q_start : Nat) (T : Nat → Nat)
    (dim : Nat) (hb : 0 < bits) :
    measFreeB (measuredLookupAddUnary w w1 w2 bits q_start T dim) = false := by
  unfold measuredLookupAddUnary
  simp [measFreeB, sharedWordRelease_not_measFree dim _ (w1 + w2) bits T hb]

/-- The mul-window STEP (`copy-in ; copy-in ; measured lookup-add ; copy-back ; copy-back`)
measures. -/
theorem expWindowStep_not_measFree (dim wEmax wMmax wk wMj bits q_start w1 w2
    yBase eBase eOff jOff : Nat) (T : Nat → Nat) (hb : 0 < bits) :
    measFreeB (expWindowStepOfAtMulMeasuredUnary dim wEmax wMmax wk wMj bits q_start w1 w2
      yBase eBase eOff jOff T) = false := by
  unfold expWindowStepOfAtMulMeasuredUnary
  simp [measFreeB, measuredLookupAddUnary_not_measFree (wEmax + wMmax) w1 w2 bits q_start T dim hb]

/-- The mul-window PASS measures, as soon as it has one window (`0 < numWin`). -/
theorem passMeasuredUnary_not_measFree (dim wEmax wMmax wk bits q_start w1 w2
    yBase eBase eOff numWin : Nat) (Tfam : Nat → Nat → Nat) (hb : 0 < bits) (hn : 0 < numWin) :
    measFreeB (passMeasuredUnary dim wEmax wMmax wk bits q_start w1 w2
      yBase eBase eOff numWin Tfam) = false := by
  obtain ⟨n, rfl⟩ : ∃ n, numWin = n + 1 := ⟨numWin - 1, by omega⟩
  unfold passMeasuredUnary
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [measFreeB, expWindowStep_not_measFree dim wEmax wMmax wk _ bits q_start w1 w2
    yBase eBase eOff _ _ hb]

/-- The in-place modular-multiplication RUNG (`forward pass ; accY swap ; inverse pass`) measures. -/
theorem ehWindowInPlaceReducedAtMulMeasuredUnary_not_measFree
    (dim wEmax wMmax bits g_k g_kinv N : Nat) (w : Nat → Nat) (k : Nat)
    (hb : 0 < bits) (hn : 0 < mulNumWin bits wMmax) :
    measFreeB (ehWindowInPlaceReducedAtMulMeasuredUnary dim wEmax wMmax bits g_k g_kinv N w k)
      = false := by
  unfold ehWindowInPlaceReducedAtMulMeasuredUnary
  simp [measFreeB, passMeasuredUnary_not_measFree, hb, hn]

/-- The whole modexp FOLD measures, as soon as it has one rung (`0 < t`). -/
theorem foldInPlaceMeasuredUnary_not_measFree (dim wEmax wMmax bits N t : Nat)
    (w gSchedule ginvSchedule : ℕ → ℕ) (hb : 0 < bits) (hn : 0 < mulNumWin bits wMmax)
    (ht : 0 < t) :
    measFreeB (foldInPlaceMeasuredUnary dim wEmax wMmax bits N t w gSchedule ginvSchedule)
      = false := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  unfold foldInPlaceMeasuredUnary
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [measFreeB, ehWindowInPlaceReducedAtMulMeasuredUnary_not_measFree dim wEmax wMmax bits
    (gSchedule n) (ginvSchedule n) N w n hb hn]

/-- ★★★★★ **THE MEASURED TWO-BASE EH ORACLE IS A GENUINE FEED-FORWARD CHANNEL.** -/
theorem ehTwoBaseMeasuredUnary_not_measFree (dim wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ)
    (nX nY g ginv y_inv y_inv_inv : Nat) (hb : 0 < bits) (hn : 0 < mulNumWin bits wMmax)
    (hnX : 0 < nX) :
    measFreeB (ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary dim wEmax wMmax bits N
      wY wX nX nY g ginv y_inv y_inv_inv) = false := by
  unfold ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary
  exact foldInPlaceMeasuredUnary_not_measFree dim wEmax wMmax bits N (nY + nX) _ _ _ hb hn
    (by omega)

/-- ★★★★★★ **THE SHIPPED MEASURED PIPELINE MEASURES.**  `measFreeB … = false` here is a NAMED-NODE
fact, not a shape fact: the `false` is produced by the `Com.meas` of the shared √-release, reached
through seven layers of the shipped nesting.  Its three hypotheses are Track A's own `hb1`, `hnw0`,
`hnX`, so nothing new is assumed. -/
theorem measuredUnaryPipeline_not_measFree (S : EHWeldSetting)
    (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hb1 : 0 < cm + rest) (hnw0 : 0 < mulNumWin (cm + rest) wMmax)
    (hnX : 0 < numWindows (S.ℓ + S.m) wEmax) :
    measFreeB (dim := fullDimM S wEmax wMmax cm rest)
      (measuredUnaryPipeline S wEmax wMmax cm rest ginv y_inv_inv params) = false := by
  have horacle := ehTwoBaseMeasuredUnary_not_measFree
    (expTopIdxVMul wEmax wMmax (cm + rest)
        (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
          + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
      + 2 * (cm + rest))
    wEmax wMmax (cm + rest) S.N (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
    (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) S.g ginv S.y_inv y_inv_inv
    hb1 hnw0 hnX
  have key : measFreeB (measuredUnaryPipeline S wEmax wMmax cm rest ginv y_inv_inv params)
      = false := by
    unfold measuredUnaryPipeline
    simp [measFreeB, horacle]
  exact key

/-- …hence the pipeline is **not** the `BaseCom` of any reversible `Gate` — refuted on the
MEASUREMENT axis, via `PhysFactorScope.phys_oracle_slot_is_reversible` (every `gateCom dim g` has
`measFreeB … = true`). -/
theorem measuredUnaryPipeline_is_not_a_gate_com (S : EHWeldSetting)
    (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hb1 : 0 < cm + rest) (hnw0 : 0 < mulNumWin (cm + rest) wMmax)
    (hnX : 0 < numWindows (S.ℓ + S.m) wEmax) (g : Gate) :
    (measuredUnaryPipeline S wEmax wMmax cm rest ginv y_inv_inv params
      : BaseCom (fullDimM S wEmax wMmax cm rest)) ≠ gateCom (fullDimM S wEmax wMmax cm rest) g := by
  intro h
  have hfalse := measuredUnaryPipeline_not_measFree S wEmax wMmax cm rest ginv y_inv_inv params
    hb1 hnw0 hnX
  rw [h] at hfalse
  rw [phys_oracle_slot_is_reversible (fullDimM S wEmax wMmax cm rest) g] at hfalse
  exact Bool.noConfusion hfalse

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MeasuredOracleTarget.measuredUnaryPipeline_typechecks_at_fullDimM
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MeasuredOracleTarget.sharedRelAux_succ_not_measFree
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MeasuredOracleTarget.sharedWordRelease_not_measFree
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MeasuredOracleTarget.measuredLookupAddUnary_not_measFree
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MeasuredOracleTarget.expWindowStep_not_measFree
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MeasuredOracleTarget.passMeasuredUnary_not_measFree
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MeasuredOracleTarget.ehWindowInPlaceReducedAtMulMeasuredUnary_not_measFree
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MeasuredOracleTarget.foldInPlaceMeasuredUnary_not_measFree
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MeasuredOracleTarget.ehTwoBaseMeasuredUnary_not_measFree
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MeasuredOracleTarget.measuredUnaryPipeline_not_measFree
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MeasuredOracleTarget.measuredUnaryPipeline_is_not_a_gate_com

/-! ## §3. ★★★★★★ THE SEAM PREDICATE, AND THE TWO REFUTATIONS OF THE CEILING'S INFERENCE.

`RealisesPhys C` says: the control marginal of `C`'s CHANNEL, run from `|0…0⟩`, IS `P_phys`.  This
is the property `P_phys` actually asks of a circuit — a real-valued equation, no `Gate` anywhere. -/

/-- The control-register marginal of a `BaseCom`'s channel at the canonical joint control, run from
`|0…0⟩`; `0` off the good outcomes.  Same index shape as `P_phys`, by construction. -/
noncomputable def physMarginalOf (S : EHWeldSetting) (wEmax wMmax cm rest : Nat) (wY wX : ℕ → ℕ)
    (nX nY : Nat) (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ)
    (C : BaseCom (fullDimM S wEmax wMmax cm rest)) (x : Fin (2 ^ (S.ℓ + S.m))) : ℝ :=
  if hx : (x : ℕ) ∈ goodOutcomes S.ℓ S.m S.d then
    partialMeasDensity (2 ^ (prefixW wX nX + prefixW wY nY))
      (pairIdx S wX wY nX nY hA hB (x : ℕ) hx).val
      (BaseCom.c_eval C (pureDensity (basis0 (fullDimM S wEmax wMmax cm rest))))
  else 0

/-- ⚠ **THE ANCHOR (V5).**  `physMarginalOf` at the shipped measured pipeline IS the Audit column's
`P_meas`, by `rfl` — not a paraphrase.  If either definition drifted this would stop elaborating. -/
theorem physMarginalOf_measuredPipeline_is_P_meas (S : EHWeldSetting)
    (wEmax wMmax cm rest ginv y_inv_inv : Nat) (wY wX : ℕ → ℕ) (nX nY : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ) :
    physMarginalOf S wEmax wMmax cm rest wY wX nX nY hA hB
        (measuredUnaryPipeline S wEmax wMmax cm rest ginv y_inv_inv params)
      = P_meas S wEmax wMmax cm rest ginv y_inv_inv params wY wX nX nY hA hB := rfl

/-- **THE CORRECTLY-AIMED SEAM PREDICATE.**  "`C`'s channel, from `|0…0⟩`, realises `P_phys`."
Note what is ABSENT: no `Gate`, no `measFree`, no syntactic condition of any kind. -/
def RealisesPhys (S : EHWeldSetting) (wEmax wMmax cm rest restDim : Nat) (wY wX : ℕ → ℕ)
    (nX nY ginv y_inv_inv : Nat) (hb1 : 1 ≤ cm + rest)
    (hbudget2 : 2 ^ cm * S.N ≤ 2 ^ (cm + rest))
    (hstc : totalTC (cm + rest) restDim
      = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ)
    (C : BaseCom (fullDimM S wEmax wMmax cm rest)) : Prop :=
  physMarginalOf S wEmax wMmax cm rest wY wX nX nY hA hB C
    = P_phys S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv hb1
        (lt_trans Nat.one_pos S.h_N) S.h_N hbudget2 hstc hA hB

/-- ★★★★★★ **DELIVERABLE 1 — A FEED-FORWARD MEASURED `BaseCom` REALISES `P_phys`.**

This is `EHMeasuredUnaryMultiRun.P_meas_eq_P_phys`, restated at the seam predicate.  Together with
§2's `measuredUnaryPipeline_not_measFree` it says: the realiser MEASURES, and still realises. -/
theorem measured_channel_realises_phys (S : EHWeldSetting)
    (wEmax wMmax cm rest restDim : Nat) (wY wX : ℕ → ℕ) (nX nY ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hwX : wX = widthsOf (S.ℓ + S.m) wEmax) (hwY : wY = widthsOf S.ℓ wEmax)
    (hnXeq : nX = numWindows (S.ℓ + S.m) wEmax) (hnYeq : nY = numWindows S.ℓ wEmax)
    (hb1 : 1 ≤ cm + rest) (hbudget2 : 2 ^ cm * S.N ≤ 2 ^ (cm + rest))
    (hstc : totalTC (cm + rest) restDim
      = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ) :
    RealisesPhys S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv hb1 hbudget2 hstc hA hB
      (measuredUnaryPipeline S wEmax wMmax cm rest ginv y_inv_inv params) :=
  P_meas_eq_P_phys S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv params
    hwX hwY hnXeq hnYeq hb1 hbudget2 hstc hA hB

/-- ★★★★★★ **DELIVERABLE 2 — THE CEILING'S INFERENCE IS FALSE, ON THE MEASUREMENT AXIS.**

"Realising `P_phys` forces the realiser to be measurement-free" is FALSE.  The witness is the
shipped measured pipeline: it realises (`measured_channel_realises_phys`) and it measures
(`measuredUnaryPipeline_not_measFree`).  ⇒ the claim *"a whole-program `realizes` against `P_phys`
is FALSE because the modexp stage is a feed-forward CHANNEL"* has no valid inference behind it. -/
theorem realising_phys_does_not_force_measurement_freedom (S : EHWeldSetting)
    (wEmax wMmax cm rest restDim : Nat) (wY wX : ℕ → ℕ) (nX nY ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hwX : wX = widthsOf (S.ℓ + S.m) wEmax) (hwY : wY = widthsOf S.ℓ wEmax)
    (hnXeq : nX = numWindows (S.ℓ + S.m) wEmax) (hnYeq : nY = numWindows S.ℓ wEmax)
    (hb1 : 1 ≤ cm + rest) (hbudget2 : 2 ^ cm * S.N ≤ 2 ^ (cm + rest))
    (hstc : totalTC (cm + rest) restDim
      = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ)
    (hnw0 : 0 < mulNumWin (cm + rest) wMmax) (hnX : 0 < numWindows (S.ℓ + S.m) wEmax) :
    ¬ (∀ C : BaseCom (fullDimM S wEmax wMmax cm rest),
        RealisesPhys S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv hb1 hbudget2 hstc
          hA hB C → measFreeB C = true) := by
  intro h
  have hy := h (measuredUnaryPipeline S wEmax wMmax cm rest ginv y_inv_inv params)
    (measured_channel_realises_phys S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv
      params hwX hwY hnXeq hnYeq hb1 hbudget2 hstc hA hB)
  rw [measuredUnaryPipeline_not_measFree S wEmax wMmax cm rest ginv y_inv_inv params
    (by omega) hnw0 hnX] at hy
  exact Bool.noConfusion hy

/-- ★★★★★★ **DELIVERABLE 3 — `Gate`-EXPRESSIBILITY IS NOT NECESSARY FOR THE SEAM.**

The exact reconciliation with `PhysFactorScope`: that module refutes
`WholeProgramLoweringIsAGateChannel` (a SYNTACTIC predicate), and this theorem shows the seam does
not entail that predicate, so the refutation transfers nothing to the seam.  Both statements are
true; neither contradicts the other. -/
theorem realising_phys_does_not_force_gate_expressibility (S : EHWeldSetting)
    (wEmax wMmax cm rest restDim : Nat) (wY wX : ℕ → ℕ) (nX nY ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hwX : wX = widthsOf (S.ℓ + S.m) wEmax) (hwY : wY = widthsOf S.ℓ wEmax)
    (hnXeq : nX = numWindows (S.ℓ + S.m) wEmax) (hnYeq : nY = numWindows S.ℓ wEmax)
    (hb1 : 1 ≤ cm + rest) (hbudget2 : 2 ^ cm * S.N ≤ 2 ^ (cm + rest))
    (hstc : totalTC (cm + rest) restDim
      = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ)
    (hnw0 : 0 < mulNumWin (cm + rest) wMmax) (hnX : 0 < numWindows (S.ℓ + S.m) wEmax) :
    ¬ (∀ C : BaseCom (fullDimM S wEmax wMmax cm rest),
        RealisesPhys S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv hb1 hbudget2 hstc
          hA hB C → ∃ g : Gate, C = gateCom (fullDimM S wEmax wMmax cm rest) g) := by
  intro h
  obtain ⟨g, hg⟩ := h (measuredUnaryPipeline S wEmax wMmax cm rest ginv y_inv_inv params)
    (measured_channel_realises_phys S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv
      params hwX hwY hnXeq hnYeq hb1 hbudget2 hstc hA hB)
  exact measuredUnaryPipeline_is_not_a_gate_com S wEmax wMmax cm rest ginv y_inv_inv params
    (by omega) hnw0 hnX g hg

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MeasuredOracleTarget.physMarginalOf_measuredPipeline_is_P_meas
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MeasuredOracleTarget.measured_channel_realises_phys
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MeasuredOracleTarget.realising_phys_does_not_force_measurement_freedom
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MeasuredOracleTarget.realising_phys_does_not_force_gate_expressibility

/-! ## §4. ★★★★★★ THE CORRECTLY-AIMED WHOLE-PROGRAM SEAM, AND ITS CHANNEL-ONLY SUFFICIENT
CONDITION.

⚠ NOTHING BELOW ASSERTS THE SEAM.  §4 supplies the STATEMENT and the REDUCTION; the residual
`ProgramChannelMatchesMeasuredOracle` is left open and named. -/

/-- **THE SEAM, AIMED AT THE RIGHT OBJECT.**  The shipped ideal-QFT program's lowering, at the
common width `fullDimM`, realises `P_phys`. -/
def ProgramLoweringRealisesPhys (S : EHWeldSetting) (wEmax wMmax cm rest restDim : Nat)
    (wY wX : ℕ → ℕ) (nX nY ginv y_inv_inv : Nat) (hb1 : 1 ≤ cm + rest)
    (hbudget2 : 2 ^ cm * S.N ≤ 2 ^ (cm + rest))
    (hstc : totalTC (cm + rest) restDim
      = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ) (off : Nat) : Prop :=
  ∃ c : BaseCom (fullDimM S wEmax wMmax cm rest),
      ge2021IdealQFTFullShorInst.toBaseCom arrs (fullDimM S wEmax wMmax cm rest) idealEnvG off
        = some c
    ∧ RealisesPhys S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv hb1 hbudget2 hstc
        hA hB c

/-- **THE RESIDUAL, NAMED — and it is a CIRCUIT equation, not analysis.**  The program's lowered
channel and the shipped measured pipeline's channel agree on `|0…0⟩`.  No `Gate`, no `measFree`, no
probability appears here.

⚠ **NOT CLAIMED TO BE SATISFIABLE.**  See the module header: the shipped read stage relates to
`P_phys`'s QFT factor two-sidedly, and `ReadIndexMap.readIndexMap` is the residual index
permutation, so the true seam may be the `readIndexMap`-composed variant.  This `Prop` is stated in
the un-permuted form on purpose, so that the index convention is a VISIBLE decision. -/
def ProgramChannelMatchesMeasuredOracle (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv) (off : Nat) : Prop :=
  ∃ c : BaseCom (fullDimM S wEmax wMmax cm rest),
      ge2021IdealQFTFullShorInst.toBaseCom arrs (fullDimM S wEmax wMmax cm rest) idealEnvG off
        = some c
    ∧ BaseCom.c_eval c (pureDensity (basis0 (fullDimM S wEmax wMmax cm rest)))
      = BaseCom.c_eval (measuredUnaryPipeline S wEmax wMmax cm rest ginv y_inv_inv params)
          (pureDensity (basis0 (fullDimM S wEmax wMmax cm rest)))

/-- ★★★★★ **THE SEAM IS CHANNEL-EXTENSIONAL.**  It constrains exactly ONE matrix,
`c_eval C (pureDensity (basis0 fullDimM))`.  ⇒ no syntactic fact about `C` — `Gate`-expressibility,
`measFree`, gate-primitive census — can refute it; only a channel disagreement can. -/
theorem realisesPhys_congr_channel (S : EHWeldSetting) (wEmax wMmax cm rest restDim : Nat)
    (wY wX : ℕ → ℕ) (nX nY ginv y_inv_inv : Nat) (hb1 : 1 ≤ cm + rest)
    (hbudget2 : 2 ^ cm * S.N ≤ 2 ^ (cm + rest))
    (hstc : totalTC (cm + rest) restDim
      = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ)
    (C C' : BaseCom (fullDimM S wEmax wMmax cm rest))
    (hch : BaseCom.c_eval C' (pureDensity (basis0 (fullDimM S wEmax wMmax cm rest)))
      = BaseCom.c_eval C (pureDensity (basis0 (fullDimM S wEmax wMmax cm rest))))
    (hC : RealisesPhys S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv hb1 hbudget2 hstc
        hA hB C) :
    RealisesPhys S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv hb1 hbudget2 hstc
      hA hB C' := by
  have hfun : physMarginalOf S wEmax wMmax cm rest wY wX nX nY hA hB C'
      = physMarginalOf S wEmax wMmax cm rest wY wX nX nY hA hB C := by
    funext x
    unfold physMarginalOf
    rw [hch]
  unfold RealisesPhys at hC ⊢
  rw [hfun]
  exact hC

/-- ★★★★★★ **DELIVERABLE 4 — THE TRANSPORT.  THE WHOLE-PROGRAM ROUTE IS OPEN.**

If the ideal-QFT program's lowering has the same channel at `|0…0⟩` as the shipped MEASURED
pipeline, then the whole-program seam against `P_phys` HOLDS.  That hypothesis is a circuit
identification; every analytic ingredient downstream of it is already closed
(`ehMul_measuredUnary_from_zero_factors_end_to_end_FULL`).  ⚠ This theorem does NOT claim the
hypothesis; it isolates it. -/
theorem programLowering_realises_phys_of_channel_matches (S : EHWeldSetting)
    (wEmax wMmax cm rest restDim : Nat) (wY wX : ℕ → ℕ) (nX nY ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hwX : wX = widthsOf (S.ℓ + S.m) wEmax) (hwY : wY = widthsOf S.ℓ wEmax)
    (hnXeq : nX = numWindows (S.ℓ + S.m) wEmax) (hnYeq : nY = numWindows S.ℓ wEmax)
    (hb1 : 1 ≤ cm + rest) (hbudget2 : 2 ^ cm * S.N ≤ 2 ^ (cm + rest))
    (hstc : totalTC (cm + rest) restDim
      = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ) (off : Nat)
    (hmatch : ProgramChannelMatchesMeasuredOracle S wEmax wMmax cm rest ginv y_inv_inv params off) :
    ProgramLoweringRealisesPhys S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv hb1
      hbudget2 hstc hA hB off := by
  obtain ⟨c, hc, hch⟩ := hmatch
  refine ⟨c, hc, ?_⟩
  exact realisesPhys_congr_channel S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv hb1
    hbudget2 hstc hA hB _ c hch
    (measured_channel_realises_phys S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv
      params hwX hwY hnXeq hnYeq hb1 hbudget2 hstc hA hB)

/-- ⚠ **THE `∃ c` HALF OF THE SEAM IS FREE (V1 control).**  The shipped program really does lower at
`fullDimM`, so `ProgramLoweringRealisesPhys`'s existential is never satisfied vacuously and never by
a `.getD Com.cskip` fallback — the whole content is the marginal equation.  (Uses
`Semantics.idealQFT_program_lowers`, which is `lowerReady`-based and holds at every width.) -/
theorem program_lowers_at_fullDimM (S : EHWeldSetting) (wEmax wMmax cm rest off : Nat) :
    ∃ c : BaseCom (fullDimM S wEmax wMmax cm rest),
      ge2021IdealQFTFullShorInst.toBaseCom arrs (fullDimM S wEmax wMmax cm rest) idealEnvG off
        = some c :=
  Option.isSome_iff_exists.mp
    (idealQFT_program_lowers (fullDimM S wEmax wMmax cm rest) arrs idealEnvG off)

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MeasuredOracleTarget.realisesPhys_congr_channel
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MeasuredOracleTarget.programLowering_realises_phys_of_channel_matches
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MeasuredOracleTarget.program_lowers_at_fullDimM

/-! ## §5. WHAT THE SEAM BUYS, AND WHY IT IS NOT VACUOUS. -/

/-- ★★★★★ **WHAT THE SEAM BUYS.**  Any realiser inherits Track A's `s`-run separating quantum mass
floor VERBATIM — this is why the seam is worth stating: it is the single hinge between a program and
the finished analysis.  The floor hypothesis is conjunct (i) of
`ge2021_realCircuit_multiRun_separating_end_to_end_phys`, carried abstractly so no analytic content
is restated here. -/
theorem realiser_inherits_the_separating_mass_floor (S : EHWeldSetting)
    (wEmax wMmax cm rest restDim : Nat) (wY wX : ℕ → ℕ) (nX nY ginv y_inv_inv : Nat)
    (hb1 : 1 ≤ cm + rest) (hbudget2 : 2 ^ cm * S.N ≤ 2 ^ (cm + rest))
    (hstc : totalTC (cm + rest) restDim
      = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ)
    (s : ℕ) (dev : ℝ)
    (hfloor : (1 / 2 : ℝ) * (1 / 8) ^ s - (s : ℝ) * dev
      ≤ ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i,
          P_phys S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv hb1
            (lt_trans Nat.one_pos S.h_N) S.h_N hbudget2 hstc hA hB (J i))
    (C : BaseCom (fullDimM S wEmax wMmax cm rest))
    (hC : RealisesPhys S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv hb1 hbudget2 hstc
        hA hB C) :
    (1 / 2 : ℝ) * (1 / 8) ^ s - (s : ℝ) * dev
      ≤ ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i,
          physMarginalOf S wEmax wMmax cm rest wY wX nX nY hA hB C (J i) := by
  rw [show physMarginalOf S wEmax wMmax cm rest wY wX nX nY hA hB C = _ from hC]
  exact hfloor

/-- ⚠★★★★★ **ANTI-VACUITY (V4) — `RealisesPhys` is a REAL constraint, not a free lunch.**  Under
Track A's own conjunct (ii) (`0 < ∑_{sepGoodTuples} ∏ P_phys`, proved by
`ge2021_realCircuit_multiRun_separating_end_to_end_phys`), every realiser's marginal is NONZERO
somewhere.  So a channel that put no mass on the good controls would refute the seam — the predicate
is falsifiable, and is not satisfied by an arbitrary `BaseCom`. -/
theorem realisesPhys_is_a_real_constraint (S : EHWeldSetting)
    (wEmax wMmax cm rest restDim : Nat) (wY wX : ℕ → ℕ) (nX nY ginv y_inv_inv : Nat)
    (hb1 : 1 ≤ cm + rest) (hbudget2 : 2 ^ cm * S.N ≤ 2 ^ (cm + rest))
    (hstc : totalTC (cm + rest) restDim
      = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ)
    (s : ℕ) (hs : 1 ≤ s)
    (hpos : 0 < ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i,
        P_phys S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv hb1
          (lt_trans Nat.one_pos S.h_N) S.h_N hbudget2 hstc hA hB (J i))
    (C : BaseCom (fullDimM S wEmax wMmax cm rest))
    (hC : RealisesPhys S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv hb1 hbudget2 hstc
        hA hB C) :
    ∃ x : Fin (2 ^ (S.ℓ + S.m)),
      physMarginalOf S wEmax wMmax cm rest wY wX nX nY hA hB C x ≠ 0 := by
  classical
  set P := P_phys S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv hb1
    (lt_trans Nat.one_pos S.h_N) S.h_N hbudget2 hstc hA hB with hPdef
  obtain ⟨J, _, hJ⟩ : ∃ J ∈ sepGoodTuples S.m S.ℓ s S.d, (∏ i, P (J i)) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hpos)
  have hi : P (J ⟨0, by omega⟩) ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hJ) ⟨0, by omega⟩ (Finset.mem_univ _)
  refine ⟨J ⟨0, by omega⟩, ?_⟩
  rw [show physMarginalOf S wEmax wMmax cm rest wY wX nX nY hA hB C = P from hC]
  exact hi

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MeasuredOracleTarget.realiser_inherits_the_separating_mass_floor
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MeasuredOracleTarget.realisesPhys_is_a_real_constraint

/-! ## §6. ⚠★★★★★★ V4 — THE REFUTATIONS' HYPOTHESIS BUNDLE IS **INHABITED**, AT A CONCRETE
NON-DEGENERATE RSA CONFIGURATION.

A refutation whose hypotheses are jointly unsatisfiable refutes nothing.  This repo has shipped that
failure before, so §6 discharges it in two steps:

* `sideConditions_of_params` — EVERY side condition §3's refutations carry BEYOND
  `EHMulConcreteSideConditions` is DERIVED from that bundle plus `S`'s own fields.  So §3 assumes
  strictly nothing new;
* `the_refutation_fires_at_the_repo_witness` — and that bundle is inhabited by the repo's existing
  `GE2021MeasuredWitness.measured_sideConditions_witness` at `witnessS` (`N = 3599 = 59·61`,
  `wEmax = 5`, `wMmax = 81`, `cm = 67`, `rest = 13`, certified non-degenerate there), so the
  refutation FIRES at concrete numbers, not only schematically. -/

/-- `numWindows` is positive whenever the register and the window are both nonempty. -/
theorem numWindows_pos (L w : Nat) (hL : 0 < L) (hw : 0 < w) : 0 < numWindows L w := by
  unfold numWindows
  by_cases h : L % w = 0
  · rw [if_pos h, Nat.add_zero]
    exact Nat.div_pos (Nat.le_of_dvd hL (Nat.dvd_of_mod_eq_zero h)) hw
  · rw [if_neg h]
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_left 1 (L / w))

/-- `2 ^ cm * N ≤ 2 ^ (cm + rest)` is already inside `EHMulConcreteSideConditions.hbudget` — the same
derivation `EHMeasuredUnaryMultiRun.phiTwin_eq_pphys_inner` performs inline. -/
theorem hbudget2_of_params (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv) :
    2 ^ cm * S.N ≤ 2 ^ (cm + rest) := by
  have h1 : 1 ≤ 2 ^ cm := Nat.one_le_two_pow
  have hmul : S.N ≤ 2 ^ cm * S.N := Nat.le_mul_of_pos_left S.N (by omega)
  have hb := params.hbudget
  have hkey : 2 ^ cm * S.N = S.N + (2 ^ cm - 1) * S.N := by rw [Nat.sub_one_mul]; omega
  omega

/-- ★★★★★ **§3 ASSUMES NOTHING BEYOND `EHMulConcreteSideConditions`.**  Every extra side condition
the refutations carry — `hb1`, `hbudget2`, `hstc` (at the canonical `restDim`), `hA`, `hB`, `hnw0`,
`hnX` — is DERIVED here from `params` and `S`'s own fields. -/
theorem sideConditions_of_params (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv) :
    1 ≤ cm + rest
    ∧ 2 ^ cm * S.N ≤ 2 ^ (cm + rest)
    ∧ totalTC (cm + rest) (1 + 2 * (wEmax + wMmax) + (cm + rest))
        = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest)
    ∧ prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax) = S.ℓ + S.m
    ∧ prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax) = S.ℓ
    ∧ 0 < mulNumWin (cm + rest) wMmax
    ∧ 0 < numWindows (S.ℓ + S.m) wEmax := by
  have hcm := params.hcm
  have hwEmax := params.hwEmax
  have hwMmax := params.hwMmax
  refine ⟨by omega, hbudget2_of_params S wEmax wMmax cm rest ginv y_inv_inv params,
    by unfold totalTC eBaseDefaultVMul; omega,
    prefixW_widthsOf (S.ℓ + S.m) wEmax hwEmax, prefixW_widthsOf S.ℓ wEmax hwEmax, ?_, ?_⟩
  · unfold mulNumWin; exact numWindows_pos (cm + rest) wMmax (by omega) hwMmax
  · exact numWindows_pos (S.ℓ + S.m) wEmax (by have := S.h_ℓ; omega) hwEmax

/-- ⚠★★★★★★ **THE REFUTATION FIRES AT CONCRETE NUMBERS.**  At the repo's own
`EHResourcePhysNonvacuous.witnessS` (`N = 3599 = 59·61`, `ℓ = 3`, `m = 6`) and the configuration
`GE2021MeasuredWitness` already certifies (`wEmax = 5`, `wMmax = 81`, `cm = 67`, `rest = 13`,
`ginv = 1800`, `y_inv_inv = 946`), there is a genuine parameter setting at which

    "every realiser of `P_phys` is measurement-free"

is FALSE.  ⇒ the ceiling's inference is not merely unproved, it is refuted at a live instance. -/
theorem the_refutation_fires_at_the_repo_witness :
    ∃ (hb1 : 1 ≤ 67 + 13) (hbudget2 : 2 ^ 67 * witnessS.N ≤ 2 ^ (67 + 13))
      (hstc : totalTC (67 + 13) (1 + 2 * (5 + 81) + (67 + 13))
        = eBaseDefaultVMul 5 81 (67 + 13) + 2 * (67 + 13))
      (hA : prefixW (widthsOf (witnessS.ℓ + witnessS.m) 5) (numWindows (witnessS.ℓ + witnessS.m) 5)
        = witnessS.ℓ + witnessS.m)
      (hB : prefixW (widthsOf witnessS.ℓ 5) (numWindows witnessS.ℓ 5) = witnessS.ℓ),
      ¬ (∀ C : BaseCom (fullDimM witnessS 5 81 67 13),
          RealisesPhys witnessS 5 81 67 13 (1 + 2 * (5 + 81) + (67 + 13))
              (widthsOf witnessS.ℓ 5) (widthsOf (witnessS.ℓ + witnessS.m) 5)
              (numWindows (witnessS.ℓ + witnessS.m) 5) (numWindows witnessS.ℓ 5) 1800 946
              hb1 hbudget2 hstc hA hB C →
            measFreeB C = true) := by
  obtain ⟨hb1, hbudget2, hstc, hA, hB, hnw0, hnX⟩ :=
    sideConditions_of_params witnessS 5 81 67 13 1800 946 measured_sideConditions_witness
  exact ⟨hb1, hbudget2, hstc, hA, hB,
    realising_phys_does_not_force_measurement_freedom witnessS 5 81 67 13
      (1 + 2 * (5 + 81) + (67 + 13)) (widthsOf witnessS.ℓ 5)
      (widthsOf (witnessS.ℓ + witnessS.m) 5) (numWindows (witnessS.ℓ + witnessS.m) 5)
      (numWindows witnessS.ℓ 5) 1800 946 measured_sideConditions_witness rfl rfl rfl rfl
      hb1 hbudget2 hstc hA hB hnw0 hnX⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MeasuredOracleTarget.numWindows_pos
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MeasuredOracleTarget.hbudget2_of_params
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MeasuredOracleTarget.sideConditions_of_params
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MeasuredOracleTarget.the_refutation_fires_at_the_repo_witness

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MeasuredOracleTarget
