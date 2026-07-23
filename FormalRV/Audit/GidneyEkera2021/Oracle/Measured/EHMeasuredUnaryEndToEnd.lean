/-
  FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryEndToEnd
  ════════════════════════════════════════════════════════════════════════════
  TRANSPORTING THE FULL GIDNEY–EKERÅ FACTORING CHAIN ONTO THE COUNT-OPTIMAL MEASURED-UNARY OBJECT.

  The measured-unary EH pipeline already has its from-|0…0⟩ single-run QUANTUM SUCCESS MASS proven:
      `EHMeasuredUnarySuccess.ehMul_from_zero_measured_density_success_MeasuredUnary`
        `(1/8) − 2·(nY+nX)·√(…) ≤ ∑_{x ∈ goodPairControls S …} partialMeasDensity … x
                                     (c_eval (measuredUnaryPipeline S …) (pureDensity (basis0 …)))`
  resting on `EHNoWrap`.  This file conjoins that QUANTUM half with the CIRCUIT-AGNOSTIC classical
  post-processing — the multi-run EH lattice recovery and the deterministic RSA factor extraction —
  and the parametric expected-shots law, ALL on the ONE measured-unary object.

  ──────────────────────────────────────────────────────────────────────────────
  ★ WHAT IS ON THE MEASURED OBJECT'S OWN BORN PROB (conjunct (i')).  `P_meas x` is the LITERAL measured
  object's control-marginal Born mass at a good joint control `x`:
      `partialMeasDensity (2^(prefixW wX nX + prefixW wY nY)) x.val
         (c_eval (measuredUnaryPipeline S wEmax wMmax cm rest ginv y_inv_inv params)
                 (pureDensity (basis0 …)))`.
  Conjunct (i') is the measured object's OWN single-run good-set mass, quoted VERBATIM from
  `ehMul_from_zero_measured_density_success_MeasuredUnary` — NO re-derivation, NO new "success"/"probability"
  object, NO weld to `P_phys`.

  ★ WHAT IS REUSED VERBATIM / GENERICALLY (conjuncts (iii), (iv)).
    • (iii) the EXPECTED-SHOTS LAW `EHExpectedShots.expectedShots_law` — CIRCUIT-AGNOSTIC, parametric in
      `P_deviant : ℝ`; reused byte-for-byte (same statement Track A / the Gidney2025 headline append).
    • (iv) the REAL multi-run EH recovery `EHMultiRunSeparating.ehMultiRecover_eq_d` — CIRCUIT-AGNOSTIC:
      on any s-separating good tuple `J` with good partners `K`, `ehMultiRecover … J K = S.d`.  The
      s-separating hypothesis is EXTRACTED from `J ∈ sepGoodTuples S.m S.ℓ s S.d` (`Finset.mem_filter`);
      the `1 ≤ ℓ`, `2 ≤ m`, `d < 2^m` side-conditions are `S.h_ℓ`, `S.h_m`, `S.h_dlt` (fields of `S`).
      The deterministic RSA factor extraction is `EkeraHastad.ekera_recover_actual` (from `d = a+b'`,
      `N = (2a+1)(2b'+1)`).  Both are transported DIRECTLY, not rebuilt.

  ──────────────────────────────────────────────────────────────────────────────
  ★★ HONEST SCOPE — the MULTI-RUN separating-mass PRODUCT (i)+(ii) is NOT delivered on the measured
  object; this is an HONEST RESIDUAL, not a fake.  Track A's `s`-run separating quantum mass floor
  `(1/2)(1/8)^s − s·dev ≤ ∑_{J ∈ sepGoodTuples} ∏_i P(J i)` is NOT assembled from a per-run good-set
  mass `≥ 1/8`.  It is assembled (in `EHResourceSeparatingMass.resource_multiSeparating_success_ge`,
  fed by `EHResourceRealCircuitUncond`) from
      (a) the ideal flat-ladder separating bound `eh_multiSeparating_success_ge` on
          `Q := composedGoodMeasProb`, AND
      (b) the per-run L1 CLOSENESS `hdevL1 : ∑_x |P x − composedGoodMeasProb S … x| ≤ dev`
          of the run's first-register Born prob `P` to that same ideal `Q`.
  For Track A, `P := Preg` and `hdevL1` is discharged INTERNALLY via a `pmDist` STATE bound between the
  reduced-fold core state `phiCoreReal` and the ideal core `psiCoreIdeal` (both living in the reversible
  fold's Hilbert space).  The measured-unary object's single-run theorem delivers a DIFFERENT quantity:
  a JOINT-control good-SET mass `∑_{x ∈ goodPairControls S (prefixW wX nX) (prefixW wY nY)}
  partialMeasDensity …` (mass `≥ 1/8 − ε`), NOT a first-register function `P_meas : Fin(2^(ℓ+m)) → ℝ`
  with a proven L1 distance to `composedGoodMeasProb`.  To feed the generic multi-run assembly one would
  need `hdevL1` FOR THE MEASURED OBJECT — an L1 bound between the measured-density circuit's control
  marginal and the ideal `psiCoreIdeal`-marginal.  That bridge does NOT exist: it would require a NEW
  `pmDist`-style STATE bound tying the measured-UNARY density development (`measuredUnaryPipeline`,
  `phiTwin`, a DISTINCT Hilbert-space development with its own scratch/dimension) to `psiCoreIdeal` — a
  genuine new state-identification, not an instantiation of an existing lemma.  Fabricating it, or
  welding `P_meas = P_phys` across the two distinct developments (ILL-POSED — different Hilbert dims),
  is exactly what the task forbids.  So we DELIVER what cleanly composes: the single-run mass (i') plus
  the fully generic recovery/factoring (iv) and expected-shots law (iii).

  ★ EXACT MISSING LEMMA for the multi-run product (i).  A measured-object analog of
  `EHResourceRealCircuitUncond.ge2021_realCircuit_multiRun_separating_end_to_end_uncond`'s carried
  `hdevL1`, i.e.
      `∑_x |P_meas x − composedGoodMeasProb S w numWin ginv y_inv_inv (x:ℕ)| ≤ dev`
  with `P_meas` the measured-density control marginal.  It did NOT instantiate because the measured
  object is only related to the ideal via `phiTwin` (a reversible-twin STATE, in the count-optimal
  measured-unary development), NOT via `psiCoreIdeal`; identifying the measured control marginal with
  the ideal `composedGoodMeasProb` requires a fresh `pmDist(measured-density-state, psiCoreIdeal)` bound
  (the count-optimal-development analog of `ehTwoBaseWindowedInPlaceReducedFoldAtMul_pmDist_le`).  Once
  that single per-run L1 bound exists, `resource_multiSeparating_success_ge` closes (i)+(ii) verbatim.

  RESTS ON: `EHNoWrap` (the sole analytic assumption, via (i')) + the `params` mechanical
  side-conditions (via (i')) + the RSA factor structure `hab, hd, hNfac` (via (iv)).  NO A2, NO new
  axiom.  Conjuncts (iii), (iv) do not reference `EHNoWrap`; (i') carries it.

  Kernel-clean: no `sorry`, no `admit`, no `native_decide`, no new axiom.
-/
import FormalRV.Audit.GidneyEkera2021.Oracle.Measured.EHMeasuredUnarySuccess
import FormalRV.Shor.EkeraHastad.EHMultiRunSeparating
import FormalRV.Shor.EkeraHastad.EHExpectedShots
import FormalRV.Shor.EkeraHastad.EkeraHastad
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryEndToEnd

open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (expTopIdxVMul)
open FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore (basis0)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess (goodPairControls)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting EHNoWrap)
open FormalRV.Audit.GidneyEkera2021.EHMulConcreteCapstone (EHMulConcreteSideConditions)
open FormalRV.Shor.MeasuredQPE (pureDensity partialMeasDensity)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW widthsOf numWindows)
open FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPipeline (measuredUnaryPipeline)
open FormalRV.Audit.GidneyEkera2021.EHMeasuredUnarySuccess
  (ehMul_from_zero_measured_density_success_MeasuredUnary)
open FormalRV.Shor.EkeraHastad.EkeraHastad (EHGoodPair ekera_recover_actual)
open FormalRV.Shor.EkeraHastad.EHMultiRunSeparating
  (sepGoodTuples ehMultiRecover ehMultiRecover_eq_d EHMultiSeparating goodTuples)
open FormalRV.Shor.EkeraHastad.EHExpectedShots (expectedShotsFull expectedShots_law)

noncomputable section

/-! ### §1. The measured object's OWN per-run good-outcome Born prob `P_meas`. -/

/-- The LITERAL measured-unary object's control-marginal Born mass at a good joint control `x`.  Exactly
    the summand of `ehMul_from_zero_measured_density_success_MeasuredUnary`: the measured density
    `partialMeasDensity` of `c_eval (measuredUnaryPipeline S …) (pureDensity (basis0 …))` at `x.val`.
    NO new "probability" object — this is a NAME for the existing summand. -/
def P_meas (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (x : Fin (2 ^ (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
                 + prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)))) : ℝ :=
  partialMeasDensity
    (2 ^ (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
       + prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))) x.val
    (FormalRV.Framework.BaseCom.c_eval
      (measuredUnaryPipeline S wEmax wMmax cm rest ginv y_inv_inv params)
      (pureDensity
        (basis0 (expTopIdxVMul wEmax wMmax (cm + rest)
          (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
            + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
          + 2 * (cm + rest)))))

/-! ### §2. The recovery / factoring facts are CIRCUIT-AGNOSTIC — transport directly. -/

/-- **★ REAL multi-run EH recovery — transported GENERICALLY.**  On every `s`-separating good tuple `J`
    (membership in `sepGoodTuples` provides `EHMultiSeparating`), with good partners `K`, the REAL
    lattice recovery returns the true short DL `S.d`.  Pure reuse of `ehMultiRecover_eq_d`; the
    `1 ≤ ℓ`, `2 ≤ m`, `d < 2^m` inputs are the fields `S.h_ℓ`, `S.h_m`, `S.h_dlt`. -/
theorem measured_multiRun_recovery (S : EHWeldSetting) (s : ℕ) :
    ∀ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∀ K : Fin s → ℕ,
      (∀ i, EHGoodPair S.m S.ℓ S.d (J i : ℕ) (K i)) →
        ehMultiRecover S.m S.ℓ s (fun i => (J i : ℕ)) K = S.d := by
  classical
  intro J hJ K hK
  have hsep : EHMultiSeparating S.m S.ℓ s (fun i => (J i : ℕ)) := by
    unfold sepGoodTuples at hJ
    exact (Finset.mem_filter.mp hJ).2
  exact ehMultiRecover_eq_d S.m S.ℓ s S.d (fun i => (J i : ℕ)) K S.h_ℓ S.h_m S.h_dlt hsep hK

/-! ### §3. THE MEASURED-UNARY FROM-|0…0⟩ FACTORING END-TO-END. -/

/-- **★★★ THE MEASURED-UNARY FROM-|0…0⟩ FACTORING END-TO-END (honest — quantum half + generic classical).**

    On the ONE count-optimal measured-unary object `measuredUnaryPipeline S …` (run from `|0…0⟩` via
    `pureDensity (basis0 …)`), the following hold jointly:

      (i')  [QUANTUM single-run success — the measured object's OWN Born prob] the from-|0…0⟩ good-set
            mass over the EH `goodPairControls` is `≥ 1/8 − 2·(nY+nX)·√(…)`, where each summand is
            `P_meas … x` (the measured density `partialMeasDensity` of
            `c_eval (measuredUnaryPipeline S …) (pureDensity (basis0 …))`) — quoted VERBATIM from
            `ehMul_from_zero_measured_density_success_MeasuredUnary`, resting on `EHNoWrap`;
      (iii) [EXPECTED-SHOTS LAW] `E(shots) = (s+1)/((1 − P_deviant)·0.99)` (parametric, verbatim);
      (iv)  [REAL classical EH recovery] on EVERY separating good tuple, `ehMultiRecover … = S.d`
            (generic, verbatim `ehMultiRecover_eq_d`), and the DETERMINISTIC RSA factor extraction
            `d = a+b' ⟹ N = (2a+1)(2b'+1)` (verbatim `ekera_recover_actual`).

    ★ The `s`-run separating quantum PRODUCT mass `(1/2)(1/8)^s − s·dev ≤ ∑_{sepGoodTuples} ∏ P_meas`
    is an HONEST RESIDUAL, NOT delivered (see the module header): it requires a per-run L1 bound
    `∑_x |P_meas x − composedGoodMeasProb …| ≤ dev` tying the measured-UNARY density development to the
    ideal `psiCoreIdeal`, which does not yet exist; welding `P_meas = P_phys` is ill-posed and forbidden.

    Rests on `EHNoWrap` (via (i')) + the `params` mechanical side-conditions (via (i')) + the RSA factor
    structure (via (iv)) ONLY.  No A2, no new axiom, no `sorry`. -/
theorem ehMul_measuredUnary_from_zero_factors_end_to_end
    (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv s : Nat) (P_deviant : ℝ)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hnw : EHNoWrap S)
    (a b' : ℕ) (hab : b' ≤ a) (hd : S.d = a + b') (hNfac : S.N = (2 * a + 1) * (2 * b' + 1)) :
    -- (i') the measured object's OWN single-run good-set quantum success mass (verbatim):
    ((1 / 8 : ℝ) - 2 * (↑(numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax))
        * Real.sqrt (4 * (1 * (2 * (mulNumWin (cm + rest) wMmax : ℝ) / 2 ^ cm)))
      ≤ ∑ x ∈ goodPairControls S
            (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
            (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)),
          P_meas S wEmax wMmax cm rest ginv y_inv_inv params x)
    -- (iii) the expected-shots law (parametric in P_deviant, verbatim):
      ∧ (expectedShotsFull s (1 - P_deviant) (99 / 100)
          = ((s : ℝ) + 1) / ((1 - P_deviant) * (99 / 100)))
    -- (iv) real classical EH recovery of the short DL on every separating good tuple (verbatim):
      ∧ (∀ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∀ K : Fin s → ℕ,
          (∀ i, EHGoodPair S.m S.ℓ S.d (J i : ℕ) (K i)) →
            ehMultiRecover S.m S.ℓ s (fun i => (J i : ℕ)) K = S.d)
    -- (iv, cont.) the deterministic RSA factor extraction (verbatim ekera_recover_actual):
      ∧ ((S.d + 1) + ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * a + 1
          ∧ (S.d + 1) - ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * b' + 1) := by
  refine ⟨?_, expectedShots_law s P_deviant, measured_multiRun_recovery S s,
    ekera_recover_actual hab hd hNfac⟩
  -- (i'): the measured object's OWN single-run mass, VERBATIM.  `P_meas` is defeq to the summand.
  exact ehMul_from_zero_measured_density_success_MeasuredUnary S wEmax wMmax cm rest ginv y_inv_inv
    params hnw

end -- noncomputable section

/-! ### §4. Kernel-cleanliness certificate. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryEndToEnd.measured_multiRun_recovery
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryEndToEnd.ehMul_measuredUnary_from_zero_factors_end_to_end

end FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryEndToEnd
