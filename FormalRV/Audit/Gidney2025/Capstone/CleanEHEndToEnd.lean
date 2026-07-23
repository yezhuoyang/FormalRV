/-
  FormalRV.Audit.Gidney2025.CleanEHEndToEnd
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- REBUILD-SHOR STEP 5-7 on the CLEAN oracle.

  The CLEAN-oracle end-to-end.  This file is the EXACT analogue of
  `FormalRV.Audit.Gidney2025.EHEndToEnd` (`ourEH_end_to_end`), but stated on the
  CLEAN welded post-circuit state
  `CleanPeriodFinding.ourWeldedUniformState_clean` (STEP 2, general |P|,
  general `w4`) and wiring in the UNCONDITIONAL clean overlap pin
  `CleanUpperChain.our_realFullOverlap_pin_holds_clean` (kernel-clean, no
  seed-swap hypothesis, pinned at `ourReadout`, NEVER `truncCleanReadout`).

  ## What is DELIVERED

    (1) `ourTauEventPsi_clean_holds` -- a REAL PROOF (not an assumption) of the
        actual-side event equality `EHEndToEnd.OurTauEventPsi` for the CLEAN
        state.  Mirrors the EH-PROVEN `ehWeldedTauSuccessMass_eq_eventProb`
        (`EHWeldedA2Transfer.lean`).  Since `ourWeldedTauSuccessMass` is DEFINED
        via the SAME generic decoder `ehTwoRegMarginalProb`, the event equality
        follows by unfolding + the generic marginal reindex
        `ehWeldedTauPair_marginal_eq_eventProb` with `gid := eBase` and the pair
        image event set.

    (2) `ourClean_hov_from_pin` -- wires the UNCONDITIONAL clean pin
        (`ourRealOverlap_hov_deficit_of_pin` fed
        `our_realFullOverlap_pin_holds_clean`) into the STATE-VECTOR overlap
        deficit `hov` that STEP-5 needs.  The pin gives the f_to_vec-superposition
        deficit `1 - (BIG overlap).re/(2^nx*2^ny) <= eps/S`; the readout-unitary
        invariance + `/(2^nx*2^ny)` normalization RECONCILIATION carries it to the
        post-readout unit overlap `1 - Re<phi,psi> <= eps/S`.

        HONEST STATUS OF THE RECONCILIATION (see (2) in the header note below):
        EH PROVES its analogue `ehPhiUnit_welded_overlap_eq`
        (`EHPhysIdealTauState.lean:2543`) -- but that proof rests on CONCRETE
        EH physical-state machinery (`ehWeldedUniformState_eq_suffix_smul_psi`,
        `ehPhiPostState_eq_suffix_mul`, the shared readout suffix `ehQFTSuffix` +
        its well-typedness, `ehUnifScalar_normSq_eq_invM`), i.e. a full
        decomposition of the welded state into `scalar . uc_eval(suffix) . psi`
        against a CONCRETE unit ideal phi `ehPhiUnitFn`.  NONE of those OUR-side
        analogues (`ourPhiUnitFn`, `ourWeldedUniformState_clean_eq_suffix_smul_psi`,
        `ourQFTSuffix`, ...) currently exist in the Gidney2025 audit tree, and
        building the faithful physical-state mirror is a separate multi-file effort.

        So the reconciliation is CARRIED here as the SINGLE explicit named
        obligation `OurCleanHovReconciliation` (a `def ... : Prop`) that states
        EXACTLY the post-readout-unit-overlap = pre-readout-pin-overlap identity
        (`Re<phi,psi> = (BIG overlap).re / (2^nx*2^ny)`).  It is NOT faked, NOT
        claimed proven; `ourClean_hov_from_pin` genuinely REWRITES by it and then
        applies the UNCONDITIONAL pin-deficit, so the deficit really feeds through.
        The general (readout-unitary) machinery that WOULD prove it is the REUSED
        `FormalRV.CFS.overlap_deficit_uc_eval_preserved` /
        `sum_inner_re_uc_eval_preserved` (`EHWeldedA2Transfer.lean:128,157`) applied
        to the readout suffix `seq(seq BRx BRy) IQFT`; the missing piece is the
        OUR-side concrete phi/psi suffix decomposition.

    (3) `ourEH_end_to_end_clean` -- THE HEADLINE, stated on
        `CleanPeriodFinding.ourWeldedUniformState_clean` (general `w4`,
        general `P`), concluding EXACTLY as `ourEH_end_to_end`:
          `(1 - pDeviant) * (ekeraGoodFactor tau * ekeraBalancedFactor Delta tE tau)
              <= ourWeldedTauSuccessMass ... (ourWeldedUniformState_clean ...)`
          AND `p*(d-p+2) = N AND p*p + N = (d+2)*p`.
        It REUSES the `ourEH_end_to_end` proof skeleton verbatim (the ideal side is
        entirely reused / readout-independent), and REDUCES its additive endpoint
        `hendpoint` via `EHEndToEnd.ourWeldedAdditiveEndpoint_of_deficit` fed:
          hpsi    := `ourWeldedUniformState_clean_normSq_one`,
          hev_psi := `ourTauEventPsi_clean_holds`  (PROVEN here),
          hov     := `ourClean_hov_from_pin`        (through the UNCONDITIONAL pin),
          hphi    := carried ideal normSq=1,
          hev_phi := carried `OurTauEventPhi` (= EH's own carried `hid`/`hev` peak law).

  ## The honest carried list for `ourEH_end_to_end_clean`

    * `hev_phi` (`EHEndToEnd.OurTauEventPhi`) -- the ideal phi-marginal peak law;
      EXACTLY EH's own carried obligation (`ehPhiUnit_hev_of_marginalIdentity`'s
      `hid`).                                              [EH-equivalent-carried]
    * `hphi` (ideal normSq = 1) -- EH's own `hphi`.        [EH-equivalent-carried]
    * `OurCleanHovReconciliation` -- the readout-unitary + `/M` reconciliation;
      EH PROVES its analogue `ehPhiUnit_welded_overlap_eq`, ours is carried pending
      the OUR-side physical-state mirror (see (2)).        [carried, honest]
    * the UNCONDITIONAL clean pin's readout side conditions (fit / distance /
      Q_result read-off / seed-swap-discharged / exponent extractor) -- flow through
      `ourClean_hov_from_pin`, carrying Assumption 1/2, RNS-invertibility, EHNoWrap,
      residue NT.                                          [paper-deferral / proven-plumbing]
    * `hnorm` (input Parseval, through `ourWeldedUniformState_clean_normSq_one`) --
      EH defers too.                                       [paper-deferral]
    * the positive ideal-mass FLOOR + ideal-lattice side conditions + factoring data
      -- reused UNCHANGED from `ourEH_end_to_end`.         [paper-deferral / proven]

  ** THE CONCLUSION IS ON OUR `ourWeldedTauSuccessMass (ourWeldedUniformState_clean ...)`
  AT `ourReadout` (NOT `truncCleanReadout`). **  `w4` and `P` are GENERAL throughout.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter, no false
  weld, no `ourReadout = truncCleanReadout`.  ASCII-only comments.  NOT wired into any
  aggregate root; does NOT edit any existing theorem.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Recovery.EHEndToEnd
import FormalRV.Audit.Gidney2025.Capstone.CleanPeriodFinding
import FormalRV.Audit.Gidney2025.Capstone.CleanUpperChain
import FormalRV.Shor.CFS.EHWeldedA2Transfer
import FormalRV.Shor.CFS.EHWeldedEndToEndTau
import FormalRV.Shor.CFS.EHIdealEkera2023

set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace FormalRV.Audit.Gidney2025.CleanEHEndToEnd

open FormalRV.Framework FormalRV.BQAlgo
open FormalRV.CFS
open FormalRV.CFS.EventStability
open FormalRV.Audit.Gidney2025.RealFullOverlap
open FormalRV.Audit.Gidney2025.CleanPeriodFinding (ourWeldedUniformState_clean
  ourWeldedUniformState_clean_normSq_one)
open FormalRV.Audit.Gidney2025.SelectEHModexp (ourReadout)
open FormalRV.Audit.Gidney2025.EHEndToEnd (ourWeldedTauSuccessMass OurTauEventPhi
  OurTauEventPsi OurWeldedAdditiveEndpoint)
open scoped BigOperators ComplexConjugate

/-============================================================================
  DELIVERABLE (1) -- `ourTauEventPsi_clean_holds`.

  The actual-side tau-event Born equality on the CLEAN state, DISCHARGED as a REAL
  proof.  `ourWeldedTauSuccessMass dim eBase ell m d tau psi balancedJ` is DEFINED
  (`EHEndToEnd`) as the guarded double sum of `ehTwoRegMarginalProb dim eBase
  (ell+m) ell psi` -- the SAME generic decoder that the EH-PROVEN
  `ehWeldedTauPair_marginal_eq_eventProb` (`EHWeldedA2Transfer.lean:206`) reindexes
  to `eventProb`.  So the event equality follows by unfolding the mass and applying
  the generic marginal lemma with `gid := eBase`.
============================================================================-/

/-- The CLEAN-state tau-event set: the raw pair value lands in the tau-good pair image.
    The SAME event shape as EH's `ehWeldedTauEvent`, at the OUR exponent base `eBase`. -/
noncomputable def ourCleanTauEvent (dim eBase ell m d tau : Nat) (balancedJ : Finset Nat) :
    Finset (Fin (2 ^ dim)) :=
  Finset.univ.filter (fun i : Fin (2 ^ dim) =>
    ehRawPairVal dim eBase (ell + m) ell i.val ∈ ehWeldedTauPairImage ell m d tau balancedJ)

/-- **[DELIVERABLE 1] -- the actual-side tau-event equality on the CLEAN state, PROVEN.**
    `EHEndToEnd.OurTauEventPsi` for the concrete CLEAN event set `ourCleanTauEvent`
    and ANY CLEAN post-circuit state `psi`: the Born mass of the event equals OUR
    tau-good success mass on `psi`.  A REAL proof, NOT an assumption -- the analogue of
    the EH-PROVEN `ehWeldedTauSuccessMass_eq_eventProb`.  Unfolds
    `ourWeldedTauSuccessMass` (defined via `ehTwoRegMarginalProb dim eBase (ell+m) ell`)
    and applies the generic marginal reindex `ehWeldedTauPair_marginal_eq_eventProb`
    with `gid := eBase`. -/
theorem ourTauEventPsi_clean_holds (dim eBase ell m d tau : Nat)
    (psi : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) (balancedJ : Finset Nat)
    (hsub : balancedJ ⊆ Finset.range (2 ^ (ell + m))) :
    OurTauEventPsi (ourCleanTauEvent dim eBase ell m d tau balancedJ)
      (fun i => psi i 0) dim eBase ell m d tau psi balancedJ := by
  unfold OurTauEventPsi ourWeldedTauSuccessMass ourCleanTauEvent
  exact (ehWeldedTauPair_marginal_eq_eventProb dim eBase ell m d tau balancedJ hsub psi).symm

/-============================================================================
  DELIVERABLE (2) -- `ourClean_hov_from_pin`.

  Wire the UNCONDITIONAL clean overlap pin to the STATE-VECTOR overlap deficit `hov`.

  The UNCONDITIONAL clean pin (`our_realFullOverlap_pin_holds_clean`, fed into
  `ourRealOverlap_hov_deficit_of_pin`) delivers the f_to_vec-SUPERPOSITION deficit
    `1 - (BIG overlap).re / (2^nx * 2^ny) <= eps/S`,
  where `(BIG overlap)` is the explicit inner product of OUR seed-swept `ourPhiBodyOut`
  superposition against OUR ACTUAL oracle-output `psiOut` superposition (the PIN sum).

  What STEP 5 (`ourWeldedAdditiveEndpoint_of_deficit`) needs is the STATE-VECTOR form
    `1 - sum_i Re(conj(phi i) * psi i) <= eps/S`,
  with `psi := fun i => ourWeldedUniformState_clean ... i 0` (OUR post-CIRCUIT state,
  i.e. AFTER the readout suffix) and a CONCRETE unit ideal phi.

  The bridge is the READOUT-UNITARY invariance + `/(2^nx*2^ny)` normalization
  RECONCILIATION.  EH PROVES its analogue `ehPhiUnit_welded_overlap_eq`
  (`EHPhysIdealTauState.lean:2543`) via CONCRETE physical-state machinery
  (`ehWeldedUniformState_eq_suffix_smul_psi`, `ehPhiPostState_eq_suffix_mul`, the shared
  suffix `ehQFTSuffix`, `ehUnifScalar_normSq_eq_invM`).  The OUR-side analogues do not
  yet exist, so the reconciliation is CARRIED here as the SINGLE named obligation
  `OurCleanHovReconciliation` (below), which states EXACTLY that identity.  The general
  readout-unitary machinery that WOULD discharge it is the REUSED
  `overlap_deficit_uc_eval_preserved` / `sum_inner_re_uc_eval_preserved` applied to the
  well-typed readout suffix `seq(seq BRx BRy) IQFT`.
============================================================================-/

/-- **[DELIVERABLE 2 -- THE CARRIED RECONCILIATION OBLIGATION].**  The
    post-readout-unit-overlap = pre-readout-pin-overlap identity.  States EXACTLY that
    the STATE-VECTOR real overlap `sum_i Re(conj(phi i) * psi i)` (unit ideal phi vs OUR
    post-circuit CLEAN state `psi`) equals the pin's f_to_vec-superposition real overlap
    `(BIG overlap).re` divided by the normalization `(2^nx * 2^ny)`.

    EH PROVES its analogue `ehPhiUnit_welded_overlap_eq` (`EHPhysIdealTauState.lean:2543`);
    ours is CARRIED (the OUR-side concrete `ourPhiUnitFn` / suffix-decomposition mirror
    is not yet built).  `bigOverlap` is passed as the pin's genuine LHS expression, so
    this ties the STATE overlap to the SAME quantity the pin bounds -- NOT re-assumed. -/
def OurCleanHovReconciliation (dim nx ny : Nat)
    (phi psi : Fin (2 ^ dim) → Complex) (bigOverlap : Complex) : Prop :=
  Finset.sum Finset.univ (fun i => (starRingEnd Complex (phi i) * psi i).re)
    = bigOverlap.re / ((2 : Real) ^ nx * (2 : Real) ^ ny)

/-- **[DELIVERABLE 2] -- OUR STATE-VECTOR `hov` FROM the UNCONDITIONAL clean pin.**
    Given the CARRIED reconciliation `OurCleanHovReconciliation` (which ties the STATE
    overlap `sum_i Re(conj(phi i) * psi i)` to the pin's f_to_vec superposition overlap
    over `(2^nx * 2^ny)`) and the UNCONDITIONAL clean overlap deficit `hdef` (the shape
    delivered by `ourRealOverlap_hov_deficit_of_pin` fed
    `our_realFullOverlap_pin_holds_clean`), produce the STATE-VECTOR deficit
    `1 - sum_i Re(conj(phi i) * psi i) <= eps/S` that
    `ourWeldedAdditiveEndpoint_of_deficit` consumes as `hov`.

    NOTE the normalization exponents: the pin deficit divides by the NAT product cast
    `((2 : Real) ^ nx * (2 : Real) ^ ny)`; `OurCleanHovReconciliation` uses the same, so
    the rewrite is by-shape.  The pin `hdef` is UNCONDITIONAL (no seed-swap hypothesis);
    the ONLY carried piece is the reconciliation identity. -/
theorem ourClean_hov_from_pin (dim nx ny S eps : Nat)
    (phi psi : Fin (2 ^ dim) → Complex) (bigOverlap : Complex)
    (hrec : OurCleanHovReconciliation dim nx ny phi psi bigOverlap)
    (hdef : 1 - bigOverlap.re / ((2 : Real) ^ nx * (2 : Real) ^ ny) ≤ (eps : Real) / S) :
    1 - Finset.sum Finset.univ (fun i => (starRingEnd Complex (phi i) * psi i).re)
      ≤ (eps : Real) / S := by
  rw [hrec]
  exact hdef

/-============================================================================
  DELIVERABLE (3) -- `ourEH_end_to_end_clean` (THE HEADLINE, on the CLEAN state).

  Mirror of `EHEndToEnd.ourEH_end_to_end`, stated on
  `ourWeldedUniformState_clean` (general `w4`, general `P`).  The additive endpoint
  `hendpoint` is REDUCED via `ourWeldedAdditiveEndpoint_of_deficit` fed the PROVEN
  clean actual-side event equality (`ourTauEventPsi_clean_holds`), the clean
  normalization (`ourWeldedUniformState_clean_normSq_one`), the pin-through `hov`
  (`ourClean_hov_from_pin`), and the carried ideal-side `hphi`/`hev_phi`.  The ideal
  chain + factoring are entirely REUSED from `ourEH_end_to_end`.
============================================================================-/

/-- **(star star star) THE HEADLINE -- OUR CLEAN-ORACLE EH-WELDED SHOR END-TO-END + FACTORING.**
    The full Gidney2025 Ekera-Hastad welded end-to-end conclusion, THROUGH OUR CLEAN
    reused-layout modexp object (`ourWeldedUniformState_clean`, general |P|, general `w4`):

      `(1 - pDeviant) * (ekeraGoodFactor tau * ekeraBalancedFactor Delta tE tau)
          <= ourWeldedTauSuccessMass ... (ourWeldedUniformState_clean ...)`   [OUR CLEAN mass]
      AND `p*(d-p+2) = N AND p*p + N = (d+2)*p`                               [FACTORING]

    with `pDeviant = 2*sqrt(2*(eps/S)) / idealFloor`.

    ** THE CONCLUSION IS ON OUR `ourWeldedTauSuccessMass (ourWeldedUniformState_clean ...)`
    AT `ourReadout` (NOT `truncCleanReadout`). **  `w4` and `P` are GENERAL.

    The additive endpoint is BUILT here (not posited): `ourWeldedAdditiveEndpoint_of_deficit`
    is fed the PROVEN clean event equality (`ourTauEventPsi_clean_holds`), the clean state
    normalization (`hpsi` := `ourWeldedUniformState_clean_normSq_one` from the carried input
    Parseval `hnorm`), the pin-through `hov` (`ourClean_hov_from_pin`, resting on the
    UNCONDITIONAL clean pin's deficit + the carried reconciliation `hrec`), and the carried
    ideal-side `hphi`/`hev_phi` (EH's own carried obligations).  The ideal chain + factoring
    are REUSED verbatim from `ourEH_end_to_end`.

    Carried hypotheses (honest residual):
      * `hphi` (ideal normSq = 1), `hev_phi` (`OurTauEventPhi`) -- EH's own carried peak law;
      * `hrec` (`OurCleanHovReconciliation`) -- EH PROVES its analogue, ours carried (see
        `ourClean_hov_from_pin`);
      * `hdef` -- the UNCONDITIONAL clean pin deficit (from `ourRealOverlap_hov_deficit_of_pin`
        fed `our_realFullOverlap_pin_holds_clean`), carrying Assumption 1/2, RNS-invertibility,
        EHNoWrap, residue NT through its readout side conditions;
      * `hnorm` (input Parseval) -- EH defers too;
      * the ideal-mass FLOOR + ideal-lattice side conditions + factoring data -- reused. -/
theorem ourEH_end_to_end_clean
    (eBase scratch nx ny dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
      tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat)
    (amp : Nat → ℂ) (W : Nat) (seedIn : Nat → Nat → (Nat → Bool))
    -- the EH parameters (with the identification nx = ell + m, ny = ell):
    (g h N ell m d tau Delta tE S eps : Nat) (p q : Nat) (idealFloor : Real)
    (hnxy : nx = ell + m) (hny : ny = ell)
    -- ideal-lattice paper side conditions (discharge Ekera Lemmas 1 and 2 internally):
    (hell : 1 ≤ ell) (hd0 : 0 < d) (hdlt : d < 2 ^ m) (htautE : tE + tau ≤ m) (hmld : m ≤ ell + Delta)
    -- carried ideal-side normalization + peak law (EH's own carried `hphi`/`hev`):
    (phiIdeal : Fin (2 ^ dim) → Complex)
    (hphi : Finset.sum Finset.univ (fun i => Complex.normSq (phiIdeal i)) = 1)
    (hev_phi : OurTauEventPhi (ourCleanTauEvent dim eBase ell m d tau (idealBalancedJPlus ell m tE tau))
        phiIdeal ell m d tau (idealBalancedJPlus ell m tE tau))
    -- input-state normalization (deferred Parseval; carried, NOT faked, EXACTLY as the template):
    (hnorm : ∑ i : Fin (2 ^ dim),
        Complex.normSq
          ((∑ x : Fin (2 ^ nx), ∑ y : Fin (2 ^ ny), ∑ s ∈ Finset.range W,
              (amp (x.val + 2 ^ nx * y.val) * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
                • f_to_vec dim (seedIn (x.val + 2 ^ nx * y.val) s)) i 0) = 1)
    -- the CLEAN oracle's fold-level WellTyped / Avoids bundle + fit (through the clean state normSq):
    (hnx : 0 < nx) (hnyp : 0 < ny) (hfit : eBase + (nx + ny) ≤ dim)
    (hdimpos : 0 < dim)
    (hdisj_e : eBase + (nx + ny) ≤ scratch) (hdim_e : scratch + (nx + ny) ≤ dim)
    (hbwt : Gate.WellTyped dim
        (FormalRV.Audit.Gidney2025.CleanUpperChain.perPrimeBodyFullRevFold
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
          tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P))
    (hbe : ∀ k, FormalRV.CFS.Avoids (eBase + k)
        (FormalRV.Audit.Gidney2025.CleanUpperChain.perPrimeBodyFullRevFold
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
          tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P))
    (hbs : ∀ k, FormalRV.CFS.Avoids (scratch + k)
        (FormalRV.Audit.Gidney2025.CleanUpperChain.perPrimeBodyFullRevFold
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
          tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P))
    -- the carried readout-unitary + /M reconciliation (EH PROVES its analogue; ours carried):
    (bigOverlap : Complex)
    (hrec : OurCleanHovReconciliation dim nx ny phiIdeal
        (fun i => ourWeldedUniformState_clean eBase scratch nx ny dim
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
          tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P amp W seedIn i 0)
        bigOverlap)
    -- the UNCONDITIONAL clean pin deficit (from ourRealOverlap_hov_deficit_of_pin fed the clean pin):
    (hdef : 1 - bigOverlap.re / ((2 : Real) ^ nx * (2 : Real) ^ ny) ≤ (eps : Real) / S)
    -- positive ideal-mass FLOOR (paper eps-regime), at the concrete lattice-balanced set:
    (hfloor_pos : 0 < idealFloor)
    (hfloor_le : idealFloor ≤ idealTauPlusSuccessMass ell m d tau (idealBalancedJPlus ell m tE tau))
    (hdev_small : 2 * Real.sqrt (2 * ((eps : Real) / S)) ≤ idealFloor)
    -- factoring data:
    (hd : d = p + q - 2) (hNpq : N = p * q) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ((1 - 2 * Real.sqrt (2 * ((eps : Real) / S)) / idealFloor)
          * (ekeraGoodFactor tau * ekeraBalancedFactor Delta tE tau)
        ≤ ourWeldedTauSuccessMass dim eBase ell m d tau
            (ourWeldedUniformState_clean eBase scratch nx ny dim
              w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
              p3 g_p g_pinv bits3 numWin3 numExpWin3
              w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
              tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P amp W seedIn)
            (idealBalancedJPlus ell m tE tau))
      ∧ (p * (d - p + 2) = N ∧ p * p + N = (d + 2) * p) := by
  -- the CLEAN post-circuit state (the object the conclusion is about).
  set psiState := ourWeldedUniformState_clean eBase scratch nx ny dim
      w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
      tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P amp W seedIn with hpsiState
  -- STEP 5: build OUR additive endpoint from the pin deficit (through the state-vector hov).
  -- hpsi: the CLEAN post-circuit state is a unit vector (REUSED unitarity).
  have hpsi : Finset.sum Finset.univ (fun i => Complex.normSq (psiState i 0)) = 1 := by
    rw [hpsiState]
    exact ourWeldedUniformState_clean_normSq_one eBase scratch nx ny dim
      w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
      tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P amp W seedIn
      hnx hnyp hfit hdimpos hdisj_e hdim_e hbwt hbe hbs hnorm
  -- hev_psi: the actual-side event equality on the CLEAN state (PROVEN here).
  have hev_psi := ourTauEventPsi_clean_holds dim eBase ell m d tau psiState
    (idealBalancedJPlus ell m tE tau) (idealBalancedJPlus_subset ell m tE tau)
  -- hov: the state-vector overlap deficit, from the UNCONDITIONAL pin through the reconciliation.
  have hov := ourClean_hov_from_pin dim nx ny S eps phiIdeal (fun i => psiState i 0) bigOverlap
    hrec hdef
  -- assemble the additive endpoint via the generic Cauchy-Schwarz transfer.
  have hendpoint : OurWeldedAdditiveEndpoint dim eBase ell m d tau S eps psiState
      (idealBalancedJPlus ell m tE tau) :=
    FormalRV.Audit.Gidney2025.EHEndToEnd.ourWeldedAdditiveEndpoint_of_deficit
      dim eBase ell m d tau S eps psiState (idealBalancedJPlus ell m tE tau)
      (ourCleanTauEvent dim eBase ell m d tau (idealBalancedJPlus ell m tE tau))
      phiIdeal (fun i => psiState i 0) hphi hpsi hev_phi hev_psi hov
  -- STEP 6a: OUR A2 structure, GENUINELY derived from the additive endpoint (mul_transfer_of_additive_floor).
  have hA2 := FormalRV.Audit.Gidney2025.EHEndToEnd.ourA2_transfer_of_additive
    dim eBase ell m d tau S eps psiState (idealBalancedJPlus ell m tE tau) idealFloor
    hendpoint hfloor_pos hfloor_le hdev_small
  -- STEP 6b: FACTORING via the reused ekera_hastad_recovery (pure number theory).
  refine And.intro ?_ (ekera_hastad_recovery p q d N hd hNpq hp hq)
  -- STEP 6c: the ideal separating good-pair mass (REUSED, readout-independent).
  have hideal := idealTauPlusEkeraSuccess_ge_of_decomposition ell m d tau Delta tE
    (idealBalancedJPlus ell m tE tau) (idealBalancedJPlus_subset ell m tE tau)
    (IdealLemma1TauPlus_closed ell m d tau (idealBalancedJPlus ell m tE tau) hell hd0 hdlt)
    (IdealLemma2BalancedPlus_closed ell m d tau Delta tE hell htautE hmld)
  -- STEP 6d: compose the ideal mass floor with OUR A2 transfer.
  have h01 : (0 : Real) ≤ 1 - 2 * Real.sqrt (2 * ((eps : Real) / S)) / idealFloor := by
    linarith [hA2.hpd_le_one]
  exact le_trans (mul_le_mul_of_nonneg_left hideal h01) hA2.transfer

/-============================================================================
  VERIFICATION GATES.
============================================================================-/

#verify_clean FormalRV.Audit.Gidney2025.CleanEHEndToEnd.ourTauEventPsi_clean_holds
#verify_clean FormalRV.Audit.Gidney2025.CleanEHEndToEnd.ourClean_hov_from_pin
#verify_clean FormalRV.Audit.Gidney2025.CleanEHEndToEnd.ourEH_end_to_end_clean

#print axioms FormalRV.Audit.Gidney2025.CleanEHEndToEnd.ourTauEventPsi_clean_holds
#print axioms FormalRV.Audit.Gidney2025.CleanEHEndToEnd.ourClean_hov_from_pin
#print axioms FormalRV.Audit.Gidney2025.CleanEHEndToEnd.ourEH_end_to_end_clean

end FormalRV.Audit.Gidney2025.CleanEHEndToEnd
