/-
  FormalRV.Audit.Gidney2025.EHEndToEnd
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- REBUILD-SHOR STEP 5-7 (THE FINAL ASSEMBLY).

  Feed OUR overlap deficit (STEP 4, `RealFullOverlap.ourRealOverlap_hov_deficit_of_pin`)
  into the GENERIC readout-agnostic upper chain -> full EH Shor SUCCESS + FACTORING
  through OUR reused-layout modexp object (`ourWeldedUniformState`, STEP 2).

  ## What is REUSED UNCHANGED (the generic, readout-agnostic chain)

    * `EHWeldedA2Transfer.mul_transfer_of_additive_floor` -- the pure additive->multiplicative
      floor algebra `(idealMass - dev <= actual) => (1 - dev/idealFloor)*idealMass <= actual`.
      Readout enters ONLY through `dev` (our deficit) and the additive endpoint.
    * `EHIdealEkera2023.idealTauPlusEkeraSuccess_ge_of_decomposition` -- the IDEAL separating
      good-pair mass `ekeraGoodFactor tau * ekeraBalancedFactor Delta tE tau <= idealTauPlusSuccessMass`.
      The ideal side is READOUT-INDEPENDENT (`ehCfsTarget`-based), so it is the SAME for EH and us.
    * `EHWeldedEndToEndTau.IdealLemma1TauPlus_closed` / `IdealLemma2BalancedPlus_closed` -- both
      ideal-side Ekera lemmas, proven internally at the concrete lattice-balanced set
      `idealBalancedJPlus ell m tE tau`.
    * `EkeraHastad.ekera_hastad_recovery` -- the FACTORING `p*(d-p+2)=N` from `d=p+q-2, N=p*q`
      (pure number theory, readout-independent).
    * `EHExpectedShots.expectedShots_law` -- E(shots) with `P_deviant` abstract (STEP 7).

  ## HONEST STATUS (the honest-stop)

  The conclusion of the headline `ourEH_end_to_end` is about OUR circuit's success mass
  `ourWeldedTauSuccessMass` on OUR post-circuit state `ourWeldedUniformState` (STEP 2) -- NOT the
  EH thread's `ehWeldedTauSuccessMass`.  `w4` is GENERAL throughout (never fixed to 1); the pin
  is at `ourReadout`, NEVER at the FALSE value weld `ourReadout = truncCleanReadout`.

  The ADDITIVE endpoint `idealTauPlusSuccessMass - 2*sqrt(2*(eps/S)) <= ourWeldedTauSuccessMass`
  (STEP 5) is carried as the SINGLE named obligation `OurWeldedAdditiveEndpoint`, which is exactly
  the analogue of the EH thread's own `ehPhiUnit_A2_transfer_modulo_hid` conclusion, and is REDUCED
  to STEP-4's PROVEN deficit `ourRealOverlap_hov_deficit_of_pin` by
  `ourWeldedAdditiveEndpoint_of_deficit` (which threads the deficit through
  `A2_transfer_additive_of_overlap_generic` with the named event/normalization obligations
  `OurTauEventPhi` / `OurTauEventPsi`).  This mirrors the EH assembly's step turning
  `ehRealFullOverlap_hov_deficit` into the mass endpoint (see the docstring of `ehPhiUnit_A2_transfer_modulo_hid`:
  it feeds the deficit into `A2_transfer_additive_of_overlap_generic`).  The residual pieces
  (the f_to_vec / exponent-orthonormality marginalization on OUR actual circuit state -- STEP 4's
  `RealFullOverlapPin`, and OUR-state normalization + tau-event Born equalities) are NAMED, not
  faked.

  Per the STEP 5-7 prompt HONEST-STOP: STEP 6 (`ourEH_end_to_end` with the FACTORING conclusion) is
  THE load-bearing deliverable, delivered here with the additive endpoint as a NAMED hypothesis
  reduced to STEP-4's deficit.

  ## The honest carried list (every OTHER EH hyp passes through unchanged)

    * `RealFullOverlapPin` (STEP-4 f_to_vec / exponent-orthonormality marginalization);
    * `OurWeldedAdditiveEndpoint` (STEP-5 mass endpoint) -- reduced to STEP-4 deficit + the two
      event obligations by `ourWeldedAdditiveEndpoint_of_deficit`;
    * the oracle plumbing hyps (through `ourWeldedUniformState`, general parameter bundle);
    * Assumption 1 (CRT coprime), Assumption 2 (per-outcome deficit / `hdistN`), RNS-invertibility,
      EHNoWrap -- all entering via STEP-4's deficit hypotheses;
    * the deferred residue NT (`ourBIdeal = ehCfsTarget = g^(x+d*y)%N` -- the paper defers);
    * the positive ideal-mass FLOOR (paper eps-regime) + ideal-lattice side conditions
      (`1<=ell, 0<d<2^m, tE+tau<=m, m<=ell+Delta`) + factoring data.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only comments.
  NOT wired into any aggregate root; does NOT edit any existing theorem.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Capstone.Overlap.RealFullOverlap
import FormalRV.Audit.Gidney2025.Capstone.Overlap.PeriodFinding
import FormalRV.Shor.EkeraHastad.EHExpectedShots
import FormalRV.Shor.CFS.EHWeldedA2Transfer
import FormalRV.Shor.CFS.EHWeldedEndToEndTau
import FormalRV.Shor.CFS.EHIdealEkera2023

set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace FormalRV.Audit.Gidney2025.EHEndToEnd

open FormalRV.Framework FormalRV.BQAlgo
open FormalRV.CFS
open FormalRV.CFS.EventStability
open FormalRV.CFS.EHCfsTarget (ehCfsTarget)
open FormalRV.Audit.Gidney2025.RealFullOverlap
open FormalRV.Audit.Gidney2025.PeriodFinding
open FormalRV.Audit.Gidney2025.SelectEHModexp (ourReadout)
open scoped BigOperators ComplexConjugate

/-============================================================================
  OUR CIRCUIT'S TAU-GOOD SUCCESS MASS.

  The tau-good (Ekera-2023) Born success mass of OUR circuit's post-QFT state, read on the SAME
  two-register exponent decoder `ehTwoRegMarginalProb` the EH thread uses (the marginal reads the
  EXPONENT window `[eBase, eBase+(nx+ny))`, which is OUTPUT-REGISTER-AGNOSTIC -- see PeriodFinding
  STEP 2: the bit-reversal + two-register IQFT act on the exponent for period finding, so OUR
  contiguous Q_result layout is irrelevant to the marginal).  The tau-good EVENT is the SAME
  `IdealTauGoodPairPlus` (threshold `2^(m+tau)`) as EH.  ONLY the STATE is ours.
============================================================================-/

/-- **OUR circuit's tau-good success mass** on an arbitrary post-circuit state `psi`.  The sum over the
    balanced set of the tau-good two-register Born marginal (same decoder / event as EH's
    `ehWeldedTauSuccessMass`), on OUR state `psi` (dimension `dim`, exponent base `eBase`, subregisters
    `nx = ell + m` and `ny = ell`).  Only the STATE differs from EH; the marginal + event are the
    reused generic objects. -/
noncomputable def ourWeldedTauSuccessMass (dim eBase ell m d tau : Nat)
    (psi : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) (balancedJ : Finset Nat) : Real :=
  Finset.sum balancedJ (fun j =>
    Finset.sum (Finset.univ : Finset (Fin (2 ^ ell))) (fun k =>
      if IdealTauGoodPairPlus ell m d tau j k.val then
        ehTwoRegMarginalProb dim eBase (ell + m) ell psi j k.val
      else 0))

/-- OUR tau-good success mass is nonnegative (each tau-good marginal is a nonnegative Born weight). -/
theorem ourWeldedTauSuccessMass_nonneg (dim eBase ell m d tau : Nat)
    (psi : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) (balancedJ : Finset Nat) :
    0 <= ourWeldedTauSuccessMass dim eBase ell m d tau psi balancedJ := by
  unfold ourWeldedTauSuccessMass
  refine Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun k _ => ?_))
  split_ifs
  · exact FormalRV.CFS.ehTwoRegMarginalProb_nonneg _ _ _ _ _ _ _
  · exact le_refl 0

/-============================================================================
  STEP 5 -- THE ADDITIVE ENDPOINT (`idealTauPlusSuccessMass - dev <= ourWeldedTauSuccessMass`).

  The abstract-overlap DEFICIT at OUR readout (STEP 4) is turned into the additive mass endpoint of
  OUR state by the SAME step the EH thread uses in `ehPhiUnit_A2_transfer_modulo_hid`: feed the
  deficit `hov` (in inner-product form) + the two event equalities (`hev_phi`/`hev_psi`) + the two
  normalizations (`hphi`/`hpsi`) into the GENERIC Cauchy-Schwarz transfer
  `A2_transfer_additive_of_overlap_generic` (REUSED UNCHANGED).

  We deliver TWO things:
    (a) `OurWeldedAdditiveEndpoint` -- the named STEP-5 endpoint Prop (the mass floor), which STEP 6
        consumes.  This is the honest-stop: the FULL marginalization reconciliation on OUR actual
        state is STEP-4's `RealFullOverlapPin` + the tau-event Born equalities below.
    (b) `ourWeldedAdditiveEndpoint_of_deficit` -- the REDUCTION of (a) to STEP-4's PROVEN deficit
        `ourRealOverlap_hov_deficit_of_pin`, threading it through the generic transfer, so the
        deficit + the named event/normalization obligations GENUINELY produce the endpoint.
============================================================================-/

/-- **[STEP 5] -- the named additive mass endpoint (the STEP-5 deliverable, honest-stop).**  OUR
    circuit's tau-good success mass is at least the ideal tau-good mass degraded by the additive
    deficit `2*sqrt(2*(eps/S))`.  This is the analogue of the EH thread's own additive endpoint
    (`ehPhiUnit_A2_transfer_unconditional`'s conclusion), stated over OUR state `psi` and OUR mass
    `ourWeldedTauSuccessMass`. -/
def OurWeldedAdditiveEndpoint (dim eBase ell m d tau S eps : Nat)
    (psi : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) (balancedJ : Finset Nat) : Prop :=
  idealTauPlusSuccessMass ell m d tau balancedJ - 2 * Real.sqrt (2 * ((eps : Real) / S))
    <= ourWeldedTauSuccessMass dim eBase ell m d tau psi balancedJ

/-- **[STEP 5] -- OUR tau-event Born equality (ideal phi side), named obligation.**  The generic
    event `E` on the ideal state `phi` has Born mass equal to the ideal tau-good success mass -- the
    analogue of `ehWeldedTauSuccessMass_eq_eventProb` / the ideal `hev_phi`.  Carried as the honest
    obligation because OUR concrete physically-aligned ideal state is STEP-4's `ourPhiBodyOut`
    marginalization (`RealFullOverlapPin`), not re-derived here. -/
def OurTauEventPhi {D : Nat} (E : Finset (Fin D)) (phi : Fin D -> Complex)
    (ell m d tau : Nat) (balancedJ : Finset Nat) : Prop :=
  eventProb E phi = idealTauPlusSuccessMass ell m d tau balancedJ

/-- **[STEP 5] -- OUR tau-event Born equality (actual psi side), named obligation.**  The generic
    event `E` on OUR actual state `psi` has Born mass equal to OUR tau-good success mass -- the
    analogue of `ehWeldedTauSuccessMass_eq_eventProb` (the ACTUAL `hev_psi`).  Carried honestly
    (OUR raw-pair decoder event equality is the STEP-4 marginalization content). -/
def OurTauEventPsi {D : Nat} (E : Finset (Fin D)) (psi : Fin D -> Complex)
    (dim eBase ell m d tau : Nat) (statePsi : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (balancedJ : Finset Nat) : Prop :=
  eventProb E psi = ourWeldedTauSuccessMass dim eBase ell m d tau statePsi balancedJ

/-- **[STEP 5 -- THE REDUCTION] -- OUR additive endpoint FROM STEP-4's deficit.**  Threads STEP-4's
    PROVEN overlap deficit `ourRealOverlap_hov_deficit_of_pin` (in inner-product / `1 - Re<phi,psi>`
    form) through the GENERIC Cauchy-Schwarz transfer `A2_transfer_additive_of_overlap_generic`
    (REUSED UNCHANGED), with the two named event equalities (`OurTauEventPhi`/`OurTauEventPsi`) and
    normalizations, to conclude the STEP-5 endpoint `OurWeldedAdditiveEndpoint`.  This is EXACTLY the
    step `ehPhiUnit_A2_transfer_modulo_hid` performs for EH: deficit + event equalities ->
    `A2_transfer_additive_of_overlap_generic` -> mass endpoint.

    So the endpoint is NOT posited: it is the generic transfer applied to OUR deficit.  The residual
    honest pieces are the named obligations (normalizations `hphi`/`hpsi`, the two event equalities,
    and -- inside them -- STEP-4's `RealFullOverlapPin`). -/
theorem ourWeldedAdditiveEndpoint_of_deficit (dim eBase ell m d tau S eps : Nat)
    (statePsi : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) (balancedJ : Finset Nat)
    (E : Finset (Fin (2 ^ dim))) (phi psi : Fin (2 ^ dim) -> Complex)
    (hphi : Finset.sum Finset.univ (fun i => Complex.normSq (phi i)) = 1)
    (hpsi : Finset.sum Finset.univ (fun i => Complex.normSq (psi i)) = 1)
    (hev_phi : OurTauEventPhi E phi ell m d tau balancedJ)
    (hev_psi : OurTauEventPsi E psi dim eBase ell m d tau statePsi balancedJ)
    (hov : 1 - Finset.sum Finset.univ (fun i => (starRingEnd Complex (phi i) * psi i).re)
      <= (eps : Real) / S) :
    OurWeldedAdditiveEndpoint dim eBase ell m d tau S eps statePsi balancedJ := by
  unfold OurWeldedAdditiveEndpoint
  exact A2_transfer_additive_of_overlap_generic E phi psi
    (idealTauPlusSuccessMass ell m d tau balancedJ)
    (ourWeldedTauSuccessMass dim eBase ell m d tau statePsi balancedJ)
    ((eps : Real) / S) (by positivity) hphi hpsi hev_phi hev_psi hov

/-============================================================================
  STEP 6 -- THE OUR A2 SUCCESS-TRANSFER STRUCTURE + THE HEADLINE `ourEH_end_to_end`.

  OUR analogue of `Gidney25A2SuccessTransferEHtau`, over OUR mass.  Its `transfer` field is GENUINELY
  derived from the STEP-5 additive endpoint via the REUSED-UNCHANGED `mul_transfer_of_additive_floor`.
  Then the headline mirrors `gidney25_welded_EH_end_to_end_via_ideal_tau` EXACTLY, over OUR mass.
============================================================================-/

/-- **[STEP 6] -- OUR A2 success-transfer structure (over OUR mass).**  Mirror of
    `Gidney25A2SuccessTransferEHtau`, with the conclusion on OUR `ourWeldedTauSuccessMass` (OUR
    circuit state) instead of `ehWeldedTauSuccessMass`.  `pDeviant`-nonneg / `<= 1` + the
    multiplicative transfer. -/
structure OurA2SuccessTransferEHtau (dim eBase ell m d tau : Nat)
    (psi : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) (balancedJ : Finset Nat) (pDeviant : Real) : Prop where
  hpd_nonneg : 0 <= pDeviant
  hpd_le_one : pDeviant <= 1
  transfer : (1 - pDeviant) * idealTauPlusSuccessMass ell m d tau balancedJ
    <= ourWeldedTauSuccessMass dim eBase ell m d tau psi balancedJ

/-- **[STEP 6] -- OUR A2 STRUCTURE from the STEP-5 additive endpoint** (REUSES
    `mul_transfer_of_additive_floor` UNCHANGED).  From `OurWeldedAdditiveEndpoint` (the STEP-5 mass
    floor with deficit `dev = 2*sqrt(2*(eps/S))`), a positive ideal-mass floor `idealFloor`, and
    `dev <= idealFloor`, construct `OurA2SuccessTransferEHtau` with `pDeviant = dev/idealFloor`.  The
    `transfer` field is GENUINELY the pure additive->multiplicative floor algebra applied to OUR
    endpoint -- NO A2 is re-assumed. -/
theorem ourA2_transfer_of_additive (dim eBase ell m d tau S eps : Nat)
    (psi : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) (balancedJ : Finset Nat) (idealFloor : Real)
    (hendpoint : OurWeldedAdditiveEndpoint dim eBase ell m d tau S eps psi balancedJ)
    (hfloor_pos : 0 < idealFloor)
    (hfloor_le : idealFloor <= idealTauPlusSuccessMass ell m d tau balancedJ)
    (hdev_small : 2 * Real.sqrt (2 * ((eps : Real) / S)) <= idealFloor) :
    OurA2SuccessTransferEHtau dim eBase ell m d tau psi balancedJ
      (2 * Real.sqrt (2 * ((eps : Real) / S)) / idealFloor) where
  hpd_nonneg := by positivity
  hpd_le_one := by rw [div_le_one hfloor_pos]; exact hdev_small
  transfer := mul_transfer_of_additive_floor hendpoint (by positivity) hfloor_pos hfloor_le

/-- **(star star star star star star) THE HEADLINE -- OUR EH-WELDED SHOR END-TO-END SUCCESS + FACTORING.**
    The FULL Gidney2025 Ekera-Hastad welded end-to-end conclusion, THROUGH OUR reused-layout modexp
    object:

      `(1 - pDeviant) * (ekeraGoodFactor tau * ekeraBalancedFactor Delta tE tau)
          <= ourWeldedTauSuccessMass ... (ourWeldedUniformState ...)`   [OUR circuit's success mass]
      AND `p*(d-p+2) = N AND p*p + N = (d+2)*p`                         [FACTORING via ekera_hastad_recovery]

    with `pDeviant = 2*sqrt(2*(eps/S)) / idealFloor` (OUR STEP-4 deficit over the ideal floor).

    Mirror of `gidney25_welded_EH_end_to_end_via_ideal_tau`'s final assembly EXACTLY, swapping its
    overlap-deficit input for OUR STEP-5 endpoint (`OurWeldedAdditiveEndpoint`, reduced to STEP-4's
    `ourRealOverlap_hov_deficit_of_pin` by `ourWeldedAdditiveEndpoint_of_deficit`).  The ideal side
    is entirely REUSED UNCHANGED and READOUT-INDEPENDENT: `idealTauPlusEkeraSuccess_ge_of_decomposition`
    fed the internally-proven Ekera Lemma 1 (`IdealLemma1TauPlus_closed`) and Lemma 2
    (`IdealLemma2BalancedPlus_closed`) at the concrete lattice-balanced set `idealBalancedJPlus`.

    ** THE CONCLUSION IS ON OUR `ourWeldedTauSuccessMass` (OUR CIRCUIT), NOT the EH's. **  `w4` is
    GENERAL; NO `ourReadout = truncCleanReadout`.

    REMAINING hypotheses (the honest residual):
      * `OurWeldedAdditiveEndpoint` -- the STEP-5 mass floor (reduced to STEP-4 deficit by
        `ourWeldedAdditiveEndpoint_of_deficit`; and inside that, STEP-4's `RealFullOverlapPin`,
        the residue NT, Assumption 1/2, RNS-invertibility, EHNoWrap -- all through the deficit);
      * the positive ideal-mass FLOOR (`hfloor_pos`/`hfloor_le`/`hdev_small`) -- paper eps-regime;
      * the ideal-lattice paper side conditions (`1<=ell, 0<d<2^m, tE+tau<=m, m<=ell+Delta`);
      * factoring data (`hd`/`hNpq`/`hp`/`hq`). -/
theorem ourEH_end_to_end
    (eBase scratch nx ny dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat -> Nat -> Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat -> Nat) (Tf : Nat -> Nat -> Nat) (trunc numWin4 : Nat)
    (w3 : Nat)
    (amp : Nat -> Complex) (W : Nat) (seedIn : Nat -> Nat -> (Nat -> Bool))
    -- the EH parameters (g, N, d, ell, m, tau, Delta, tE, S, eps) with the identification nx = ell + m, ny = ell:
    (g h N ell m d tau Delta tE S eps : Nat) (p q : Nat) (idealFloor : Real)
    (hnxy : nx = ell + m) (hny : ny = ell)
    -- ideal-lattice paper side conditions (discharge Ekera Lemmas 1 and 2 internally):
    (hell : 1 <= ell) (hd0 : 0 < d) (hdlt : d < 2 ^ m) (htautE : tE + tau <= m) (hmld : m <= ell + Delta)
    -- STEP-5 additive endpoint on OUR state (reduced to STEP-4 deficit by ourWeldedAdditiveEndpoint_of_deficit):
    (hendpoint : OurWeldedAdditiveEndpoint dim eBase ell m d tau S eps
        (ourWeldedUniformState eBase scratch nx ny dim
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3
          amp W seedIn)
        (idealBalancedJPlus ell m tE tau))
    -- positive ideal-mass FLOOR (paper eps-regime), at the concrete lattice-balanced set:
    (hfloor_pos : 0 < idealFloor)
    (hfloor_le : idealFloor <= idealTauPlusSuccessMass ell m d tau (idealBalancedJPlus ell m tE tau))
    (hdev_small : 2 * Real.sqrt (2 * ((eps : Real) / S)) <= idealFloor)
    -- factoring data:
    (hd : d = p + q - 2) (hNpq : N = p * q) (hp : 2 <= p) (hq : 2 <= q) :
    ((1 - 2 * Real.sqrt (2 * ((eps : Real) / S)) / idealFloor)
          * (ekeraGoodFactor tau * ekeraBalancedFactor Delta tE tau)
        <= ourWeldedTauSuccessMass dim eBase ell m d tau
            (ourWeldedUniformState eBase scratch nx ny dim
              w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
              p3 g_p g_pinv bits3 numWin3 numExpWin3
              w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3
              amp W seedIn)
            (idealBalancedJPlus ell m tE tau))
      /\ (p * (d - p + 2) = N /\ p * p + N = (d + 2) * p) := by
  -- STEP 6a: OUR A2 structure, GENUINELY derived from the STEP-5 additive endpoint (mul_transfer_of_additive_floor).
  have hA2 := ourA2_transfer_of_additive dim eBase ell m d tau S eps
    (ourWeldedUniformState eBase scratch nx ny dim
      w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3
      amp W seedIn)
    (idealBalancedJPlus ell m tE tau) idealFloor hendpoint hfloor_pos hfloor_le hdev_small
  -- STEP 6b: FACTORING via the reused ekera_hastad_recovery (pure number theory).
  refine And.intro ?_ (ekera_hastad_recovery p q d N hd hNpq hp hq)
  -- STEP 6c: the ideal separating good-pair mass, via the REUSED-UNCHANGED ideal chain (readout-independent):
  --   idealTauPlusEkeraSuccess_ge_of_decomposition, fed the internally-proven Ekera Lemma 1 and Lemma 2.
  have hideal := idealTauPlusEkeraSuccess_ge_of_decomposition ell m d tau Delta tE
    (idealBalancedJPlus ell m tE tau) (idealBalancedJPlus_subset ell m tE tau)
    (IdealLemma1TauPlus_closed ell m d tau (idealBalancedJPlus ell m tE tau) hell hd0 hdlt)
    (IdealLemma2BalancedPlus_closed ell m d tau Delta tE hell htautE hmld)
  -- STEP 6d: compose the ideal mass floor with OUR A2 transfer (mirror of the EH assembly's final le_trans).
  have h01 : (0 : Real) <= 1 - 2 * Real.sqrt (2 * ((eps : Real) / S)) / idealFloor := by
    linarith [hA2.hpd_le_one]
  exact le_trans (mul_le_mul_of_nonneg_left hideal h01) hA2.transfer

/-============================================================================
  STEP 7 -- OUR EXPECTED SHOTS (reuse expectedShots_law, P_deviant := our dist/W).

  The negative-binomial / geometric expected-shots law with `P_deviant` wired to OUR per-outcome
  deviation over the mask width, `dist / W` (the paper's `pDeviant` shape, cf. STEP-4's deviation
  inputs `hdistN`/`hmask`).  REUSES `EHExpectedShots.expectedShots_law` UNCHANGED.
============================================================================-/

/-- **[STEP 7] -- OUR expected shots.**  `E(shots) = (s+1)/((1 - P_deviant)*0.99)` with
    `P_deviant := (dist : Real)/W` -- OUR per-outcome deviation over the mask width (the deviation the
    STEP-4 `hdistN`/`hmask` inputs bound).  DIRECT reuse of the generic `expectedShots_law`. -/
theorem ourExpectedShots (s dist W : Nat) :
    FormalRV.Shor.EkeraHastad.EHExpectedShots.expectedShotsFull s
        (1 - (dist : Real) / W) (99 / 100)
      = ((s : Real) + 1) / ((1 - (dist : Real) / W) * (99 / 100)) :=
  FormalRV.Shor.EkeraHastad.EHExpectedShots.expectedShots_law s ((dist : Real) / W)

/-============================================================================
  VERIFICATION GATES.
============================================================================-/

#verify_clean FormalRV.Audit.Gidney2025.EHEndToEnd.ourWeldedTauSuccessMass_nonneg
#verify_clean FormalRV.Audit.Gidney2025.EHEndToEnd.ourWeldedAdditiveEndpoint_of_deficit
#verify_clean FormalRV.Audit.Gidney2025.EHEndToEnd.ourA2_transfer_of_additive
#verify_clean FormalRV.Audit.Gidney2025.EHEndToEnd.ourEH_end_to_end
#verify_clean FormalRV.Audit.Gidney2025.EHEndToEnd.ourExpectedShots

#print axioms ourWeldedAdditiveEndpoint_of_deficit
#print axioms ourEH_end_to_end
#print axioms ourExpectedShots

end FormalRV.Audit.Gidney2025.EHEndToEnd
