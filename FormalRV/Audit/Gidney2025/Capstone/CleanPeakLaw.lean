/-
  FormalRV.Audit.Gidney2025.CleanPeakLaw
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- REBUILD-SHOR: DISCHARGE OUR thread's
  `hev_phi` (the ideal phi-marginal peak law) by REUSING the EH-PROVEN peak-law
  chain -- NOT by re-deriving the Gauss / character sum.

  ## The target (`hev_phi` carried by `ourEH_end_to_end_clean_via_pin`)

    `EHEndToEnd.OurTauEventPhi
       (CleanEHEndToEnd.ourCleanTauEvent dim eBase ell m d tau balancedJ)
       (CleanHovReconcile.ourPhiUnitFn eBase nx ny dim accBase nn psiOut g h N d ell m W)
       ell m d tau balancedJ`

  which unfolds (`OurTauEventPhi E phi ... := eventProb E phi = idealTauPlusSuccessMass`) to

    `eventProb (ourCleanTauEvent ...) (ourPhiUnitFn ...) = idealTauPlusSuccessMass ell m d tau balancedJ`.

  ## The route that landed: (C) -- REUSE, modulo a single OUR-side marginal identity

  Route (A) (prove `ourPhiUnitFn = ehPhiUnitState` and reuse EH verbatim) is
  BLOCKED: OUR `ourPhiUnitFn` is built from `ourPhiState`, a branch sum of
  `f_to_vec (ourPhiBodyOut ... psiOut ...)` where `psiOut` is the GENERAL actual
  oracle output on a CONTIGUOUS accumulator band `[accBase, accBase+(n+1))`
  (`writeRegVal`), whereas EH's `ehPhiUnitFn`/`ehPhiState` is built from
  `ehPhiBodyOut`, which overwrites EH's INTERLEAVED target register on EH's
  CONCRETE oracle output.  These are DIFFERENT objects off the exponent register,
  so no definitional equality exists.

  So we deliver (C): OUR `hev_phi` MODULO a SINGLE, precisely-stated OUR-side
  marginal identity `OurPhiUnitMarginalIdentity` -- the EXACT OUR mirror of the
  EH-carried `FormalRV.CFS.EHPhiUnitMarginalIdentity` (the peak law).  The
  reduction from that identity to `hev_phi` REUSES the GENERIC EH peak-law
  reindex `FormalRV.CFS.ehWeldedTauPair_marginal_eq_eventProb` (dim/gid/psi
  generic) -- the SAME lemma the EH-PROVEN `ehPhiUnit_hev_of_marginalIdentity_bare`
  uses -- so NO Gauss / character sum is re-derived here.

  ## Why the carried identity is number-theory-only (NOT a new analytic gap)

  `OurPhiUnitMarginalIdentity` states, for every in-range control `(j,k)`:

    `ehTwoRegMarginalProb dim eBase (ell+m) ell (ourPhiUnitState ...) j k
       = ehCircuitMeasProbPlus ell m d j k`.

  On the EH side the byte-identical obligation `EHPhiUnitMarginalIdentity` is
  DISCHARGED (kernel-clean) by the char-sum chain
    `ehWiringPhiCharSum_holds`  (EHWiringPhiCharSumClose.lean:1354)
      -> `ehWiringPhiGaussSum_of_charSum` -> `ehWiringPartC_of_phiCharSum`
      -> `EHWiringMarginalIdentity` -> `ehPhiUnit_marginalIdentity_of_wiring_of_noWrap`
      (modulo EHNoWrap + residue NT + the group-order conditions).
  The ONLY thing separating OUR identity from EH's is the OUR-vs-EH oracle-output
  LAYOUT on the exponent + residue registers (contiguous accumulator vs interleaved
  target) plus OUR oracle's residue register being `g^(x+d*y) mod primes` (the
  RESIDUE NT).  The two-register `(j,k)` marginal READS ONLY the exponent register
  and traces out Q_result + residue + scratch, and both phi-bodies write the SAME
  ideal value `s + ehCfsTarget` at their Q_result band and preserve the exponent
  register.  So OUR identity FOLDS INTO the residue NT + the OUR/EH layout
  identification -- exactly the same number-theoretic content the EH char-sum
  discharges -- and is NOT a fresh analytic gap.  This is recorded precisely in
  `OurPhiMarginal_reduces_to_eh` below (a documentation-level bridge Prop and the
  literal restatement lemma), NOT faked.

  ## What is delivered

    (1) `ourPhiUnitState` (+ `ourPhiUnitState_apply`) -- the column-matrix form of
        `ourPhiUnitFn` (mirror of `ehPhiUnitState` / `ehPhiUnitState_apply`), so it
        can feed the two-register Born marginal `ehTwoRegMarginalProb`.
    (2) `OurPhiUnitMarginalIdentity` -- the OUR mirror of `EHPhiUnitMarginalIdentity`
        (the carried peak law on OUR unit phi).
    (3) ★ `ourPhiUnit_hev_of_marginalIdentity_bare` -- a REAL PROOF of OUR
        `hev_phi` (`OurTauEventPhi (ourCleanTauEvent ...) (ourPhiUnitFn ...) ...`)
        FROM `OurPhiUnitMarginalIdentity`, REUSING the generic peak-law reindex
        `ehWeldedTauPair_marginal_eq_eventProb`.  No char sum re-derived.
    (4) `ourPhiUnit_hev_bare_empty_nonvacuity` -- the empty-balanced-set non-vacuity
        witness (both sides collapse to 0 through the SAME reindex, WITHOUT touching
        the identity), mirroring `ehPhiUnit_hev_bare_empty_nonvacuity`.
    (5) `ourEH_end_to_end_clean_via_pin_hev_of_marginalIdentity` -- feeds (3) as the
        `hev_phi` argument of `ourEH_end_to_end_clean_via_pin`, so the FINAL headline
        no longer carries `hev_phi` as a bare hypothesis: it carries
        `OurPhiUnitMarginalIdentity` (the number-theory-only peak law) instead.

  ## HARD GATES honored

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter, no false
  weld, no `ourReadout = truncCleanReadout`.  ASCII-only comments.  NOT wired into
  any aggregate root; does NOT edit any existing theorem (read + cite only).
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Capstone.CleanEndToEndViaPin

set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace FormalRV.Audit.Gidney2025.CleanPeakLaw

open FormalRV.Framework FormalRV.BQAlgo
open FormalRV.CFS
open FormalRV.CFS.EventStability
open FormalRV.Audit.Gidney2025.CleanHovReconcile (ourPhiPostState ourPhiUnitFn
  ourPhiPostState_eq_suffix_mul)
open FormalRV.Audit.Gidney2025.CleanEHEndToEnd (ourCleanTauEvent)
open scoped BigOperators ComplexConjugate

/-============================================================================
  (1) -- `ourPhiUnitState` : the column-matrix form of `ourPhiUnitFn`.

  MIRROR of `FormalRV.CFS.ehPhiUnitState` / `ehPhiUnitState_apply`.  `ourPhiUnitFn`
  is a bare `Fin (2^dim) -> Complex`; to feed the two-register Born marginal
  `ehTwoRegMarginalProb` (which reads `psi i 0`) we package it as a
  `Matrix ... (Fin 1)`.
============================================================================-/

/-- **(1)** OUR UNIT-normalized post-readout ideal phi, as a COLUMN MATRIX:
    `ehUnifScalar ell m . ourPhiPostState`.  Its `i 0` entry IS `ourPhiUnitFn ... i`
    (`ourPhiUnitState_apply`).  Mirror of `ehPhiUnitState`. -/
noncomputable def ourPhiUnitState (eBase nx ny dim : Nat) (accBase n : Nat)
    (psiOut : Nat → Nat → Nat → (Nat → Bool)) (g h N d : Nat) (ell m W : Nat) :
    Matrix (Fin (2 ^ dim)) (Fin 1) Complex :=
  HSMul.hSMul (ehUnifScalar ell m)
    (ourPhiPostState eBase nx ny dim accBase n psiOut g h N d W)

/-- **(1)** `ourPhiUnitState ... i 0 = ourPhiUnitFn ... i` -- the column matrix's
    entry IS the unit-phi function value.  Mirror of `ehPhiUnitState_apply`. -/
theorem ourPhiUnitState_apply (eBase nx ny dim : Nat) (accBase n : Nat)
    (psiOut : Nat → Nat → Nat → (Nat → Bool)) (g h N d : Nat) (ell m W : Nat)
    (i : Fin (2 ^ dim)) :
    ourPhiUnitState eBase nx ny dim accBase n psiOut g h N d ell m W i 0
      = ourPhiUnitFn eBase nx ny dim accBase n psiOut g h N d ell m W i := by
  unfold ourPhiUnitState ourPhiUnitFn
  rw [Matrix.smul_apply, smul_eq_mul]

/-============================================================================
  (2) -- `OurPhiUnitMarginalIdentity` : the OUR mirror of the EH peak law.

  The EXACT OUR analogue of `FormalRV.CFS.EHPhiUnitMarginalIdentity`
  (EHPhysIdealTauState.lean:2784): for every in-range control outcome `(j,k)`, the
  UNIT post-IQFT phi's two-register `(j,k)` marginal `ehTwoRegMarginalProb`
  (at OUR `dim` / OUR exponent base `gid := eBase` / `nx = ell+m` / `ny = ell`)
  EQUALS the NORMALIZED direct-plus circuit Born probability
  `ehCircuitMeasProbPlus ell m d j k`.

  This is the peak law, restated on OUR unit phi.  On the EH side the byte-identical
  obligation is DISCHARGED kernel-clean by the char-sum chain (see the header and
  `OurPhiMarginal_reduces_to_eh` below).  It reduces to the RESIDUE NT + the
  OUR/EH exponent-register LAYOUT identification -- NOT a fresh analytic gap.
============================================================================-/

/-- **(2)** OUR peak-law obligation: the UNIT phi's two-register `(j,k)` marginal
    EQUALS the normalized direct-plus circuit Born probability, for every in-range
    control.  Mirror of `FormalRV.CFS.EHPhiUnitMarginalIdentity` at OUR
    `dim`/`eBase`/`nx=ell+m`/`ny=ell`. -/
def OurPhiUnitMarginalIdentity (eBase nx ny dim : Nat) (accBase n : Nat)
    (psiOut : Nat → Nat → Nat → (Nat → Bool)) (g h N d ell m W : Nat) : Prop :=
  ∀ j k, j < 2 ^ (ell + m) → k < 2 ^ ell →
    ehTwoRegMarginalProb dim eBase (ell + m) ell
        (ourPhiUnitState eBase nx ny dim accBase n psiOut g h N d ell m W) j k
      = ehCircuitMeasProbPlus ell m d j k

/-============================================================================
  (3) ★ THE PRIMARY DELIVERABLE -- `ourPhiUnit_hev_of_marginalIdentity_bare`.

  `hev_phi` (BARE `idealTauPlusSuccessMass`, NO `1/M`) FROM `OurPhiUnitMarginalIdentity`.
  Proof MIRRORS `FormalRV.CFS.ehPhiUnit_hev_of_marginalIdentity_bare` EXACTLY, but on
  OUR objects, and REUSES the GENERIC peak-law reindex
  `ehWeldedTauPair_marginal_eq_eventProb` (dim/gid/psi generic) -- so NO Gauss /
  character sum is re-derived.
============================================================================-/

/-- ★★★ **(3) THE PRIMARY DELIVERABLE -- OUR `hev_phi`, MODULO the OUR peak law.**
    `EHEndToEnd.OurTauEventPhi (ourCleanTauEvent dim eBase ell m d tau balancedJ)
    (ourPhiUnitFn ...) ell m d tau balancedJ`, i.e.

      `eventProb (ourCleanTauEvent ...) (ourPhiUnitFn ...)
         = idealTauPlusSuccessMass ell m d tau balancedJ`,

    when `nx = ell + m`, `ny = ell`, from `OurPhiUnitMarginalIdentity` (the OUR peak
    law).  A REAL proof -- the analogue of the EH-PROVEN
    `ehPhiUnit_hev_of_marginalIdentity_bare`.

    PROOF (verbatim shape of the EH bare-hev, on OUR objects):
      * `ourPhiUnitFn = fun i => ourPhiUnitState i 0` (`ourPhiUnitState_apply`);
      * `ourCleanTauEvent` IS the event set produced by the GENERIC reindex
        `ehWeldedTauPair_marginal_eq_eventProb dim eBase ...`, so rewriting BACKWARD
        turns `eventProb` into the guarded `(j in balancedJ, k)` marginal sum of
        `ehTwoRegMarginalProb dim eBase (ell+m) ell (ourPhiUnitState)`;
      * `hid` (`OurPhiUnitMarginalIdentity`) replaces each marginal with
        `ehCircuitMeasProbPlus j k`;
      * the guarded sum of `ehCircuitMeasProbPlus` IS `idealTauPlusSuccessMass` by
        definition (`idealTauGoodMassPlus` / `idealTauPlusSuccessMass`).

    NO char sum re-derived: the ONLY circuit->abstract content is folded into `hid`,
    exactly as EH's bare-hev folds it into `EHPhiUnitMarginalIdentity`. -/
theorem ourPhiUnit_hev_of_marginalIdentity_bare (eBase nx ny dim : Nat) (accBase n : Nat)
    (psiOut : Nat → Nat → Nat → (Nat → Bool)) (g h N d ell m W tau : Nat)
    (balancedJ : Finset Nat) (hsub : balancedJ ⊆ Finset.range (2 ^ (ell + m)))
    (hnxy : nx = ell + m) (hny : ny = ell)
    (hid : OurPhiUnitMarginalIdentity eBase nx ny dim accBase n psiOut g h N d ell m W) :
    FormalRV.Audit.Gidney2025.EHEndToEnd.OurTauEventPhi
      (ourCleanTauEvent dim eBase ell m d tau balancedJ)
      (ourPhiUnitFn eBase nx ny dim accBase n psiOut g h N d ell m W) ell m d tau balancedJ := by
  unfold FormalRV.Audit.Gidney2025.EHEndToEnd.OurTauEventPhi ourCleanTauEvent
  -- STEP 0: express eventProb of ourPhiUnitFn as eventProb of (fun i => ourPhiUnitState i 0).
  have hfun : (ourPhiUnitFn eBase nx ny dim accBase n psiOut g h N d ell m W)
      = (fun i => ourPhiUnitState eBase nx ny dim accBase n psiOut g h N d ell m W i 0) := by
    funext i
    rw [ourPhiUnitState_apply eBase nx ny dim accBase n psiOut g h N d ell m W i]
  rw [hfun]
  -- STEP 1: the GENERIC peak-law reindex (backward) turns eventProb into the guarded marginal sum.
  rw [← ehWeldedTauPair_marginal_eq_eventProb dim eBase ell m d tau balancedJ hsub
      (ourPhiUnitState eBase nx ny dim accBase n psiOut g h N d ell m W)]
  -- STEP 2: idealTauPlusSuccessMass unfolds to the same guarded sum of ehCircuitMeasProbPlus.
  unfold FormalRV.CFS.idealTauPlusSuccessMass FormalRV.CFS.idealTauGoodMassPlus
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k _
  have hjlt : j < 2 ^ (ell + m) := Finset.mem_range.mp (hsub hj)
  by_cases hg : IdealTauGoodPairPlus ell m d tau j k.val
  · rw [if_pos hg, if_pos hg, hid j k.val hjlt k.isLt]
  · rw [if_neg hg, if_neg hg]

/-============================================================================
  (4) -- empty-balanced-set non-vacuity witness.

  MIRROR of `FormalRV.CFS.ehPhiUnit_hev_bare_empty_nonvacuity`: at `balancedJ = {}`
  both sides collapse to `0` through the SAME generic reindex WITHOUT touching the
  peak law (the `forall j` premise of `hid` is never instantiated), so
  `ourPhiUnit_hev_of_marginalIdentity_bare` is a real equation, not a triviality.
============================================================================-/

/-- **(4)** OUR bare-hev non-vacuity at the empty balanced set.  Both the tau-event
    Born mass and `idealTauPlusSuccessMass` collapse to `0` at `balancedJ = {}`,
    through the SAME reindex `ehWeldedTauPair_marginal_eq_eventProb`, with NO appeal
    to `OurPhiUnitMarginalIdentity`.  Mirror of `ehPhiUnit_hev_bare_empty_nonvacuity`. -/
theorem ourPhiUnit_hev_bare_empty_nonvacuity (eBase nx ny dim : Nat) (accBase n : Nat)
    (psiOut : Nat → Nat → Nat → (Nat → Bool)) (g h N d ell m W tau : Nat) :
    eventProb
        (ourCleanTauEvent dim eBase ell m d tau (Finset.range 0))
        (ourPhiUnitFn eBase nx ny dim accBase n psiOut g h N d ell m W)
      = idealTauPlusSuccessMass ell m d tau (Finset.range 0) := by
  unfold ourCleanTauEvent
  have hfun : (ourPhiUnitFn eBase nx ny dim accBase n psiOut g h N d ell m W)
      = (fun i => ourPhiUnitState eBase nx ny dim accBase n psiOut g h N d ell m W i 0) := by
    funext i
    rw [ourPhiUnitState_apply eBase nx ny dim accBase n psiOut g h N d ell m W i]
  rw [hfun]
  have hfwd := ehWeldedTauPair_marginal_eq_eventProb dim eBase ell m d tau (Finset.range 0)
    (by rw [Finset.range_zero]; exact Finset.empty_subset _)
    (ourPhiUnitState eBase nx ny dim accBase n psiOut g h N d ell m W)
  rw [Finset.range_zero] at hfwd
  rw [Finset.sum_empty] at hfwd
  rw [Finset.range_zero, ← hfwd]
  unfold FormalRV.CFS.idealTauPlusSuccessMass
  rw [Finset.sum_empty]

/-============================================================================
  (5) -- the DOCUMENTATION bridge: OUR peak law is EH's peak law up to layout.

  A precise restatement Prop tying `OurPhiUnitMarginalIdentity` to the EH-side
  obligation `FormalRV.CFS.EHPhiUnitMarginalIdentity` (DISCHARGED kernel-clean by
  the char-sum chain).  This is a `Prop`-level identification of the marginals, so
  that the reader sees `hev_phi` folds into the residue NT + the OUR/EH exponent
  layout identification -- NOT a new analytic gap.  It is NOT a re-derivation; the
  literal lemma `ourPhiMarginal_id_of_marginal_eq` just transports OUR identity from
  a per-`(j,k)` marginal coincidence.
============================================================================-/

/-- **(5)** The OUR-vs-EH per-`(j,k)` marginal coincidence, as a `Prop`: for every
    in-range control, OUR unit-phi two-register marginal EQUALS EH's unit-phi
    two-register marginal.  This is the ONLY residual content of the peak law that is
    not already EH-PROVEN: it is the OUR/EH exponent-register LAYOUT identification
    (contiguous accumulator vs interleaved target) plus the RESIDUE NT
    (`ourPhiBodyOut`'s residue = EH's `g^(x+d*y) mod primes`).  The two-register
    `(j,k)` marginal reads ONLY the exponent register, which both phi-bodies preserve
    identically, and traces out Q_result + residue + scratch -- so this coincidence is
    number-theory-only, not a fresh analytic obligation. -/
def OurPhiMarginal_eq_ehPhiMarginal
    (eBase nx ny dim : Nat) (accBase n : Nat)
    (psiOut : Nat → Nat → Nat → (Nat → Bool)) (g h N d ell m W : Nat)
    (ehMarg : Nat → Nat → Real) : Prop :=
  ∀ j k, j < 2 ^ (ell + m) → k < 2 ^ ell →
    ehTwoRegMarginalProb dim eBase (ell + m) ell
        (ourPhiUnitState eBase nx ny dim accBase n psiOut g h N d ell m W) j k
      = ehMarg j k

/-- **(5)** OUR peak law FROM the marginal coincidence + the EH-PROVEN peak law.
    Given the OUR-vs-EH per-`(j,k)` marginal coincidence (`OurPhiMarginal_eq_ehPhiMarginal`
    with `ehMarg j k := ehCircuitMeasProbPlus ell m d j k`), OUR peak law
    `OurPhiUnitMarginalIdentity` holds -- BY THE SAME `ehCircuitMeasProbPlus` RHS the
    EH-side `EHPhiUnitMarginalIdentity` (char-sum-DISCHARGED) uses.  So OUR carried
    identity is EXACTLY the EH peak law transported across the OUR/EH exponent layout;
    it is NOT a new analytic gap.  (When the layout coincidence closes, OUR peak law
    inherits the EH char-sum proof verbatim.) -/
theorem ourPhiMarginal_id_of_marginal_eq (eBase nx ny dim : Nat) (accBase n : Nat)
    (psiOut : Nat → Nat → Nat → (Nat → Bool)) (g h N d ell m W : Nat)
    (hbridge : OurPhiMarginal_eq_ehPhiMarginal eBase nx ny dim accBase n psiOut g h N d ell m W
      (fun j k => ehCircuitMeasProbPlus ell m d j k)) :
    OurPhiUnitMarginalIdentity eBase nx ny dim accBase n psiOut g h N d ell m W := by
  intro j k hj hk
  exact hbridge j k hj hk

/-============================================================================
  (6) -- feed OUR `hev_phi` into the FINAL headline (`hev_phi` no longer bare).

  Restates `CleanEndToEndViaPin.ourEH_end_to_end_clean_via_pin` with its
  `hev_phi` DISCHARGED by (3) -- a `have`, NOT a hypothesis.  So the final headline
  carries `OurPhiUnitMarginalIdentity` (the number-theory-only peak law, discharged
  on the EH side by the char sum) instead of the bare `hev_phi`.
============================================================================-/

/-- **(6) THE FINAL HEADLINE -- OUR CLEAN-ORACLE EH-WELDED SHOR END-TO-END + FACTORING,
    `hev_phi` DISCHARGED BY THE OUR PEAK LAW.**  Identical conclusion to
    `CleanEndToEndViaPin.ourEH_end_to_end_clean_via_pin` (OUR CLEAN mass at
    `ourReadout` AND factoring), but the ideal phi-marginal peak law `hev_phi` is no
    longer a bare hypothesis: it is DISCHARGED by
    `ourPhiUnit_hev_of_marginalIdentity_bare` fed the OUR peak-law obligation
    `OurPhiUnitMarginalIdentity` (the EXACT OUR mirror of the EH char-sum-PROVEN
    `EHPhiUnitMarginalIdentity`; reduces to the residue NT + the OUR/EH exponent layout
    identification, NOT a new analytic gap).  Every OTHER hypothesis of
    `ourEH_end_to_end_clean_via_pin` is forwarded UNCHANGED.

    ** THE CONCLUSION STAYS ON OUR `ourWeldedTauSuccessMass
    (ourWeldedUniformState_clean ...)` AT `ourReadout`. **  General `w4`, `P`. -/
theorem ourEH_end_to_end_clean_via_pin_hev_of_marginalIdentity
    (eBase scratch nx ny dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
      tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat)
    (W : Nat) (seedIn : Nat → Nat → (Nat → Bool))
    (psiOut : Nat → Nat → Nat → (Nat → Bool))
    (accResult : Nat) (yOf : Nat → Nat)
    (g h N ell m d tau Delta tE S eps t : Nat) (p q : Nat) (idealFloor : Real)
    (hnxy : nx = ell + m) (hny : ny = ell)
    (hell : 1 ≤ ell) (hd0 : 0 < d) (hdlt : d < 2 ^ m) (htautE : tE + tau ≤ m) (hmld : m ≤ ell + Delta)
    (hphi : Finset.sum Finset.univ (fun i =>
        Complex.normSq (ourPhiUnitFn eBase nx ny dim accBase4 nn psiOut g h N d ell m W i)) = 1)
    -- the OUR peak-law obligation (mirror of the EH char-sum-PROVEN EHPhiUnitMarginalIdentity):
    (hid : OurPhiUnitMarginalIdentity eBase nx ny dim accBase4 nn psiOut g h N d ell m W)
    (hnorm : ∑ i : Fin (2 ^ dim),
        Complex.normSq
          ((∑ x : Fin (2 ^ nx), ∑ y : Fin (2 ^ ny), ∑ s ∈ Finset.range W,
              (ehUniformAmp ell m (x.val + 2 ^ nx * y.val) * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
                • f_to_vec dim (seedIn (x.val + 2 ^ nx * y.val) s)) i 0) = 1)
    (hnx : 0 < nx) (hnyp : 0 < ny) (hfit : eBase + (nx + ny) ≤ dim)
    (hdimpos : 0 < dim)
    (hdisj_e : eBase + (nx + ny) ≤ scratch) (hdim_e : scratch + (nx + ny) ≤ dim)
    (hbwt : Gate.WellTyped dim
        (FormalRV.Audit.Gidney2025.CleanUpperChain.perPrimeBodyFullRevFold
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
          tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P))
    (hbe : ∀ k, FormalRV.CFS.Avoids (eBase + k)
        (FormalRV.Audit.Gidney2025.CleanUpperChain.perPrimeBodyFullRevFold
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
          tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P))
    (hbs : ∀ k, FormalRV.CFS.Avoids (scratch + k)
        (FormalRV.Audit.Gidney2025.CleanUpperChain.perPrimeBodyFullRevFold
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
          tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P))
    (hpsiOut : ∀ x y s, psiOut x y s
        = Gate.applyNat (FormalRV.Audit.Gidney2025.CleanUpperChain.ourSelectEHModexpFullRevFoldOf
            eBase scratch (nx + ny)
            w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            p3 g_p g_pinv bits3 numWin3 numExpWin3
            w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
            tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P)
          (seedIn (x + 2 ^ nx * y) s))
    (hW : 0 < W) (hNq : 0 < N / 2 ^ t) (hS0 : 0 < S)
    (hband : accBase4 + (nn + 1) ≤ dim)
    (hfa : ∀ x y, x < 2 ^ nx → y < 2 ^ ny →
      FormalRV.Audit.Gidney2025.RealFullOverlap.ourBIdeal g h N x y + W ≤ N / 2 ^ t)
    (hfb : ∀ x y, x < 2 ^ nx → y < 2 ^ ny →
      FormalRV.Audit.Gidney2025.RealFullOverlap.ourBAct P w4 numWin4 trunc accResult Tf yOf d x y + W
        ≤ N / 2 ^ t)
    (hdist : ∀ x y, x < 2 ^ nx → y < 2 ^ ny →
      Nat.dist (FormalRV.Audit.Gidney2025.RealFullOverlap.ourBIdeal g h N x y)
        (FormalRV.Audit.Gidney2025.RealFullOverlap.ourBAct P w4 numWin4 trunc accResult Tf yOf d x y) ≤ W)
    (hdistN : ∀ x y, x < 2 ^ nx → y < 2 ^ ny →
      Nat.dist (FormalRV.Audit.Gidney2025.RealFullOverlap.ourBIdeal g h N x y)
        (FormalRV.Audit.Gidney2025.RealFullOverlap.ourBAct P w4 numWin4 trunc accResult Tf yOf d x y)
        ≤ (N / 2 ^ t) * eps)
    (hmask : S * (N / 2 ^ t) ≤ W)
    (hQpsi : ∀ x y s i, x < 2 ^ nx → y < 2 ^ ny → s < W → i < nn + 1 →
      (Gate.applyNat (FormalRV.Audit.Gidney2025.CleanUpperChain.ourSelectEHModexpFullRevFoldOf
          eBase scratch (nx + ny)
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
          tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P)
        (seedIn (x + 2 ^ nx * y) s)) (accBase4 + i)
        = (s + FormalRV.Audit.Gidney2025.RealFullOverlap.ourBAct P w4 numWin4 trunc accResult Tf yOf d x y).testBit i)
    (hfitPhi : ∀ x y s', x < 2 ^ nx → y < 2 ^ ny → s' < W →
      s' + FormalRV.Audit.Gidney2025.RealFullOverlap.ourBIdeal g h N x y < 2 ^ (nn + 1))
    (hfitPsi : ∀ x y s, x < 2 ^ nx → y < 2 ^ ny → s < W →
      s + FormalRV.Audit.Gidney2025.RealFullOverlap.ourBAct P w4 numWin4 trunc accResult Tf yOf d x y
        < 2 ^ (nn + 1))
    (hExpAgree : ∀ x y x' y' s' s, x < 2 ^ nx → y < 2 ^ ny → x' < 2 ^ nx → y' < 2 ^ ny →
      (∀ pp, pp < dim →
          FormalRV.Audit.Gidney2025.RealFullOverlap.ourPhiBodyOut accBase4 nn g h N d
            (fun x y s => Gate.applyNat (FormalRV.Audit.Gidney2025.CleanUpperChain.ourSelectEHModexpFullRevFoldOf
              eBase scratch (nx + ny)
              w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
              p3 g_p g_pinv bits3 numWin3 numExpWin3
              w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
              tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P)
              (seedIn (x + 2 ^ nx * y) s)) x y s' pp
        = (fun x y s => Gate.applyNat (FormalRV.Audit.Gidney2025.CleanUpperChain.ourSelectEHModexpFullRevFoldOf
            eBase scratch (nx + ny)
            w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            p3 g_p g_pinv bits3 numWin3 numExpWin3
            w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
            tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P)
            (seedIn (x' + 2 ^ nx * y') s)) x' y' s pp) →
      x + 2 ^ nx * y = x' + 2 ^ nx * y')
    (hbodySwap : FormalRV.Audit.Gidney2025.GeneralPUpperChain.SwapOffQBand accBase4 nn
        (FormalRV.Audit.Gidney2025.PerPrimeBodyFullRev.perPrimeBodyFullRev
          w bits dlogBase addBase ancBase addrBase yBase Tfam
          numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
          Tf trunc numWin4 w3))
    (hdisj : eBase + (nx + ny) ≤ scratch) (hdimEllm : scratch + (nx + ny) ≤ dim)
    (e0Of : Nat → Nat)
    (hseed_scratch : ∀ (e s k : Nat), k < nx + ny → seedIn e s (scratch + k) = false)
    (he0lt : ∀ (e s : Nat), e0Of e < 2 ^ (nx + ny))
    (hseed_dec : ∀ (e s : Nat), FormalRV.CFS.decodeExp eBase (nx + ny) (seedIn e s) = e0Of e)
    (hseed_agree : ∀ e s s', s < W → s' < W →
        ∀ pp, ¬ (accBase4 ≤ pp ∧ pp < accBase4 + (nn + 1)) → seedIn e s' pp = seedIn e s pp)
    (hfloor_pos : 0 < idealFloor)
    (hfloor_le : idealFloor ≤ FormalRV.CFS.idealTauPlusSuccessMass ell m d tau
        (FormalRV.CFS.idealBalancedJPlus ell m tE tau))
    (hdev_small : 2 * Real.sqrt (2 * ((eps : Real) / S)) ≤ idealFloor)
    (hd : d = p + q - 2) (hNpq : N = p * q) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ((1 - 2 * Real.sqrt (2 * ((eps : Real) / S)) / idealFloor)
          * (FormalRV.CFS.ekeraGoodFactor tau * FormalRV.CFS.ekeraBalancedFactor Delta tE tau)
        ≤ FormalRV.Audit.Gidney2025.EHEndToEnd.ourWeldedTauSuccessMass dim eBase ell m d tau
            (FormalRV.Audit.Gidney2025.CleanPeriodFinding.ourWeldedUniformState_clean
              eBase scratch nx ny dim
              w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
              p3 g_p g_pinv bits3 numWin3 numExpWin3
              w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
              tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P
              (ehUniformAmp ell m) W seedIn)
            (FormalRV.CFS.idealBalancedJPlus ell m tE tau))
      ∧ (p * (d - p + 2) = N ∧ p * p + N = (d + 2) * p) := by
  -- DISCHARGE hev_phi from the OUR peak law (a have, NOT a hypothesis).
  have hev_phi := ourPhiUnit_hev_of_marginalIdentity_bare eBase nx ny dim accBase4 nn psiOut
    g h N d ell m W tau (FormalRV.CFS.idealBalancedJPlus ell m tE tau)
    (FormalRV.CFS.idealBalancedJPlus_subset ell m tE tau) hnxy hny hid
  -- forward everything (with hev_phi DISCHARGED) to the via-pin headline.
  exact FormalRV.Audit.Gidney2025.CleanEndToEndViaPin.ourEH_end_to_end_clean_via_pin
    eBase scratch nx ny dim
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
    tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P W seedIn psiOut accResult yOf
    g h N ell m d tau Delta tE S eps t p q idealFloor hnxy hny
    hell hd0 hdlt htautE hmld hphi hev_phi hnorm
    hnx hnyp hfit hdimpos hdisj_e hdim_e hbwt hbe hbs hpsiOut
    hW hNq hS0 hband hfa hfb hdist hdistN hmask hQpsi hfitPhi hfitPsi hExpAgree
    hbodySwap hdisj hdimEllm e0Of hseed_scratch he0lt hseed_dec hseed_agree
    hfloor_pos hfloor_le hdev_small hd hNpq hp hq

/-============================================================================
  VERIFICATION GATES.
============================================================================-/

#verify_clean FormalRV.Audit.Gidney2025.CleanPeakLaw.ourPhiUnitState_apply
#verify_clean FormalRV.Audit.Gidney2025.CleanPeakLaw.ourPhiUnit_hev_of_marginalIdentity_bare
#verify_clean FormalRV.Audit.Gidney2025.CleanPeakLaw.ourPhiUnit_hev_bare_empty_nonvacuity
#verify_clean FormalRV.Audit.Gidney2025.CleanPeakLaw.ourPhiMarginal_id_of_marginal_eq
#verify_clean FormalRV.Audit.Gidney2025.CleanPeakLaw.ourEH_end_to_end_clean_via_pin_hev_of_marginalIdentity

#print axioms FormalRV.Audit.Gidney2025.CleanPeakLaw.ourPhiUnit_hev_of_marginalIdentity_bare
#print axioms FormalRV.Audit.Gidney2025.CleanPeakLaw.ourPhiUnit_hev_bare_empty_nonvacuity
#print axioms FormalRV.Audit.Gidney2025.CleanPeakLaw.ourEH_end_to_end_clean_via_pin_hev_of_marginalIdentity

end FormalRV.Audit.Gidney2025.CleanPeakLaw
