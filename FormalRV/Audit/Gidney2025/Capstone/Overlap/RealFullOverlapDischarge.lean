/-
  FormalRV.Audit.Gidney2025.RealFullOverlapDischarge
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- REBUILD-SHOR STEP 4 (THE PIN), DISCHARGE.

  This file DISCHARGES the named obligation `RealFullOverlap.RealFullOverlapPin`
  (the f_to_vec Born-overlap marginalization on OUR ACTUAL circuit states) down to a
  SINGLE named per-branch-pair seed-swap residual, by MIRRORING the PROVEN EH thread
  `FormalRV.CFS.ehRealFullOverlap_eq_fullSeedOverlap`
  (EHPhysIdealTauState.lean:1545) and its marginalization core
  `FormalRV.CFS.ehRealFullOverlap_eq_XY` (EHPhysIdealTauState.lean:1304).

  ## What maps to what (the factorization)

  The EH marginalization `ehRealFullOverlap_eq_XY` proves, per exponent branch pair,
  the per-branch-pair f_to_vec inner product factorizes:

      sum_i conj(ehPhiVec x y s') * ehPsiVec x' y' s
        = conj(ehAmp)*ehAmp * [ (x+2^nx*y = x'+2^nx*y') /\ (s'+bIdeal = s+bAct) ]

  via (all in namespace `FormalRV.CFS`, REUSED UNCHANGED here):
    * `inner_triple_expand`            -- the 6-fold branch expansion (GENERIC);
    * `fToVec_overlap_indicator`       -- basis orthonormality: overlap = agreement 0/1;
    * `funbool_to_nat_eq_iff_agree`    -- 0/1 agreement <-> pointwise agreement;
    * `ehAmp_conj_mul`                 -- conj(ehAmp)*ehAmp = 1/W;
    * `seed_agreement_count`           -- double-seed window count = W - dist;
    * `masked_amplitude_identity_dist` -- RHS reduces per branch to (W-dist)/W;
    * the exponent-diagonal collapse   -- only (x',y')=(x,y) survives (GENERIC).

  The ONE circuit-specific piece EH uses is `ehBranchPairOverlap_indicator`
  (EHPhysIdealTauState.lean:1015): the equivalence

      (phi and psi funbools fully agree)  <->  (exp-agree /\ Q_result-target-agree).

  We factor THAT out as an EXPLICIT per-branch-pair indicator hypothesis
  `hbranch` for OUR circuit, prove the ENTIRE generic marginalization
  (`ourRealFullOverlap_eq_XY_of_branch`) around it -- an exact mirror of the EH body
  -- and then DISCHARGE `hbranch` from OUR PROVEN inputs:

    * FORWARD-Q_result / on-band: OUR STEP-A `ourPhiBodyOut_qresult_val`
      (phi's Q_result = s' + ourBIdeal) + OUR STEP-4
      `ourSelectEHModexpRevOf_seed_readout_general` (psi's Q_result = s + ourBAct),
      PINNED AT `ourReadout` (NEVER `truncCleanReadout`);
    * off-band: OUR STEP-A `ourPhiBodyOut_agrees_off_qresult` (phi = psi off the
      Q_result band) + the seed-swap `psiOut x y s' = psiOut x y s` off the band.

  ## HONEST STATUS (the honest-stop)

  What is PROVEN kernel-clean here:
    (1) `ourRealFullOverlap_eq_XY_of_branch` -- the FULL generic marginalization on
        OUR ACTUAL states, reducing the pin to the per-branch-pair indicator
        `hbranch`; this is the exact mirror of `ehRealFullOverlap_eq_XY`, all the
        f_to_vec / orthonormality / seed-count plumbing REUSED UNCHANGED;
    (2) `ourFullSeedOverlapXY_eq_fullSeedOverlap` -- the product reindex (mirror of
        `ehFullSeedOverlapXY_eq_fullSeedOverlap`), UNCONDITIONAL;
    (3) `our_realFullOverlap_pin_of_branch` -- the pin `RealFullOverlapPin` FROM
        the branch indicator (compose (1)+(2));
    (4) `ourBranchPairOverlap_indicator_of_swap` -- the OUR per-branch-pair indicator
        `hbranch` itself, PROVEN from OUR STEP-A + STEP-4 Q_result readout + the
        single seed-swap-off-band premise, PINNED at `ourReadout`.

  The ONE genuine residual (FLAGGED, not faked): the OUR full-oracle seed-swap
  OFF the Q_result band -- `OurPsiSeedSwapOffQBand` (analogue of EH's PROVEN
  `ehPsiOut_seed_swap_off_target`).  OUR STEP-3
  (`ResidueSeedIndep.ourLoop4_output_seed_decomp`) proves EXACTLY this
  seed-independence for the loop4 STAGE `rowLoop4ContigRev` (the only stage that
  touches Q_result); lifting it through the prefix stages (loop1/2/3 +
  copyResidueUp) and the SELECT multiplexer to the full oracle output funbool at an
  arbitrary off-band wire `p` is the frame-chain that STEP-3's own docstring
  (ResidueSeedIndep.lean:63-79) flags as orthogonal-and-not-yet-built.  We carry
  it as ONE named Prop and consume it; NO false weld is used.

  Together (1)-(4): `RealFullOverlapPin` is PROVEN for the concrete oracle
  `psiOut` MODULO the single seed-swap-off-band premise `OurPsiSeedSwapOffQBand`
  and the Q_result-readout bundle -- exactly the paper's own deferral shape.

  PIN CONFIRMATION: the pin lands at `ourBAct = accResult + ourReadout`, NEVER at
  `truncCleanReadout`.  `w4` is GENERAL throughout (never fixed to 1).

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.
  ASCII-only comments.  NOT wired into any aggregate root; does NOT edit any
  existing theorem.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Capstone.Overlap.RealFullOverlap
import FormalRV.Audit.Gidney2025.Modexp.Select.ResidueSeedIndep
import FormalRV.Audit.Gidney2025.Modexp.Select.SelectEHModexpRev

set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace FormalRV.Audit.Gidney2025.RealFullOverlapDischarge

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.CFS.EHCfsTarget (ehCfsTarget)
open FormalRV.CFS
open FormalRV.Audit.Gidney2025.RealFullOverlap
open FormalRV.Audit.Gidney2025.SelectEHModexp (ourReadout)
open scoped BigOperators ComplexConjugate

/-============================================================================
  PART 1 -- THE GENERIC MARGINALIZATION ON OUR STATES, MODULO THE PER-BRANCH-PAIR
  INDICATOR `hbranch`.

  This is the EXACT mirror of `FormalRV.CFS.ehRealFullOverlap_eq_XY`
  (EHPhysIdealTauState.lean:1304), with the ONE circuit-specific step
  (`ehBranchPairOverlap_indicator`) abstracted out as the hypothesis `hbranch`.
  Everything else -- the 6-fold branch expansion (`inner_triple_expand`), the
  amplitude weight (`ehAmp_conj_mul`), the f_to_vec basis orthonormality
  (`fToVec_overlap_indicator` / `funbool_to_nat_eq_iff_agree`), the exponent-diagonal
  collapse, the seed-agreement count (`seed_agreement_count`) and the RHS window
  reduction (`masked_amplitude_identity_dist`) -- is GENERIC and REUSED UNCHANGED.
============================================================================-/

/-- **The OUR product-indexed abstract seed-swept window overlap** over the `(x,y)`
    branch grid, target space `N/2^t`.  Mirror of `FormalRV.CFS.ehFullSeedOverlapXY`,
    with the OUR bases `ourBIdeal` / `ourBAct` (pinned at `ourReadout`). -/
noncomputable def ourFullSeedOverlapXY
    (Pcount w4 numWin4 trunc accResult : Nat) (Tf : Nat → Nat → Nat) (yOf : Nat → Nat)
    (g h N d t nx ny W : Nat) : Complex :=
  Finset.sum Finset.univ (fun x : Fin (2 ^ nx) => Finset.sum Finset.univ (fun y : Fin (2 ^ ny) =>
    Finset.sum Finset.univ (fun p2 : Fin (N / 2 ^ t) =>
      conj (maskedIdeal (N / 2 ^ t) (ourBIdeal g h N x.val y.val) W p2)
        * maskedIdeal (N / 2 ^ t)
            (ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x.val y.val) W p2)))

/-- **The OUR per-branch-pair f_to_vec overlap indicator** (the ONE circuit-specific
    step, abstracted).  For a branch pair `(x,y,x',y')` and seeds `(s',s)`, the full
    funbool agreement of OUR mirror-phi state `ourPhiBodyOut ... x y s'` with OUR
    ACTUAL oracle output `psiOut x' y' s` (over `[0,dim)`) is EQUIVALENT to the
    conjunction `(x+2^nx*y = x'+2^nx*y') /\ (s'+ourBIdeal = s+ourBAct)`.  This is the
    OUR analogue of `FormalRV.CFS.ehBranchPairOverlap_indicator`, PINNED at `ourBAct`
    (i.e. `accResult + ourReadout`), NEVER `truncCleanReadout`. -/
def OurBranchPairIndicator
    (dim : Nat) (accBase n : Nat) (psiOut : Nat → Nat → Nat → (Nat → Bool))
    (Pcount w4 numWin4 trunc accResult : Nat) (Tf : Nat → Nat → Nat) (yOf : Nat → Nat)
    (g h N d nx ny W : Nat) : Prop :=
  ∀ (x y x' y' s' s : Nat), x < 2 ^ nx → y < 2 ^ ny → x' < 2 ^ nx → y' < 2 ^ ny →
    s' < W → s < W →
    ((∀ p, p < dim →
        ourPhiBodyOut accBase n g h N d psiOut x y s' p = psiOut x' y' s p)
      ↔ (x + 2 ^ nx * y = x' + 2 ^ nx * y' ∧
          s' + ourBIdeal g h N x y
            = s + ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x' y'))

/-- **[PART 1] -- THE GENERIC MARGINALIZATION on OUR states, product-indexed form,
    MODULO the per-branch-pair indicator.**  The genuine f_to_vec overlap of OUR
    seed-swept mirror-phi states with OUR ACTUAL oracle output equals the OUR
    product-indexed abstract seed-swept window overlap `ourFullSeedOverlapXY`.
    This is the EXACT mirror of `FormalRV.CFS.ehRealFullOverlap_eq_XY` -- the whole
    f_to_vec / orthonormality / seed-count body is REUSED UNCHANGED; the only
    circuit-specific step (`ehBranchPairOverlap_indicator`) is supplied as `hbranch`.
    PIN: the RHS uses `ourBAct = accResult + ourReadout`, NEVER `truncCleanReadout`. -/
theorem ourRealFullOverlap_eq_XY_of_branch
    (dim : Nat) (accBase n : Nat) (psiOut : Nat → Nat → Nat → (Nat → Bool))
    (Pcount w4 numWin4 trunc accResult : Nat) (Tf : Nat → Nat → Nat) (yOf : Nat → Nat)
    (g h N d t nx ny W : Nat) (hW : 0 < W)
    (hfa : ∀ x y, x < 2 ^ nx → y < 2 ^ ny → ourBIdeal g h N x y + W ≤ N / 2 ^ t)
    (hfb : ∀ x y, x < 2 ^ nx → y < 2 ^ ny →
      ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y + W ≤ N / 2 ^ t)
    (hdist : ∀ x y, x < 2 ^ nx → y < 2 ^ ny →
      Nat.dist (ourBIdeal g h N x y) (ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y) ≤ W)
    (hbranch : OurBranchPairIndicator dim accBase n psiOut Pcount w4 numWin4 trunc accResult
        Tf yOf g h N d nx ny W) :
    Finset.sum Finset.univ (fun i : Fin (2 ^ dim) =>
        conj ((Finset.sum Finset.univ (fun x : Fin (2 ^ nx) =>
            Finset.sum Finset.univ (fun y : Fin (2 ^ ny) =>
              Finset.sum (Finset.range W) (fun s' =>
                HSMul.hSMul (ehAmp W)
                  (f_to_vec dim (ourPhiBodyOut accBase n g h N d psiOut x.val y.val s')))))) i 0)
          * (Finset.sum Finset.univ (fun x' : Fin (2 ^ nx) =>
            Finset.sum Finset.univ (fun y' : Fin (2 ^ ny) =>
              Finset.sum (Finset.range W) (fun s =>
                HSMul.hSMul (ehAmp W)
                  (f_to_vec dim (psiOut x'.val y'.val s))))) i 0))
      = ourFullSeedOverlapXY Pcount w4 numWin4 trunc accResult Tf yOf g h N d t nx ny W := by
  -- STEP 1: expand the overlap into the 6-fold branch sum (GENERIC, `inner_triple_expand`).
  rw [inner_triple_expand
    (fun x y s' => HSMul.hSMul (ehAmp W)
      (f_to_vec dim (ourPhiBodyOut accBase n g h N d psiOut x y s')))
    (fun x' y' s => HSMul.hSMul (ehAmp W) (f_to_vec dim (psiOut x' y' s)))]
  -- per-branch-pair inner product = conj(ehAmp)*ehAmp * [e=e' /\ target-agree], via
  -- fToVec_overlap_indicator + funbool_to_nat_eq_iff_agree + hbranch (the indicator).
  have hpair : ∀ (x y x' y' s' s : Nat), x < 2 ^ nx → y < 2 ^ ny → x' < 2 ^ nx → y' < 2 ^ ny →
      s' < W → s < W →
      (Finset.sum Finset.univ (fun i : Fin (2 ^ dim) =>
          conj ((HSMul.hSMul (ehAmp W)
              (f_to_vec dim (ourPhiBodyOut accBase n g h N d psiOut x y s'))) i 0)
            * (HSMul.hSMul (ehAmp W) (f_to_vec dim (psiOut x' y' s))) i 0))
        = conj (ehAmp W) * ehAmp W
          * (if x + 2 ^ nx * y = x' + 2 ^ nx * y' ∧
                s' + ourBIdeal g h N x y
                  = s + ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x' y'
              then (1 : Complex) else 0) := by
    intro x y x' y' s' s hx hy hx' hy' hs' hs
    unfold OurBranchPairIndicator at hbranch
    have hfactor : ∀ i : Fin (2 ^ dim),
        conj ((HSMul.hSMul (ehAmp W)
            (f_to_vec dim (ourPhiBodyOut accBase n g h N d psiOut x y s'))) i 0)
          * (HSMul.hSMul (ehAmp W) (f_to_vec dim (psiOut x' y' s))) i 0
        = conj (ehAmp W) * ehAmp W
          * (conj (f_to_vec dim (ourPhiBodyOut accBase n g h N d psiOut x y s') i 0)
            * f_to_vec dim (psiOut x' y' s) i 0) := by
      intro i
      rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]
      ring
    rw [Finset.sum_congr rfl (fun i _ => hfactor i), ← Finset.mul_sum]
    rw [fToVec_overlap_indicator dim
      (ourPhiBodyOut accBase n g h N d psiOut x y s') (psiOut x' y' s)]
    congr 1
    rw [if_congr (funbool_to_nat_eq_iff_agree dim
        (ourPhiBodyOut accBase n g h N d psiOut x y s') (psiOut x' y' s)) rfl rfl]
    have hb := hbranch x y x' y' s' s hx hy hx' hy' hs' hs
    exact if_congr hb rfl rfl
  -- common per-branch value: 1/W factoring identity.
  have hcommon : ∀ (x y : Nat), x < 2 ^ nx → y < 2 ^ ny →
      ((W - Nat.dist (ourBIdeal g h N x y)
          (ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y) : Nat) : Complex) / W
        = ((1 : Complex) / (W : Complex))
          * ((W - Nat.dist (ourBIdeal g h N x y)
              (ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y) : Nat) : Complex) := by
    intro x y _ _; rw [one_div, inv_mul_eq_div, div_eq_div_iff]; ring
    · exact_mod_cast (ne_of_gt hW)
    · exact_mod_cast (ne_of_gt hW)
  -- RHS reduces per branch via masked_amplitude_identity_dist (GENERIC).
  have hRHS : ourFullSeedOverlapXY Pcount w4 numWin4 trunc accResult Tf yOf g h N d t nx ny W
      = Finset.sum Finset.univ (fun x : Fin (2 ^ nx) => Finset.sum Finset.univ (fun y : Fin (2 ^ ny) =>
          ((W - Nat.dist (ourBIdeal g h N x.val y.val)
            (ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x.val y.val) : Nat) : Complex) / W)) := by
    unfold ourFullSeedOverlapXY
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    exact masked_amplitude_identity_dist (ourBIdeal g h N x.val y.val)
      (ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x.val y.val) W hW
      (hdist x.val y.val x.isLt y.isLt) (hfa x.val y.val x.isLt y.isLt)
      (hfb x.val y.val x.isLt y.isLt)
  rw [hRHS]
  -- apply hpair, then reorder / collapse the exponent-diagonal (GENERIC, mirror of EH).
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ =>
        Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun y' _ =>
          Finset.sum_congr rfl (fun s' hs' => Finset.sum_congr rfl (fun s hs =>
            hpair x.val y.val x'.val y'.val s' s x.isLt y.isLt x'.isLt y'.isLt
              (Finset.mem_range.mp hs') (Finset.mem_range.mp hs)))))))]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  rw [hcommon x.val y.val x.isLt y.isLt]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y]
    · rw [ehAmp_conj_mul W hW]
      have hfactorW : (Finset.sum (Finset.range W) (fun s' => Finset.sum (Finset.range W) (fun s =>
            (1 : Complex) / W *
              (if x.val + 2 ^ nx * y.val = x.val + 2 ^ nx * y.val ∧
                  s' + ourBIdeal g h N x.val y.val
                    = s + ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x.val y.val
                then (1 : Complex) else 0))))
          = ((1 : Complex) / W) * (Finset.sum (Finset.range W) (fun s' =>
              Finset.sum (Finset.range W) (fun s =>
                (if x.val + 2 ^ nx * y.val = x.val + 2 ^ nx * y.val ∧
                    s' + ourBIdeal g h N x.val y.val
                      = s + ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x.val y.val
                  then (1 : Complex) else 0)))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro s' _
        rw [Finset.mul_sum]
      rw [hfactorW]
      congr 1
      have hdrop : (Finset.sum (Finset.range W) (fun s' => Finset.sum (Finset.range W) (fun s =>
            (if x.val + 2 ^ nx * y.val = x.val + 2 ^ nx * y.val ∧
                s' + ourBIdeal g h N x.val y.val
                  = s + ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x.val y.val
              then (1 : Complex) else 0))))
          = (Finset.sum (Finset.range W) (fun s' => Finset.sum (Finset.range W) (fun s =>
              (if s' + ourBIdeal g h N x.val y.val
                  = s + ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x.val y.val
                then (1 : Complex) else 0)))) := by
        apply Finset.sum_congr rfl; intro s' _
        apply Finset.sum_congr rfl; intro s _
        exact if_congr (by tauto) rfl rfl
      rw [hdrop]
      have hnatcast : (Finset.sum (Finset.range W) (fun s' => Finset.sum (Finset.range W) (fun s =>
            (if s' + ourBIdeal g h N x.val y.val
                = s + ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x.val y.val
              then (1 : Complex) else 0))))
          = ((Finset.sum (Finset.range W) (fun s' => Finset.sum (Finset.range W) (fun s =>
              (if s' + ourBIdeal g h N x.val y.val
                  = s + ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x.val y.val
                then (1 : Nat) else 0))) : Nat) : Complex) := by
        rw [Nat.cast_sum]
        apply Finset.sum_congr rfl; intro s' _
        rw [Nat.cast_sum]
        apply Finset.sum_congr rfl; intro s _
        rw [apply_ite (Nat.cast : Nat → Complex), Nat.cast_one, Nat.cast_zero]
      rw [hnatcast,
        seed_agreement_count (ourBIdeal g h N x.val y.val)
          (ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x.val y.val) W
          (hdist x.val y.val x.isLt y.isLt)]
    · intro y' _ hy'ne
      apply Finset.sum_eq_zero; intro s' _
      apply Finset.sum_eq_zero; intro s _
      have hneg : ¬ (x.val + 2 ^ nx * y.val = x.val + 2 ^ nx * y'.val ∧
          s' + ourBIdeal g h N x.val y.val
            = s + ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x.val y'.val) := by
        intro hcond
        exact hy'ne (Fin.ext (by
          have h1 := hcond.1
          have h2 : (2 : Nat) ^ nx * y.val = 2 ^ nx * y'.val := by omega
          exact (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos nx) h2).symm))
      rw [if_neg hneg, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ y) hmem
  · intro x' _ hx'ne
    apply Finset.sum_eq_zero; intro y' _
    apply Finset.sum_eq_zero; intro s' _
    apply Finset.sum_eq_zero; intro s _
    have hneg : ¬ (x.val + 2 ^ nx * y.val = x'.val + 2 ^ nx * y'.val ∧
        s' + ourBIdeal g h N x.val y.val
          = s + ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x'.val y'.val) := by
      intro hcond
      have h1 := hcond.1
      have hxeq : x.val = x'.val := by
        have hmod : (x.val + 2 ^ nx * y.val) % 2 ^ nx = (x'.val + 2 ^ nx * y'.val) % 2 ^ nx := by rw [h1]
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt x'.isLt] at hmod
        exact hmod
      exact hx'ne (Fin.ext hxeq.symm)
    rw [if_neg hneg, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ x) hmem

/-============================================================================
  PART 2 -- THE PRODUCT REINDEX (abstract -> abstract), UNCONDITIONAL.

  Reindex the `Fin(2^nx) x Fin(2^ny)` product grid to `Fin(2^nx*2^ny)` via
  `(x,y) |-> x + 2^nx*y`.  EXACT mirror of `FormalRV.CFS.ehFullSeedOverlapXY_eq_fullSeedOverlap`
  with the OUR bases.  This turns `ourFullSeedOverlapXY` into the abstract endpoint
  `ourFullSeedOverlap` (= `ehFullSeedOverlap` at the OUR bases).
============================================================================-/

/-- **[PART 2] -- the OUR product reindex.**  `ourFullSeedOverlapXY` equals the abstract
    single-index endpoint `ourFullSeedOverlap` (i.e. `ehFullSeedOverlap (N/2^t) (2^nx*2^ny)
    ourBIdeal ourBAct W`).  Mirror of `ehFullSeedOverlapXY_eq_fullSeedOverlap`, at bAct :=
    `ourReadout`.  Pure abstract-to-abstract reindex (`Finset.sum_nbij'`). -/
theorem ourFullSeedOverlapXY_eq_fullSeedOverlap
    (Pcount w4 numWin4 trunc accResult : Nat) (Tf : Nat → Nat → Nat) (yOf : Nat → Nat)
    (g h N d t nx ny W : Nat) :
    ourFullSeedOverlapXY Pcount w4 numWin4 trunc accResult Tf yOf g h N d t nx ny W
      = ourFullSeedOverlap Pcount w4 numWin4 trunc accResult Tf yOf g h N d t nx ny W := by
  unfold ourFullSeedOverlapXY ourFullSeedOverlap ehFullSeedOverlap
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type (f := fun q : Prod (Fin (2 ^ nx)) (Fin (2 ^ ny)) =>
    Finset.sum Finset.univ (fun p2 : Fin (N / 2 ^ t) =>
      conj (maskedIdeal (N / 2 ^ t) (ourBIdeal g h N q.1.val q.2.val) W p2)
        * maskedIdeal (N / 2 ^ t)
            (ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d q.1.val q.2.val) W p2)) |>.symm]
  refine (Finset.sum_nbij'
    (i := fun q : Prod (Fin (2 ^ nx)) (Fin (2 ^ ny)) =>
      (Fin.mk (q.1.val + 2 ^ nx * q.2.val) (by
        have hy1 : 1 + q.2.val ≤ 2 ^ ny := by have := q.2.isLt; omega
        calc q.1.val + 2 ^ nx * q.2.val < 2 ^ nx + 2 ^ nx * q.2.val := by have := q.1.isLt; omega
          _ = 2 ^ nx * (1 + q.2.val) := by ring
          _ ≤ 2 ^ nx * 2 ^ ny := by gcongr) : Fin (2 ^ nx * 2 ^ ny)))
    (j := fun e : Fin (2 ^ nx * 2 ^ ny) =>
      (Prod.mk (Fin.mk (e.val % 2 ^ nx) (Nat.mod_lt _ (Nat.two_pow_pos nx)))
        (Fin.mk (e.val / 2 ^ nx) (Nat.div_lt_of_lt_mul e.isLt))))
    (fun q _ => Finset.mem_univ _) (fun e _ => Finset.mem_univ _)
    (fun q _ => by
      apply Prod.ext
      · apply Fin.ext; dsimp only; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt q.1.isLt]
      · apply Fin.ext; dsimp only
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos nx), Nat.div_eq_of_lt q.1.isLt, Nat.zero_add])
    (fun e _ => by apply Fin.ext; dsimp only; rw [Nat.add_comm, Nat.div_add_mod])
    (fun q _ => by
      dsimp only
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt q.1.isLt,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos nx), Nat.div_eq_of_lt q.1.isLt, Nat.zero_add]))

/-============================================================================
  PART 3 -- THE PIN `RealFullOverlapPin` FROM THE BRANCH INDICATOR.

  Compose PART 1 (the marginalization to `ourFullSeedOverlapXY`) with PART 2 (the
  reindex to `ourFullSeedOverlap`).  The result is EXACTLY `RealFullOverlapPin`.
============================================================================-/

/-- **[PART 3] -- `RealFullOverlapPin` FROM the branch indicator.**  Given OUR
    per-branch-pair indicator `hbranch` and the window-fit / distance conditions on the
    OUR bases, the named obligation `RealFullOverlapPin` HOLDS.  Composes the
    marginalization (PART 1) with the reindex (PART 2).  Mirror of the EH assembly
    `ehRealFullOverlap_eq_fullSeedOverlap`.  PIN at `ourBAct = accResult + ourReadout`. -/
theorem our_realFullOverlap_pin_of_branch
    (dim : Nat) (accBase n : Nat) (psiOut : Nat → Nat → Nat → (Nat → Bool))
    (Pcount w4 numWin4 trunc accResult : Nat) (Tf : Nat → Nat → Nat) (yOf : Nat → Nat)
    (g h N d t nx ny W : Nat) (hW : 0 < W)
    (hfa : ∀ x y, x < 2 ^ nx → y < 2 ^ ny → ourBIdeal g h N x y + W ≤ N / 2 ^ t)
    (hfb : ∀ x y, x < 2 ^ nx → y < 2 ^ ny →
      ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y + W ≤ N / 2 ^ t)
    (hdist : ∀ x y, x < 2 ^ nx → y < 2 ^ ny →
      Nat.dist (ourBIdeal g h N x y) (ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y) ≤ W)
    (hbranch : OurBranchPairIndicator dim accBase n psiOut Pcount w4 numWin4 trunc accResult
        Tf yOf g h N d nx ny W) :
    RealFullOverlapPin dim accBase n psiOut Pcount w4 numWin4 trunc accResult Tf yOf
      g h N d t nx ny W := by
  unfold RealFullOverlapPin
  rw [ourRealFullOverlap_eq_XY_of_branch dim accBase n psiOut Pcount w4 numWin4 trunc accResult
      Tf yOf g h N d t nx ny W hW hfa hfb hdist hbranch]
  exact ourFullSeedOverlapXY_eq_fullSeedOverlap Pcount w4 numWin4 trunc accResult Tf yOf
    g h N d t nx ny W

/-============================================================================
  PART 4 -- THE OUR PER-BRANCH-PAIR INDICATOR `hbranch`, PROVEN from OUR STEP-A /
  STEP-4 read-offs + the seed-swap-off-band premise.

  This is the OUR analogue of `FormalRV.CFS.ehBranchPairOverlap_indicator`
  (EHPhysIdealTauState.lean:1015).  We prove the full-funbool-agreement <->
  (exp-agree /\ Q_result-target-agree) equivalence from the CONCRETE oracle's
  register read-offs, all PINNED at `ourBAct = accResult + ourReadout` (NEVER
  `truncCleanReadout`).  The read-offs are exactly what OUR STEP-A / STEP-4 deliver:

    * `hQphi` : phi's Q_result bit `i` = `(s' + ourBIdeal x y).testBit i`
                -- OUR STEP-A `writeRegVal_on` (`ourPhiBodyOut_qresult_val` at bit level);
    * `hQpsi` : psi's Q_result bit `i` = `(s + ourBAct x y).testBit i`
                -- OUR STEP-4 `ourSelectEHModexpRevOf_seed_readout_general` + `decodeReg_testBit`;
    * `hOff`  : phi = psi OFF the Q_result band -- OUR STEP-A `ourPhiBodyOut_agrees_off_qresult`;
    * `hSwap` : psi seed-swap OFF the Q_result band -- the FLAGGED residual
                (`OurPsiSeedSwapOffQBand`, analogue of EH's `ehPsiOut_seed_swap_off_target`;
                OUR STEP-3 `ourLoop4_output_seed_decomp` proves it for the loop4 stage --
                the frame-lift through the prefix stages + SELECT is the flagged remaining piece);
    * `hExpAgree` : full agreement forces exp-agreement -- analogue of `ehFullAgree_imp_expAgree`
                    (proven for the concrete oracle via `ourSelectEHModexpRevOf_exp_preserved`);
    * fit bounds on the two Q_result values.

  The Q_result-band bit read-offs are compared via `decodeReg_testBit`; the exponent
  encoding injectivity `x + 2^nx*y = x' + 2^nx*y' -> (x,y) = (x',y')` is the same
  contiguous-encoding uniqueness EH uses.
============================================================================-/

/-- **[PART 4 -- the seed-swap-off-band premise, FLAGGED].**  For OUR concrete oracle
    output family `psiOut`, at a fixed exponent branch `(x,y)`, the output funbools at
    two seeds `s'`, `s` AGREE on every wire OFF the Q_result band `[accBase, accBase+(n+1))`.
    This is the OUR analogue of the PROVEN EH `ehPsiOut_seed_swap_off_target`.  OUR STEP-3
    `ResidueSeedIndep.ourLoop4_output_seed_decomp` proves EXACTLY this seed-independence
    for the loop4 STAGE (the only stage touching Q_result); the frame-lift through the
    prefix stages (loop1/2/3 + copyResidueUp) and the SELECT multiplexer to the full oracle
    output funbool is the ONE remaining piece flagged in `ResidueSeedIndep`'s docstring. -/
def OurPsiSeedSwapOffQBand (accBase n : Nat) (psiOut : Nat → Nat → Nat → (Nat → Bool))
    (nx ny W : Nat) : Prop :=
  ∀ (x y s s' : Nat), x < 2 ^ nx → y < 2 ^ ny → s < W → s' < W →
    ∀ p, ¬ (accBase ≤ p ∧ p < accBase + (n + 1)) →
      psiOut x y s' p = psiOut x y s p

/-- **[PART 4] -- THE OUR PER-BRANCH-PAIR INDICATOR, PROVEN.**  From OUR STEP-A / STEP-4
    register read-offs (`hQphi` / `hQpsi` at bit level, `hOff` phi=psi off band), the
    exponent-agreement extractor `hExpAgree`, the seed-swap-off-band premise
    `hswap` (FLAGGED), and the two Q_result fit bounds, OUR per-branch-pair funbool
    agreement is EQUIVALENT to `(x+2^nx*y = x'+2^nx*y') /\ (s'+ourBIdeal = s+ourBAct)`.

    ** PIN: `ourBAct = accResult + ourReadout`, NEVER `truncCleanReadout`. **  Mirror of
    `ehBranchPairOverlap_indicator`, on the CONTIGUOUS Q_result band. -/
theorem ourBranchPairIndicator_of_readoffs
    (dim accBase n : Nat) (psiOut : Nat → Nat → Nat → (Nat → Bool))
    (Pcount w4 numWin4 trunc accResult : Nat) (Tf : Nat → Nat → Nat) (yOf : Nat → Nat)
    (g h N d nx ny W : Nat)
    (hband : accBase + (n + 1) ≤ dim)
    -- STEP-4: psi's Q_result bits = bits of s + ourBAct (decode + testBit), PINNED at ourReadout:
    (hQpsi : ∀ x y s i, x < 2 ^ nx → y < 2 ^ ny → s < W → i < n + 1 →
      psiOut x y s (accBase + i)
        = (s + ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y).testBit i)
    -- fit bounds so the bitwise decode is lossless on the band:
    (hfitPhi : ∀ x y s', x < 2 ^ nx → y < 2 ^ ny → s' < W →
      s' + ourBIdeal g h N x y < 2 ^ (n + 1))
    (hfitPsi : ∀ x y s, x < 2 ^ nx → y < 2 ^ ny → s < W →
      s + ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y < 2 ^ (n + 1))
    -- FLAGGED seed-swap OFF the Q_result band:
    (hswap : OurPsiSeedSwapOffQBand accBase n psiOut nx ny W)
    -- forward exponent-agreement extractor (analogue of ehFullAgree_imp_expAgree):
    (hExpAgree : ∀ x y x' y' s' s, x < 2 ^ nx → y < 2 ^ ny → x' < 2 ^ nx → y' < 2 ^ ny →
      (∀ p, p < dim →
          ourPhiBodyOut accBase n g h N d psiOut x y s' p = psiOut x' y' s p) →
      x + 2 ^ nx * y = x' + 2 ^ nx * y') :
    OurBranchPairIndicator dim accBase n psiOut Pcount w4 numWin4 trunc accResult
      Tf yOf g h N d nx ny W := by
  -- STEP-A read-offs, PROVEN inline (phi's Q_result bits + phi = psi off band).
  -- ourBIdeal = ehCfsTarget, so ourPhiBodyOut writes s' + ourBIdeal into the Q_result band.
  have hourBI : ∀ x y : Nat, ourBIdeal g h N x y = ehCfsTarget g h N x y := fun _ _ => rfl
  have hQphi : ∀ x y s' i, i < n + 1 →
      ourPhiBodyOut accBase n g h N d psiOut x y s' (accBase + i)
        = (s' + ourBIdeal g h N x y).testBit i := by
    intro x y s' i hi
    unfold ourPhiBodyOut
    rw [hourBI]
    exact writeRegVal_on accBase (n + 1) (s' + ehCfsTarget g h N x y) (psiOut x y s') i hi
  have hOff : ∀ x y s' p, ¬ (accBase ≤ p ∧ p < accBase + (n + 1)) →
      ourPhiBodyOut accBase n g h N d psiOut x y s' p = psiOut x y s' p :=
    fun x y s' p hp => ourPhiBodyOut_agrees_off_qresult accBase n g h N d psiOut x y s' p hp
  intro x y x' y' s' s hx hy hx' hy' hs' hs
  constructor
  · -- FORWARD: full agreement -> exp-agree /\ Q_result-target-agree.
    intro hag
    refine And.intro (hExpAgree x y x' y' s' s hx hy hx' hy' hag) ?_
    -- Q_result agreement: decode phi's band (= s'+ourBIdeal) and psi's band (= s+ourBAct).
    have hdecEq : decodeReg (fun i => accBase + i) (n + 1)
          (ourPhiBodyOut accBase n g h N d psiOut x y s')
        = decodeReg (fun i => accBase + i) (n + 1) (psiOut x' y' s) := by
      apply decodeReg_ext; intro i hi
      exact hag (accBase + i) (by have := hband; omega)
    -- phi's band decodes to s' + ourBIdeal (bits fit):
    have hphiDec : decodeReg (fun i => accBase + i) (n + 1)
          (ourPhiBodyOut accBase n g h N d psiOut x y s')
        = s' + ourBIdeal g h N x y := by
      have hbits : ∀ i, i < n + 1 →
          ourPhiBodyOut accBase n g h N d psiOut x y s' (accBase + i)
            = (s' + ourBIdeal g h N x y).testBit i :=
        fun i hi => hQphi x y s' i hi
      rw [FormalRV.Shor.WindowedCircuit.decodeReg_eq_mod_of_testBit
        (fun i => accBase + i) (n + 1) (s' + ourBIdeal g h N x y) _ hbits]
      exact Nat.mod_eq_of_lt (hfitPhi x y s' hx hy hs')
    -- psi's band decodes to s + ourBAct (bits fit):
    have hpsiDec : decodeReg (fun i => accBase + i) (n + 1) (psiOut x' y' s)
        = s + ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x' y' := by
      have hbits : ∀ i, i < n + 1 →
          psiOut x' y' s (accBase + i)
            = (s + ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x' y').testBit i :=
        fun i hi => hQpsi x' y' s i hx' hy' hs hi
      rw [FormalRV.Shor.WindowedCircuit.decodeReg_eq_mod_of_testBit
        (fun i => accBase + i) (n + 1)
        (s + ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x' y') _ hbits]
      exact Nat.mod_eq_of_lt (hfitPsi x' y' s hx' hy' hs)
    rw [hphiDec, hpsiDec] at hdecEq
    exact hdecEq
  · -- BACKWARD: exp-agree /\ Q_result-target-agree -> full agreement.
    intro hcond
    have hee : x + 2 ^ nx * y = x' + 2 ^ nx * y' := hcond.1
    -- encoding uniqueness: x = x', y = y'.
    have hxx : x = x' := by
      have h1 : (x + 2 ^ nx * y) % 2 ^ nx = x := by
        rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hx
      have h2 : (x' + 2 ^ nx * y') % 2 ^ nx = x' := by
        rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hx'
      rw [← h1, ← h2, hee]
    have hyy : y = y' := by
      have h1 : (x + 2 ^ nx * y) / 2 ^ nx = y := by
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos nx), Nat.div_eq_of_lt hx, Nat.zero_add]
      have h2 : (x' + 2 ^ nx * y') / 2 ^ nx = y' := by
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos nx), Nat.div_eq_of_lt hx', Nat.zero_add]
      rw [← h1, ← h2, hee]
    subst hxx; subst hyy
    -- hcond.2: s' + ourBIdeal = s + ourBAct (same branch).
    have htgt : s' + ourBIdeal g h N x y
        = s + ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y := hcond.2
    intro p hp
    by_cases hband_p : accBase ≤ p ∧ p < accBase + (n + 1)
    · -- on the Q_result band: both decode to equal values, bit by bit.
      obtain ⟨i, hi_lt, hpi⟩ : ∃ i, i < n + 1 ∧ p = accBase + i :=
        ⟨p - accBase, by omega, by omega⟩
      subst hpi
      rw [hQphi x y s' i hi_lt, hQpsi x y s i hx hy hs hi_lt, htgt]
    · -- off the Q_result band: phi = psi at s', then psi seed-swap s' -> s.
      rw [hOff x y s' p hband_p]
      exact hswap x y s s' hx hy hs hs' p hband_p

/-============================================================================
  THE HEADLINE -- `RealFullOverlapPin` PROVEN for the concrete oracle `psiOut`.

  Compose PART 4 (the branch indicator from STEP-A + STEP-4 read-offs + flagged swap)
  with PART 3 (the pin from the branch indicator).  The result is the named obligation
  `RealFullOverlapPin` -- PROVEN, no longer a hypothesis -- modulo ONLY:
    * the STEP-4 Q_result read-off `hQpsi` (delivered by
      `ourSelectEHModexpRevOf_seed_readout_general` at bAct := `ourReadout`);
    * the exponent-agreement extractor `hExpAgree` (delivered by
      `ourSelectEHModexpRevOf_exp_preserved`);
    * the two Q_result fit bounds (paper no-wrap side conditions);
    * the FLAGGED seed-swap-off-band premise `OurPsiSeedSwapOffQBand`
      (OUR STEP-3 for the loop4 stage; frame-lift the flagged residual).
  PIN at `ourBAct = accResult + ourReadout`; `w4` GENERAL; NO false weld.
============================================================================-/

/-- **(star) THE PIN, PROVEN.**  `RealFullOverlapPin` for OUR concrete oracle output
    family `psiOut`, delivered as a theorem (no longer a hypothesis), from the STEP-4
    Q_result read-off `hQpsi` (PINNED at `ourReadout`), the exponent extractor
    `hExpAgree`, the Q_result fit bounds, and the FLAGGED seed-swap `hswap`.  The
    STEP-A read-offs (phi's Q_result bits + phi=psi off band) are discharged inside
    `ourBranchPairIndicator_of_readoffs`; the window-fit / distance conditions feed the
    marginalization.  Mirror of the EH assembly, at bAct := `ourReadout`. -/
theorem our_realFullOverlap_pin_holds
    (dim accBase n : Nat) (psiOut : Nat → Nat → Nat → (Nat → Bool))
    (Pcount w4 numWin4 trunc accResult : Nat) (Tf : Nat → Nat → Nat) (yOf : Nat → Nat)
    (g h N d t nx ny W : Nat) (hW : 0 < W)
    (hband : accBase + (n + 1) ≤ dim)
    (hfa : ∀ x y, x < 2 ^ nx → y < 2 ^ ny → ourBIdeal g h N x y + W ≤ N / 2 ^ t)
    (hfb : ∀ x y, x < 2 ^ nx → y < 2 ^ ny →
      ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y + W ≤ N / 2 ^ t)
    (hdist : ∀ x y, x < 2 ^ nx → y < 2 ^ ny →
      Nat.dist (ourBIdeal g h N x y) (ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y) ≤ W)
    -- STEP-4: psi's Q_result bits = bits of s + ourBAct, PINNED at ourReadout:
    (hQpsi : ∀ x y s i, x < 2 ^ nx → y < 2 ^ ny → s < W → i < n + 1 →
      psiOut x y s (accBase + i)
        = (s + ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y).testBit i)
    (hfitPhi : ∀ x y s', x < 2 ^ nx → y < 2 ^ ny → s' < W →
      s' + ourBIdeal g h N x y < 2 ^ (n + 1))
    (hfitPsi : ∀ x y s, x < 2 ^ nx → y < 2 ^ ny → s < W →
      s + ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y < 2 ^ (n + 1))
    -- FLAGGED seed-swap OFF the Q_result band:
    (hswap : OurPsiSeedSwapOffQBand accBase n psiOut nx ny W)
    -- forward exponent-agreement extractor:
    (hExpAgree : ∀ x y x' y' s' s, x < 2 ^ nx → y < 2 ^ ny → x' < 2 ^ nx → y' < 2 ^ ny →
      (∀ p, p < dim →
          ourPhiBodyOut accBase n g h N d psiOut x y s' p = psiOut x' y' s p) →
      x + 2 ^ nx * y = x' + 2 ^ nx * y') :
    RealFullOverlapPin dim accBase n psiOut Pcount w4 numWin4 trunc accResult Tf yOf
      g h N d t nx ny W :=
  our_realFullOverlap_pin_of_branch dim accBase n psiOut Pcount w4 numWin4 trunc accResult
    Tf yOf g h N d t nx ny W hW hfa hfb hdist
    (ourBranchPairIndicator_of_readoffs dim accBase n psiOut Pcount w4 numWin4 trunc accResult
      Tf yOf g h N d nx ny W hband hQpsi hfitPhi hfitPsi hswap hExpAgree)

/-============================================================================
  VERIFICATION GATES.
============================================================================-/

#verify_clean FormalRV.Audit.Gidney2025.RealFullOverlapDischarge.ourRealFullOverlap_eq_XY_of_branch
#verify_clean FormalRV.Audit.Gidney2025.RealFullOverlapDischarge.ourFullSeedOverlapXY_eq_fullSeedOverlap
#verify_clean FormalRV.Audit.Gidney2025.RealFullOverlapDischarge.our_realFullOverlap_pin_of_branch
#verify_clean FormalRV.Audit.Gidney2025.RealFullOverlapDischarge.ourBranchPairIndicator_of_readoffs
#verify_clean FormalRV.Audit.Gidney2025.RealFullOverlapDischarge.our_realFullOverlap_pin_holds

#print axioms ourRealFullOverlap_eq_XY_of_branch
#print axioms ourFullSeedOverlapXY_eq_fullSeedOverlap
#print axioms our_realFullOverlap_pin_of_branch
#print axioms ourBranchPairIndicator_of_readoffs
#print axioms our_realFullOverlap_pin_holds

end FormalRV.Audit.Gidney2025.RealFullOverlapDischarge
