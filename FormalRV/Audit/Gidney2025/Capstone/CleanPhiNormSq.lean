/-
  FormalRV.Audit.Gidney2025.CleanPhiNormSq
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- REBUILD-SHOR: the `hphi` bonus, CLOSED.

  This file DISCHARGES the `hphi` obligation that `CleanHovReconcile` flagged as
  the one open bonus: `ourPhiUnitFn_normSq_one` -- the OUR-clean UNIT ideal phi is a
  UNIT vector.  It is the EXACT OUR-CLEAN-oracle mirror of the EH-PROVEN
  `FormalRV.CFS.EHPhysIdealTauState.ehPhiUnitFn_normSq_one`, built by mirroring the
  EH chain step-for-step:

    (A) `ourPhiBodyOut_funbool_inj` -- branch distinctness of the mirror-phi
        funbools.  Mirror of `ehPhiBodyOut_funbool_inj`.  The exponent register
        (OFF the Q_result band, carried by `psiOut`) identifies `(x,y)` via a
        `psiOut` exponent-decode hypothesis (`hpsiExp`, discharged by the concrete
        oracle later); the CONTIGUOUS Q_result band decodes to
        `s + ehCfsTarget g h N x y` (via `ourPhiBodyOut_qresult_val`) and identifies
        `s` given the fit.

    (B) `ourPhiState_normSq_eq_M` -- `sum normSq(ourPhiState) = 2^nx * 2^ny`.
        Mirror of `ehPhiState_normSq_eq_M`: `basis_sum_normSq_weighted` +
        the injectivity (A), the `s`-sum collapsing the `1/W`.

    (C) `ourPhiPostState_normSq_eq_pre` -- unitary readout suffix preserves the
        normSq sum (`sum_normSq_uc_eval_preserved` + `ourQFTSuffix_wellTyped`).
        Mirror of `ehPhiPostState_normSq_eq_pre`.

    (D) `ourPhiUnitFn_normSq_one` -- scale by `ehUnifScalar`
        (`|ehUnifScalar|^2 = 1/M`) : `(1/M) * M = 1`.  Mirror of
        `ehPhiUnitFn_normSq_one`.  With `nx = ell+m`, `ny = ell` (so
        `2^nx * 2^ny = 2^(ell+m) * 2^ell = M`) this is EXACTLY the `hphi` that
        `ourEH_end_to_end_clean_reconciled` carries.

  ## HONEST NOTE on the carried `psiOut` hypotheses

  `ourPhiBodyOut_funbool_inj` carries an explicit `psiOut` exponent-decode bundle
  (`hexpLt`, `hexpDisj`, `hpsiExp`): a general exponent index family `expIdx`
  DISJOINT from the Q_result band, on which `psiOut` decodes to `x + 2^nx*y`.  This
  is the minimal `psiOut`-distinctness the general oracle family carried by
  `RealFullOverlap`/`CleanHovReconcile` does NOT itself expose; it is
  discharged by the concrete oracle (its exponent register is a genuine input
  register).  Everything else keys off the `writeRegVal` Q_result band + the fit,
  exactly as EH keys off its interleaved `writeTargetVal` register.  This is
  flagged, NOT faked.

  General `w4`, general `P`, general `psiOut`.  No `sorry`, no `native_decide`, no
  new `axiom`, no new resource counter, no false weld, no
  `ourReadout = truncCleanReadout`.  ASCII-only comments.  NOT wired into any
  aggregate root; does NOT edit any existing theorem.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Capstone.Stages.CleanHovReconcile

set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace FormalRV.Audit.Gidney2025.CleanPhiNormSq

open FormalRV.Framework FormalRV.BQAlgo
open FormalRV.CFS
open FormalRV.CFS (ehAmp ehUnifScalar ehUnifScalar_normSq_eq_invM)
open FormalRV.CFS.EHCfsTarget (ehCfsTarget)
open FormalRV.Audit.Gidney2025.RealFullOverlap (ourPhiBodyOut ourPhiBodyOut_qresult_val
  ourPhiBodyOut_agrees_off_qresult writeRegVal writeRegVal_off)
open FormalRV.Audit.Gidney2025.CleanHovReconcile (ourPhiState ourPhiPostState ourPhiUnitFn
  ourQFTSuffix ourQFTSuffix_wellTyped ourPhiPostState_eq_suffix_mul)
open scoped BigOperators ComplexConjugate

/-============================================================================
  (A) -- BRANCH DISTINCTNESS of the mirror-phi funbools.

  MIRROR of `ehPhiBodyOut_funbool_inj`.  Distinct `(x,y,s)` branches give DISTINCT
  basis indices `funbool_to_nat dim (ourPhiBodyOut ... x y s)`:
    * the exponent register (OFF the Q_result band, part of `psiOut`) decodes to
      `x + 2^nx*y` -- recovers `(x,y)` by base-`2^nx` uniqueness;
    * the Q_result band decodes to `s + ehCfsTarget g h N x y` -- recovers `s`
      given the fit.
============================================================================-/

/-- **[A] -- branch distinctness of the OUR mirror-phi funbools.**  Under the
    swept-target fit, distinct `(x,y,s)` (`x<2^nx`, `y<2^ny`, `s<W`) give DISTINCT
    basis indices `funbool_to_nat dim (ourPhiBodyOut ... psiOut x y s)`.

    The exponent register lives OFF the Q_result band inside `psiOut`; we key its
    `(x,y)` recovery off a `psiOut` exponent-decode bundle: an index family
    `expIdx` disjoint from the Q_result band (`hexpDisj`) and in-dim (`hexpLt`) on
    which `psiOut` decodes to `x + 2^nx*y` (`hpsiExp`).  The Q_result band recovers
    `s` off `ourPhiBodyOut_qresult_val`.  Mirror of `ehPhiBodyOut_funbool_inj`. -/
theorem ourPhiBodyOut_funbool_inj (dim accBase n : Nat)
    (psiOut : Nat → Nat → Nat → (Nat → Bool)) (g h N d nx ny W : Nat)
    (expIdx : Nat → Nat)
    (hqLt : accBase + (n + 1) ≤ dim)
    (hexpLt : ∀ k, k < nx + ny → expIdx k < dim)
    (hexpDisj : ∀ k, k < nx + ny → ¬ (accBase ≤ expIdx k ∧ expIdx k < accBase + (n + 1)))
    (hpsiExp : ∀ x y s, x < 2 ^ nx → y < 2 ^ ny → s < W →
      decodeReg expIdx (nx + ny) (psiOut x y s) = x + 2 ^ nx * y)
    (hfitPhi : ∀ x y s, x < 2 ^ nx → y < 2 ^ ny → s < W →
      s + ehCfsTarget g h N x y < 2 ^ (n + 1))
    (x y s x' y' s' : Nat) (hx : x < 2 ^ nx) (hy : y < 2 ^ ny) (hs : s < W)
    (hx' : x' < 2 ^ nx) (hy' : y' < 2 ^ ny) (hs' : s' < W)
    (hval : funbool_to_nat dim (ourPhiBodyOut accBase n g h N d psiOut x y s)
      = funbool_to_nat dim (ourPhiBodyOut accBase n g h N d psiOut x' y' s')) :
    x = x' ∧ y = y' ∧ s = s' := by
  -- pointwise agreement on the prefix [0,dim) from equal basis index
  have hagree : ∀ p, p < dim →
      ourPhiBodyOut accBase n g h N d psiOut x y s p
        = ourPhiBodyOut accBase n g h N d psiOut x' y' s' p :=
    FormalRV.CFS.funbool_agree_of_funbool_to_nat_eq dim _ _ hval
  -- STEP 1: the exponent register recovers x + 2^nx*y (via decodeReg on expIdx).
  have hxy : x + 2 ^ nx * y < 2 ^ (nx + ny) := by
    have hy1 : 1 + y ≤ 2 ^ ny := by omega
    calc x + 2 ^ nx * y < 2 ^ nx + 2 ^ nx * y := by omega
      _ = 2 ^ nx * (1 + y) := by ring
      _ ≤ 2 ^ nx * 2 ^ ny := by gcongr
      _ = 2 ^ (nx + ny) := (pow_add 2 nx ny).symm
  -- phi's exponent-register decode = psiOut's (writeRegVal off the Q_result band).
  have hexp_phi : ∀ (a b c : Nat), a < 2 ^ nx → b < 2 ^ ny → c < W →
      decodeReg expIdx (nx + ny) (ourPhiBodyOut accBase n g h N d psiOut a b c)
        = a + 2 ^ nx * b := by
    intro a b c ha hb hc
    rw [decodeReg_congr expIdx expIdx (nx + ny)
        (ourPhiBodyOut accBase n g h N d psiOut a b c) (psiOut a b c)
        (fun k hk => ourPhiBodyOut_agrees_off_qresult accBase n g h N d psiOut a b c
          (expIdx k) (hexpDisj k hk))]
    exact hpsiExp a b c ha hb hc
  have hde : decodeReg expIdx (nx + ny) (ourPhiBodyOut accBase n g h N d psiOut x y s)
      = decodeReg expIdx (nx + ny) (ourPhiBodyOut accBase n g h N d psiOut x' y' s') :=
    decodeReg_congr expIdx expIdx (nx + ny) _ _
      (fun k hk => hagree (expIdx k) (hexpLt k hk))
  rw [hexp_phi x y s hx hy hs, hexp_phi x' y' s' hx' hy' hs'] at hde
  -- split e = x + 2^nx*y into (x,y) by base-2^nx uniqueness.
  have hxeq : x = x' := by
    have := congrArg (fun z => z % 2 ^ nx) hde
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx'] using this
  have hyeq : y = y' := by
    have hpos : 0 < 2 ^ nx := Nat.two_pow_pos nx
    have : 2 ^ nx * y = 2 ^ nx * y' := by omega
    exact Nat.eq_of_mul_eq_mul_left hpos this
  -- STEP 2: the Q_result band recovers s (both sides via ourPhiBodyOut_qresult_val).
  have hqv : decodeReg (fun i => accBase + i) (n + 1)
        (ourPhiBodyOut accBase n g h N d psiOut x y s)
      = decodeReg (fun i => accBase + i) (n + 1)
        (ourPhiBodyOut accBase n g h N d psiOut x' y' s') :=
    decodeReg_congr (fun i => accBase + i) (fun i => accBase + i) (n + 1) _ _
      (fun i hi => hagree (accBase + i) (by omega))
  rw [ourPhiBodyOut_qresult_val accBase n g h N d psiOut x y s (hfitPhi x y s hx hy hs),
      ourPhiBodyOut_qresult_val accBase n g h N d psiOut x' y' s' (hfitPhi x' y' s' hx' hy' hs')]
    at hqv
  subst hxeq hyeq
  refine And.intro rfl (And.intro rfl ?_)
  omega

/-============================================================================
  (B) -- `sum normSq(ourPhiState) = 2^nx * 2^ny` (branch orthonormality).

  MIRROR of `ehPhiState_normSq_eq_M`.  Flatten the (x,y,s) triple sum to a product
  Finset of amplitude-weighted basis vectors, apply `basis_sum_normSq_weighted`
  with the injectivity (A); the `s`-sum collapses the `1/W`.
============================================================================-/

set_option maxHeartbeats 4000000 in
/-- **[B] -- `sum normSq(ourPhiState) = 2^nx * 2^ny`.**  The RAW OUR ideal-phi state
    is the branch sum (`2^nx * 2^ny * W` DISTINCT basis vectors under the fit,
    amplitude `ehAmp W = 1/sqrt W`), so `sum normSq = (2^nx*2^ny*W)*(1/W)
    = 2^nx*2^ny`.  Parseval on the distinct indices (`basis_sum_normSq_weighted` +
    `ourPhiBodyOut_funbool_inj`).  Mirror of `ehPhiState_normSq_eq_M`. -/
theorem ourPhiState_normSq_eq_M (dim accBase n : Nat)
    (psiOut : Nat → Nat → Nat → (Nat → Bool)) (g h N d nx ny W : Nat)
    (expIdx : Nat → Nat) (hW : 0 < W)
    (hqLt : accBase + (n + 1) ≤ dim)
    (hexpLt : ∀ k, k < nx + ny → expIdx k < dim)
    (hexpDisj : ∀ k, k < nx + ny → ¬ (accBase ≤ expIdx k ∧ expIdx k < accBase + (n + 1)))
    (hpsiExp : ∀ x y s, x < 2 ^ nx → y < 2 ^ ny → s < W →
      decodeReg expIdx (nx + ny) (psiOut x y s) = x + 2 ^ nx * y)
    (hfitPhi : ∀ x y s, x < 2 ^ nx → y < 2 ^ ny → s < W →
      s + ehCfsTarget g h N x y < 2 ^ (n + 1)) :
    (Finset.sum Finset.univ (fun i => Complex.normSq
        (ourPhiState dim accBase n psiOut g h N d nx ny W i 0)))
      = (2 ^ nx * 2 ^ ny : Nat) := by
  -- flatten the (x,y,s) triple sum into a product Finset of amplitude-weighted basis vectors.
  have hflat : (ourPhiState dim accBase n psiOut g h N d nx ny W)
      = Finset.sum (SProd.sprod (Finset.univ : Finset (Fin (2 ^ nx)))
            (SProd.sprod (Finset.univ : Finset (Fin (2 ^ ny))) (Finset.range W)))
          (fun a : Prod (Fin (2 ^ nx)) (Prod (Fin (2 ^ ny)) Nat) =>
            HSMul.hSMul (ehAmp W)
              (basis_vector (2 ^ dim)
                (funbool_to_nat dim
                  (ourPhiBodyOut accBase n g h N d psiOut a.1.val a.2.1.val a.2.2)))) := by
    unfold ourPhiState
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_product]
    rfl
  rw [hflat]
  have hinj : ∀ a, Membership.mem
        (SProd.sprod (Finset.univ : Finset (Fin (2 ^ nx)))
          (SProd.sprod (Finset.univ : Finset (Fin (2 ^ ny))) (Finset.range W))) a →
      ∀ b, Membership.mem
        (SProd.sprod (Finset.univ : Finset (Fin (2 ^ nx)))
          (SProd.sprod (Finset.univ : Finset (Fin (2 ^ ny))) (Finset.range W))) b →
      funbool_to_nat dim
          (ourPhiBodyOut accBase n g h N d psiOut a.1.val a.2.1.val a.2.2)
        = funbool_to_nat dim
          (ourPhiBodyOut accBase n g h N d psiOut b.1.val b.2.1.val b.2.2)
        → a = b := by
    intro a ha b hb hab
    simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and] at ha hb
    have hrec := ourPhiBodyOut_funbool_inj dim accBase n psiOut g h N d nx ny W expIdx
      hqLt hexpLt hexpDisj hpsiExp hfitPhi a.1.val a.2.1.val a.2.2 b.1.val b.2.1.val b.2.2
      a.1.isLt a.2.1.isLt ha b.1.isLt b.2.1.isLt hb hab
    exact Prod.ext (Fin.ext hrec.1) (Prod.ext (Fin.ext hrec.2.1) hrec.2.2)
  rw [basis_sum_normSq_weighted dim
        (SProd.sprod (Finset.univ : Finset (Fin (2 ^ nx)))
          (SProd.sprod (Finset.univ : Finset (Fin (2 ^ ny))) (Finset.range W)))
        (fun _ : Prod (Fin (2 ^ nx)) (Prod (Fin (2 ^ ny)) Nat) => ehAmp W)
        (fun a : Prod (Fin (2 ^ nx)) (Prod (Fin (2 ^ ny)) Nat) =>
          funbool_to_nat dim
          (ourPhiBodyOut accBase n g h N d psiOut a.1.val a.2.1.val a.2.2))
        (fun a _ => funbool_to_nat_lt dim _) hinj]
  -- sum of |ehAmp W|^2 over the product = (2^nx*2^ny*W)*(1/W) = 2^nx*2^ny.
  simp only [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    Finset.card_range, nsmul_eq_mul]
  rw [show Complex.normSq (ehAmp W) = 1 / W by
        unfold FormalRV.CFS.ehAmp
        rw [Complex.normSq_inv, Complex.normSq_ofReal, Real.mul_self_sqrt (by positivity), one_div]]
  have hWr : Ne (W : Real) (0 : Real) := by positivity
  push_cast
  field_simp

/-============================================================================
  (C) -- unitary readout suffix preserves the normSq sum.

  MIRROR of `ehPhiPostState_normSq_eq_pre`.  `ourPhiPostState = uc_eval(suffix) *
  ourPhiState`, and the suffix is well-typed, so `sum_normSq_uc_eval_preserved`
  gives `sum normSq(ourPhiPostState) = sum normSq(ourPhiState)`.
============================================================================-/

/-- **[C] -- the readout suffix preserves the normSq sum.**  Since `ourQFTSuffix` is
    well-typed (unitary), `sum_normSq_uc_eval_preserved` reduces
    `sum normSq(ourPhiPostState)` to `sum normSq(ourPhiState)`.  Mirror of
    `ehPhiPostState_normSq_eq_pre`. -/
theorem ourPhiPostState_normSq_eq_pre (eBase nx ny dim : Nat) (accBase n : Nat)
    (psiOut : Nat → Nat → Nat → (Nat → Bool)) (g h N d W : Nat)
    (hnx : 0 < nx) (hny : 0 < ny) (hfit : eBase + (nx + ny) ≤ dim) :
    (Finset.sum Finset.univ (fun i => Complex.normSq
        (ourPhiPostState eBase nx ny dim accBase n psiOut g h N d W i 0)))
      = Finset.sum Finset.univ (fun i => Complex.normSq
          (ourPhiState dim accBase n psiOut g h N d nx ny W i 0)) := by
  rw [ourPhiPostState_eq_suffix_mul]
  exact sum_normSq_uc_eval_preserved (ourQFTSuffix eBase nx ny dim)
    (ourQFTSuffix_wellTyped eBase nx ny dim hnx hny hfit)
    (ourPhiState dim accBase n psiOut g h N d nx ny W)

/-============================================================================
  (D) -- ★ THE DELIVERABLE : `ourPhiUnitFn_normSq_one`.

  MIRROR of `ehPhiUnitFn_normSq_one`.  Scale by `ehUnifScalar`
  (`|ehUnifScalar|^2 = 1/M`) : `(1/M) * M = 1`.  With `nx = ell+m`, `ny = ell`
  (so `2^nx*2^ny = 2^(ell+m)*2^ell = M`) this IS the `hphi` obligation.
============================================================================-/

/-- ★★★ **[D] THE DELIVERABLE -- `hphi` DISCHARGED (`sum normSq(ourPhiUnitFn) = 1`).**
    Genuine scaling algebra: `sum normSq(ehUnifScalar * ourPhiPostState_i)
    = |ehUnifScalar|^2 * sum normSq(ourPhiPostState_i) = (1/M) * M = 1`, with
    `sum normSq(ourPhiPostState) = sum normSq(ourPhiState) = 2^nx*2^ny = M`
    (unitary suffix (C) + branch orthonormality (B)) and `|ehUnifScalar|^2 = 1/M`
    (`ehUnifScalar_normSq_eq_invM`, with `nx = ell+m`, `ny = ell`).  NO carried
    `hphi0` hypothesis.  Mirror of `ehPhiUnitFn_normSq_one`. -/
theorem ourPhiUnitFn_normSq_one (eBase nx ny dim : Nat) (accBase n : Nat)
    (psiOut : Nat → Nat → Nat → (Nat → Bool)) (g h N d ell m W : Nat)
    (expIdx : Nat → Nat) (hW : 0 < W) (hnx : 0 < nx) (hny : 0 < ny)
    (hnxeq : nx = ell + m) (hnyeq : ny = ell)
    (hfit : eBase + (nx + ny) ≤ dim)
    (hqLt : accBase + (n + 1) ≤ dim)
    (hexpLt : ∀ k, k < nx + ny → expIdx k < dim)
    (hexpDisj : ∀ k, k < nx + ny → ¬ (accBase ≤ expIdx k ∧ expIdx k < accBase + (n + 1)))
    (hpsiExp : ∀ x y s, x < 2 ^ nx → y < 2 ^ ny → s < W →
      decodeReg expIdx (nx + ny) (psiOut x y s) = x + 2 ^ nx * y)
    (hfitPhi : ∀ x y s, x < 2 ^ nx → y < 2 ^ ny → s < W →
      s + ehCfsTarget g h N x y < 2 ^ (n + 1)) :
    (Finset.sum Finset.univ (fun i => Complex.normSq
        (ourPhiUnitFn eBase nx ny dim accBase n psiOut g h N d ell m W i)))
      = 1 := by
  -- pull the scalar out of the norm-squared sum.
  have hscale : (Finset.sum Finset.univ (fun i => Complex.normSq
        (ourPhiUnitFn eBase nx ny dim accBase n psiOut g h N d ell m W i)))
      = Complex.normSq (ehUnifScalar ell m)
        * Finset.sum Finset.univ (fun i => Complex.normSq
            (ourPhiPostState eBase nx ny dim accBase n psiOut g h N d W i 0)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    unfold FormalRV.Audit.Gidney2025.CleanHovReconcile.ourPhiUnitFn
    rw [Complex.normSq_mul]
  rw [hscale,
    ourPhiPostState_normSq_eq_pre eBase nx ny dim accBase n psiOut g h N d W hnx hny hfit,
    ourPhiState_normSq_eq_M dim accBase n psiOut g h N d nx ny W expIdx hW
      hqLt hexpLt hexpDisj hpsiExp hfitPhi,
    ehUnifScalar_normSq_eq_invM ell m]
  -- 2^nx * 2^ny = 2^(ell+m) * 2^ell via nx = ell+m, ny = ell.
  rw [hnxeq, hnyeq,
    show ((2 ^ (ell + m) * 2 ^ ell : Nat) : Real)
        = (2 : Real) ^ (ell + m) * (2 : Real) ^ ell by push_cast; ring]
  have hpos : (0 : Real) < (2 : Real) ^ (ell + m) * (2 : Real) ^ ell := by positivity
  field_simp

/-============================================================================
  VERIFICATION GATES.
============================================================================-/

#verify_clean FormalRV.Audit.Gidney2025.CleanPhiNormSq.ourPhiBodyOut_funbool_inj
#verify_clean FormalRV.Audit.Gidney2025.CleanPhiNormSq.ourPhiState_normSq_eq_M
#verify_clean FormalRV.Audit.Gidney2025.CleanPhiNormSq.ourPhiPostState_normSq_eq_pre
#verify_clean FormalRV.Audit.Gidney2025.CleanPhiNormSq.ourPhiUnitFn_normSq_one

#print axioms FormalRV.Audit.Gidney2025.CleanPhiNormSq.ourPhiUnitFn_normSq_one
