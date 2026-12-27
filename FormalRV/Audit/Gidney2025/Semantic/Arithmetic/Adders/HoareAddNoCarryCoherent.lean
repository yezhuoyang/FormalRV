import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareAddNoCarryLabels
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareAddNoCarryAvoids
import FormalRV.QParamSpec.Hoare.Measure.MeasuredUncompute
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.PPReleaseLowering

/-! # The measured no-carry adder, coherently

`gidneyAddNoCarry`'s lowered command (`ConstAdders.addNoCarryComAt`) on a PAIR of labels
`|f⟩⟨g|`, hence on every superposition of its data rails: the forward sweep and the cascade are
unitary basis actions; every measured release cell is
`MeasuredUncompute.phaseRelease_pair_cancel` — its phase fix cancels because the carry wire holds
`read ∧ ¬target` on every label reaching it (`HoareAddNoCarryLabels.rev_release_*`) and the
released record is a fresh fair bit (`fresh_record_pair_mix`), later cells riding through the
earlier records' mixture by `cEval_mix`.  `addNoCarry_superposition` is what a superposed target
rail (the semiclassical QFT's phase gradient) needs: the adder acts as the unitary
`|a⟩|b⟩ ↦ |a⟩|(a+b) % 2^n⟩` on every branch, tensored with the uniform record mixture. -/

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareAddNoCarryCoherent

open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParamSpec.Hoare
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)
open FormalRV.Examples.Lookup.SegCohGeneric FormalRV.QParamSpec.Basis
open FormalRV.QParamSpec.Basis (xConj)
open FormalRV.Examples.MeasAdder (relCom fixCom fpCell maIntRevComAt maFirstRevComAt)
open FormalRV.Examples.MeasAdder.Spec (cxA ccxA relA)
open FormalRV.Audit.Gidney2025.MeasAdderShared (ncCell ncCell_eq_maCells)
open FormalRV.Audit.Gidney2025.ConstAdders (addNoCarryComAt)
open FormalRV.Audit.Gidney2025.PPRelease (lamCZ)
open FormalRV.Audit.Gidney2025.HoareAddNoCarryAvoids (ncCell_avoids)
open HoareAddNoCarryLabels
open FormalRV.Arithmetic (gate_ccx_acts_on_basis)

/-! ## §1 The unitary cells on a pair -/

theorem cnot_pair (dim a b : Nat) (ha : a < dim) (hb : b < dim) (hab : a ≠ b)
    (f g : Nat → Bool) :
    c_eval (Com.embedU (BaseUCom.CNOT a b) : BaseCom dim) (outerOf dim f g) =
      outerOf dim (cxA a b f) (cxA a b g) := by
  rw [embedU_CNOT_pair dim a b ha hb hab, one_smul]; rfl

theorem ccx_pair (dim a b c : Nat) (ha : a < dim) (hb : b < dim) (hc : c < dim)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f g : Nat → Bool) :
    c_eval (Com.embedU (BaseUCom.CCX a b c) : BaseCom dim) (outerOf dim f g) =
      outerOf dim (ccxA a b c f) (ccxA a b c g) := by
  show uc_eval (BaseUCom.CCX a b c : BaseUCom dim) * outerOf dim f g *
    (uc_eval (BaseUCom.CCX a b c : BaseUCom dim))ᴴ = _
  exact conj_outerOf_of_basisAction dim _ (ccxA a b c) (fun h ↦ by
    have := gate_ccx_acts_on_basis dim a b c ha hb hc hab hac hbc h
    rw [FormalRV.Arithmetic.Gate.toUCom_CCX] at this
    exact this) f g

/-- a command avoiding a wire is covariant under the `X` flip of that wire -/
theorem XCov_of_avoids {dim w : Nat} {C : BaseCom dim} (h : ComAvoids w C) : XCov dim w C := by
  intro ρ
  have := c_eval_pad_conj_of_avoids h σx ρ
  simpa only [xConj, pad_u_conjTranspose, σx_conjTranspose] using! this

/-! ## §2 The forward sweep and the cascade -/

theorem fpCell_pair (dim off k : Nat) (hd : off + 3 * (k + 1) + 2 ≤ dim) (f g : Nat → Bool) :
    c_eval (fpCell dim off k) (outerOf dim f g) =
      outerOf dim (fwdAct off k f) (fwdAct off k g) := by
  cases k with
  | zero =>
    simp only [fpCell, c_eval_useq]
    rw [ccx_pair dim _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      cnot_pair dim _ _ (by omega) (by omega) (by omega),
      cnot_pair dim _ _ (by omega) (by omega) (by omega)]
    rfl
  | succ J =>
    simp only [fpCell, c_eval_useq]
    rw [ccx_pair dim _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      cnot_pair dim _ _ (by omega) (by omega) (by omega),
      cnot_pair dim _ _ (by omega) (by omega) (by omega),
      cnot_pair dim _ _ (by omega) (by omega) (by omega)]
    rfl

theorem fwd_pair (dim off n : Nat) (hd : off + 3 * n + 2 ≤ dim) (f g : Nat → Bool) :
    c_eval ((List.range n).foldl (fun acc k ↦ Com.useq acc (fpCell dim off k)) Com.cskip)
      (outerOf dim f g) = outerOf dim (fwdFold off n f) (fwdFold off n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, c_eval_useq,
      ih (by omega), fpCell_pair dim off n (by omega), fwdFold_succ, fwdFold_succ]

theorem cas_pair (dim off n : Nat) (hd : off + 3 * n ≤ dim) (f g : Nat → Bool) :
    c_eval ((List.range n).foldl (fun acc k ↦ Com.useq acc
        (Com.embedU (BaseUCom.CNOT (off + 3 * k) (off + (3 * k + 1))))) Com.cskip)
      (outerOf dim f g) = outerOf dim (casFold off n f) (casFold off n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, c_eval_useq,
      ih (by omega), cnot_pair dim _ _ (by omega) (by omega) (by omega), casFold_succ, casFold_succ]

/-! ## §3 The measured release on a pair -/

/-- the release's phase fix `X Q1 ; CZ Q0 Q1 ; X Q1` is the diagonal phase `(-1)^(Q0 ∧ ¬Q1)` -/
theorem fix_phase (dim Q0 Q1 : Nat) (h0 : Q0 < dim) (h1 : Q1 < dim) (h01 : Q0 ≠ Q1)
    (a b : Nat → Bool) :
    c_eval (Com.useq (Com.embedU (BaseUCom.X Q1))
        (Com.useq (Com.embedU (BaseUCom.controlled_Rz Q0 Q1 lamCZ))
          (Com.embedU (BaseUCom.X Q1))) : BaseCom dim) (outerOf dim a b) =
      ((if a Q0 && !a Q1 then (-1 : ℂ) else 1) *
        star (if b Q0 && !b Q1 then (-1 : ℂ) else 1)) • outerOf dim a b := by
  simp only [c_eval_useq]
  rw [embedU_X_pair dim Q1 h1, one_smul]
  have hcz : c_eval (Com.embedU (BaseUCom.controlled_Rz Q0 Q1 lamCZ) : BaseCom dim)
      (outerOf dim (update a Q1 (!a Q1)) (update b Q1 (!b Q1))) =
      ((if a Q0 && !a Q1 then (-1 : ℂ) else 1) *
        star (if b Q0 && !b Q1 then (-1 : ℂ) else 1)) •
        outerOf dim (update a Q1 (!a Q1)) (update b Q1 (!b Q1)) := by
    have := conj_outerOf_of_scaledBasisAction dim
      (uc_eval (FormalRV.QParamSpec.BasisCZ.czUCom dim Q0 Q1))
      (fun h ↦ if h Q0 && h Q1 then (-1 : ℂ) else 1)
      (FormalRV.QParamSpec.BasisCZ.f_to_vec_cz dim Q0 Q1 h0 h1 h01)
      (update a Q1 (!a Q1)) (update b Q1 (!b Q1))
    simp only [update_eq, update_neq _ _ _ _ h01] at this
    exact this
  rw [hcz, c_eval_smul, embedU_X_pair dim Q1 h1, one_smul]
  simp only [update_eq, update_idem, Bool.not_not, update_self]

/-- one measured release (`relCom`: `H`, measure into the record, the conditional fix) on a pair
of labels whose carry wire holds `read ∧ ¬target`: the carry is released and the record is a
fresh fair bit -/
theorem relCom_pair (dim Q0 Q1 A CB : Nat) (h0 : Q0 < dim) (h1 : Q1 < dim) (hA : A < dim)
    (hC : CB < dim) (h01 : Q0 ≠ Q1) (h0A : Q0 ≠ A) (h1A : Q1 ≠ A) (h0C : Q0 ≠ CB)
    (h1C : Q1 ≠ CB) (hAC : A ≠ CB) (f g : Nat → Bool) (hfr : f CB = false)
    (hgr : g CB = false)
    (hf : f A = (f Q0 && !f Q1)) (hg : g A = (g Q0 && !g Q1)) :
    c_eval (relCom dim Q0 Q1 A CB (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))) (outerOf dim f g) =
      (1 / 2 : ℂ) • mix dim [CB] (outerOf dim (relA A f) (relA A g)) := by
  have hlam : -(Real.pi / (2 : ℝ) ^ (0 : Nat)) = lamCZ := by simp [lamCZ]
  rw [hlam]
  have hre : c_eval (relCom dim Q0 Q1 A CB lamCZ) (outerOf dim f g) =
      c_eval (Com.useq (Com.embedU (BaseUCom.H A)) (Com.useq (writeCell dim A CB)
        (Com.meas CB (Com.useq (Com.useq (Com.embedU (BaseUCom.X Q1))
          (Com.useq (Com.embedU (BaseUCom.controlled_Rz Q0 Q1 lamCZ))
            (Com.embedU (BaseUCom.X Q1)))) (Com.embedU (BaseUCom.X A))) Com.cskip)))
        (outerOf dim f g) := by
    simp only [relCom, fixCom, writeCell, c_eval_useq, c_eval_meas]
  rw [hre, phaseRelease_pair_cancel dim A CB hA hC hAC _
    (fun h ↦ if h Q0 && !h Q1 then (-1 : ℂ) else 1)
    (fun a b ↦ fix_phase dim Q0 Q1 h0 h1 h01 a b) f g hfr hgr ?_]
  · have hf' : update f A false CB = false := by rw [update_neq _ _ _ _ hAC.symm]; exact hfr
    have hg' : update g A false CB = false := by rw [update_neq _ _ _ _ hAC.symm]; exact hgr
    exact fresh_record_pair_mix dim CB hC (update f A false) (update g A false) hf' hg'
  · simp only [update_neq _ _ _ _ h0C, update_neq _ _ _ _ h1C, update_neq _ _ _ _ h0A,
      update_neq _ _ _ _ h1A]
    rw [hf, hg]
    cases f Q0 <;> cases f Q1 <;> cases g Q0 <;> cases g Q1 <;> norm_num

/-- the interior reverse cell at position `I ≥ 1` on a pair whose release invariant holds -/
theorem int_pair (dim off I CB : Nat) (hI : 1 ≤ I) (hd : off + 3 * (I + 1) + 2 ≤ dim)
    (hC : CB < dim) (hsep : off + 3 * (I + 1) + 2 ≤ CB) (f g : Nat → Bool)
    (hfr : f CB = false) (hgr : g CB = false)
    (hf : revPreI off I f (off + (3 * I + 2)) =
      (revPreI off I f (off + 3 * I) && !revPreI off I f (off + (3 * I + 1))))
    (hg : revPreI off I g (off + (3 * I + 2)) =
      (revPreI off I g (off + 3 * I) && !revPreI off I g (off + (3 * I + 1)))) :
    c_eval (maIntRevComAt dim off I CB) (outerOf dim f g) =
      (1 / 2 : ℂ) • mix dim [CB] (outerOf dim (revActI off I f) (revActI off I g)) := by
  simp only [maIntRevComAt, c_eval_useq]
  rw [cnot_pair dim _ _ (by omega) (by omega) (by omega),
    cnot_pair dim _ _ (by omega) (by omega) (by omega),
    cnot_pair dim _ _ (by omega) (by omega) (by omega)]
  have hfr' : revPreI off I f CB = false := by
    simp (disch := omega) only [revPreI, cxA, update_neq]; exact hfr
  have hgr' : revPreI off I g CB = false := by
    simp (disch := omega) only [revPreI, cxA, update_neq]; exact hgr
  exact relCom_pair dim (off + 3 * I) (off + (3 * I + 1)) (off + (3 * I + 2)) CB (by omega)
    (by omega) (by omega) hC (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (revPreI off I f) (revPreI off I g) hfr' hgr' hf hg

/-- the first reverse cell (position `0`) on a pair whose release invariant holds -/
theorem first_pair (dim off CB : Nat) (hd : off + 5 ≤ dim) (hC : CB < dim) (hsep : off + 5 ≤ CB)
    (f g : Nat → Bool) (hfr : f CB = false) (hgr : g CB = false)
    (hf : revPre0 off f (off + 2) = (revPre0 off f (off + 0) && !revPre0 off f (off + 1)))
    (hg : revPre0 off g (off + 2) = (revPre0 off g (off + 0) && !revPre0 off g (off + 1))) :
    c_eval (maFirstRevComAt dim off CB) (outerOf dim f g) =
      (1 / 2 : ℂ) • mix dim [CB] (outerOf dim (revAct0 off f) (revAct0 off g)) := by
  simp only [maFirstRevComAt, c_eval_useq]
  rw [cnot_pair dim _ _ (by omega) (by omega) (by omega),
    cnot_pair dim _ _ (by omega) (by omega) (by omega)]
  have hfr' : revPre0 off f CB = false := by
    simp (disch := omega) only [revPre0, cxA, update_neq]; exact hfr
  have hgr' : revPre0 off g CB = false := by
    simp (disch := omega) only [revPre0, cxA, update_neq]; exact hgr
  exact relCom_pair dim (off + 0) (off + 1) (off + 2) CB (by omega) (by omega) (by omega) hC
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (revPre0 off f) (revPre0 off g) hfr' hgr' hf hg

/-! ## §4 The reverse fold, with its record mixture -/

/-- the record wires of the first `n` reverse cells -/
def recs (CB n : Nat) : List Nat := (List.range n).map (fun k ↦ CB + k)

theorem recs_length (cb n : Nat) : (recs cb n).length = n := by simp [recs]

theorem recs_succ (CB n : Nat) : recs CB (n + 1) = recs CB n ++ [CB + n] := by
  simp [recs, List.range_succ]

theorem mem_recs (CB n q : Nat) : q ∈ recs CB n ↔ ∃ k, k < n ∧ q = CB + k := by
  simp only [recs, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩

/-- every later reverse cell avoids an earlier record wire -/
theorem ncCell_xcov (dim off J CB k q : Nat) (hcb : off + 3 * (J + 2) ≤ CB) (hk : k ≤ J)
    (hq : q < CB + k) (hq' : CB ≤ q) : XCov dim q (ncCell dim off (J + 2) CB k) := by
  apply XCov_of_avoids
  apply ncCell_avoids dim off (J + 2) CB q k (by omega)
  · intro i hi; omega
  · omega

/-- the reverse cells on a pair of labels reaching them from the cascade: `n ≤ J + 1` cells
release `n` carries into `n` fresh fair records -/
theorem rev_pair (dim off J CB : Nat) (hcb : off + 3 * (J + 2) ≤ CB) (hcd : CB + (J + 1) ≤ dim)
    (F G f g : Nat → Bool) (hF : CasProps off J F f) (hG : CasProps off J G g)
    (hfr : ∀ k, k ≤ J → F (CB + k) = false) (hgr : ∀ k, k ≤ J → G (CB + k) = false) :
    ∀ n, n ≤ J + 1 →
      c_eval ((List.range n).foldl (fun acc k ↦ Com.useq acc (ncCell dim off (J + 2) CB k))
          Com.cskip) (outerOf dim f g) =
        (1 / 2 : ℂ) ^ n • mix dim (recs CB n)
          (outerOf dim (revFold off J n f) (revFold off J n g)) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp only [List.range_zero, List.foldl_nil, pow_zero, one_smul, recs, List.map_nil, mix_nil,
      revFold_zero]
    rfl
  | succ n ih =>
    intro hn
    have hf := rev_props off J F f hF n (by omega)
    have hg := rev_props off J G g hG n (by omega)
    have hfrn : revFold off J n f (CB + n) = false := by
      rw [hf.rest _ (fun j hj ↦ by omega)]; exact hfr n (by omega)
    have hgrn : revFold off J n g (CB + n) = false := by
      rw [hg.rest _ (fun j hj ↦ by omega)]; exact hgr n (by omega)
    -- the cell on the bare pair
    have hcell : c_eval (ncCell dim off (J + 2) CB n)
        (outerOf dim (revFold off J n f) (revFold off J n g)) =
        (1 / 2 : ℂ) • mix dim [CB + n]
          (outerOf dim (revFold off J (n + 1) f) (revFold off J (n + 1) g)) := by
      rw [ncCell_eq_maCells, revFold_succ, revFold_succ]
      by_cases hnJ : n < J
      · rw [ite_eq_right (by omega), revAct_int off J n hnJ, revAct_int off J n hnJ,
          show J + 2 - 2 - n = J - n by omega]
        exact int_pair dim off (J - n) (CB + n) (by omega) (by omega) (by omega) (by omega) _ _
          hfrn hgrn (rev_release_int off J n F _ hf hnJ) (rev_release_int off J n G _ hg hnJ)
      · have hnJ' : n = J := by omega
        subst hnJ'
        rw [ite_eq_left (by omega), revAct_first, revAct_first]
        exact first_pair dim off (CB + n) (by omega) (by omega) (by omega) _ _ hfrn hgrn
          (rev_release_first off n F _ hf) (rev_release_first off n G _ hg)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, c_eval_useq,
      ih (by omega), c_eval_smul,
      cEval_mix dim _ (recs CB n) _ _ (fun q hq ↦ by
        obtain ⟨k, hk, rfl⟩ := (mem_recs CB n q).mp hq
        exact ncCell_xcov dim off J CB n (CB + k) hcb (by omega) (by omega) (by omega)) hcell,
      mix_smul, smul_smul, recs_succ, mix_append, pow_succ]

/-! ## §5 The whole adder on a pair, and on a superposition -/

theorem addNoCarryComAt_eq (dim off J CB : Nat) :
    addNoCarryComAt dim off (J + 2) CB =
      Com.useq ((List.range (J + 1)).foldl (fun acc k ↦ Com.useq acc (fpCell dim off k))
          Com.cskip)
        (Com.useq ((List.range (J + 2)).foldl (fun acc k ↦ Com.useq acc
            (Com.embedU (BaseUCom.CNOT (off + 3 * k) (off + (3 * k + 1))))) Com.cskip)
          ((List.range (J + 1)).foldl (fun acc k ↦ Com.useq acc (ncCell dim off (J + 2) CB k))
            Com.cskip)) := by
  unfold addNoCarryComAt
  rfl

/-- `gidneyAddNoCarry`'s command on a pair of labels with clean carries and clean records -/
theorem addNoCarry_pair (dim off J CB : Nat) (hcb : off + 3 * (J + 2) ≤ CB)
    (hcd : CB + (J + 1) ≤ dim) (f g : Nat → Bool)
    (hfc : ∀ j, j ≤ J + 1 → f (off + 3 * j + 2) = false)
    (hgc : ∀ j, j ≤ J + 1 → g (off + 3 * j + 2) = false)
    (hfr : ∀ k, k ≤ J → f (CB + k) = false) (hgr : ∀ k, k ≤ J → g (CB + k) = false) :
    c_eval (addNoCarryComAt dim off (J + 2) CB) (outerOf dim f g) =
      (1 / 2 : ℂ) ^ (J + 1) • mix dim (recs CB (J + 1))
        (outerOf dim (addAct off J f) (addAct off J g)) := by
  rw [addNoCarryComAt_eq, c_eval_useq, c_eval_useq, fwd_pair dim off (J + 1) (by omega),
    cas_pair dim off (J + 2) (by omega)]
  exact rev_pair dim off J CB hcb hcd f g _ _ (cas_props off J f hfc) (cas_props off J g hgc)
    hfr hgr (J + 1) le_rfl

/-- `gidneyAddNoCarry`'s command on ANY superposition of labels with clean carries and clean
records: the label action on every branch, tensored with the uniform record mixture.  No
normalisation, no distinctness of the family's labels, arbitrary spectators. -/
theorem addNoCarry_superposition {ι : Type} (dim off J CB : Nat) (hcb : off + 3 * (J + 2) ≤ CB)
    (hcd : CB + (J + 1) ≤ dim) (S : Finset ι) (α : ι → ℂ) (F : ι → Nat → Bool)
    (hc : ∀ x ∈ S, ∀ j, j ≤ J + 1 → F x (off + 3 * j + 2) = false)
    (hr : ∀ x ∈ S, ∀ k, k ≤ J → F x (CB + k) = false) :
    c_eval (addNoCarryComAt dim off (J + 2) CB) (superOf dim S α F) =
      (1 / 2 : ℂ) ^ (J + 1) • mix dim (recs CB (J + 1))
        (superOf dim S α (fun x ↦ addAct off J (F x))) := by
  classical
  let M : DensityMat dim →ₗ[ℂ] DensityMat dim :=
    { toFun := mix dim (recs CB (J + 1))
      map_add' := mix_add dim _
      map_smul' := fun c ρ ↦ by simpa only [RingHom.id_apply] using! mix_smul dim _ c ρ }
  change c_eval _ (superOf dim S α F) =
    (1 / 2 : ℂ) ^ (J + 1) • M (superOf dim S α (fun x ↦ addAct off J (F x)))
  simp only [superOf, c_eval_finset_sum, c_eval_smul, map_sum, map_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  rw [addNoCarry_pair dim off J CB hcb hcd (F x) (F y) (hc x hx) (hc y hy) (hr x hx) (hr y hy)]
  simp only [M, LinearMap.coe_mk, AddHom.coe_mk, smul_smul, mul_comm]

#verify_clean relCom_pair
#verify_clean rev_pair
#verify_clean addNoCarry_pair
#verify_clean addNoCarry_superposition

end FormalRV.Audit.Gidney2025.HoareAddNoCarryCoherent
