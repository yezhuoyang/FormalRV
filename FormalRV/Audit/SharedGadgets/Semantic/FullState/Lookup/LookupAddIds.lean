import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LookupAddWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Arithmetic.RunwayAdd
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.PowerProductRelease
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.QromChain

/-!
# The words along the three rows of `gLaRunwayAt`

This module computes the words of `gLaRunwayAt` along its three rows: the lookup's word is the entry
XORed into the cleared position wires (`la_x1_eq`), the runway add admits it (`la_A1`, `la_A2`), and
its sum is the source's `runwayLookupAdd` (`la_sum_eq`).
-/

set_option autoImplicit false

/-! ### `gLaRunwayAt`: the words along its three rows -/

namespace FormalRV.Audit.SharedGadgets.FullState

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract

section LAIds

variable {dim W g L P rb ob w ab anc pl ph ctrl cb tOff : Nat} {T : Nat → Nat}

theorem laPre_zero (G : LAGeom dim W g L P rb ob w ab anc pl ph ctrl cb) (z q : Nat)
    (h : (cb ≤ q ∧ q < cb + laM w W) ∨ (anc ≤ q ∧ q < anc + w) ∨
      (pl ≤ q ∧ q < pl + 2 ^ (w / 2)) ∨ (ph ≤ q ∧ q < ph + 2 ^ (w - w / 2)) ∨
      (ob ≤ q ∧ q < ob + P * (L + 1))) :
    (laPreN P L ob w anc pl ph ctrl cb W z).testBit q = false := by
  have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := G
  have := Nat.two_pow_pos (w / 2)
  have := Nat.two_pow_pos (w - w / 2)
  rcases h with h | h | h | h | h <;>
    simp (disch := omega) only [laPreN, laClrN, testBit_setRegN_out, testBit_setRegN_in,
      Nat.zero_testBit]

theorem laPre_ctrl (G : LAGeom dim W g L P rb ob w ab anc pl ph ctrl cb) (z : Nat) :
    (laPreN P L ob w anc pl ph ctrl cb W z).testBit ctrl = true := by
  have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := G
  have := Nat.two_pow_pos (w / 2)
  have := Nat.two_pow_pos (w - w / 2)
  simp (disch := omega) only [laPreN, laClrN, testBit_setRegN_out, testBit_setRegN_in,
    Nat.sub_self]
  rfl

theorem laPre_keep (G : LAGeom dim W g L P rb ob w ab anc pl ph ctrl cb) (z q : Nat)
    (h : q < ob ∨ (ob + P * (L + 1) ≤ q ∧ q < anc) ∨
      (anc + w ≤ q ∧ q < pl) ∨ (pl + 2 ^ (w / 2) ≤ q ∧ q < ph) ∨
      (ph + 2 ^ (w - w / 2) ≤ q ∧ q < ctrl) ∨ (ctrl < q ∧ q < cb) ∨ cb + laM w W ≤ q) :
    (laPreN P L ob w anc pl ph ctrl cb W z).testBit q = z.testBit q := by
  have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := G
  have := Nat.two_pow_pos (w / 2)
  have := Nat.two_pow_pos (w - w / 2)
  simp (disch := omega) only [laPreN, laClrN, testBit_setRegN_out]

theorem la_pos_band (G : LAGeom dim W g L P rb ob w ab anc pl ph ctrl cb) {i : Nat} (hi : i < W) :
    ob ≤ posWireN ob 1 g (L + 1) i ∧
      posWireN ob 1 g (L + 1) i + 1 ≤ ob + P * (L + 1) :=
  la_pos_lt G.hg G.hgL (by have := G.hWP; omega)

/-- the lookup's word: the entry XORed into the cleared position wires -/
theorem la_x1_eq (G : LAGeom dim W g L P rb ob w ab anc pl ph ctrl cb) (z : Nat) :
    laX1 P L g ob w W ab anc pl ph ctrl tOff cb T z =
      posXorN ob 1 g (L + 1) (laPreN P L ob w anc pl ph ctrl cb W z)
        (T (tOff + getRegN z ab w)) W := by
  have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := G
  have := Nat.two_pow_pos (w / 2)
  have := Nat.two_pow_pos (w - w / 2)
  have hM : laM w W = 2 ^ w - 1 + (W + pprM (w / 2) + pprM (w - w / 2)) := rfl
  have hga : getRegN (laPreN P L ob w anc pl ph ctrl cb W z) ab w = getRegN z ab w :=
    getRegN_congr (fun j hj ↦ laPre_keep G z _ (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  have hv : bitN (laPreN P L ob w anc pl ph ctrl cb W z) ctrl *
      T (tOff + 0 + getRegN (laPreN P L ob w anc pl ph ctrl cb W z) ab w) =
      T (tOff + getRegN z ab w) := by
    unfold bitN
    rw [laPre_ctrl G z, hga, Nat.add_zero]
    simp
  have e1 : setRegN (laPreN P L ob w anc pl ph ctrl cb W z) anc w 0 =
      laPreN P L ob w anc pl ph ctrl cb W z :=
    setRegN_zero_self (fun S hS ↦ laPre_zero G z _ (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  unfold laX1 uqQN
  rw [hv, e1]
  exact setRegN_zero_self (fun S hS ↦ by
    rw [testBit_posXorN_off _ _ _ _ _ _ W _ (fun i hi he ↦ by
      have := la_pos_band G hi; omega)]
    exact laPre_zero G z _ (Or.inl ⟨by omega, by omega⟩))

theorem la_A1 (G : LAGeom dim W g L P rb ob w ab anc pl ph ctrl cb) (z : Nat) :
    uqPreN anc cb w (laPreN P L ob w anc pl ph ctrl cb W z) =
      laPreN P L ob w anc pl ph ctrl cb W z := by
  have hM : laM w W = 2 ^ w - 1 + (W + pprM (w / 2) + pprM (w - w / 2)) := rfl
  have e1 : setRegN (laPreN P L ob w anc pl ph ctrl cb W z) anc w 0 =
      laPreN P L ob w anc pl ph ctrl cb W z :=
    setRegN_zero_self (fun S hS ↦ laPre_zero G z _ (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  have e2 : setRegN (laPreN P L ob w anc pl ph ctrl cb W z) cb (2 ^ w - 1) 0 =
      laPreN P L ob w anc pl ph ctrl cb W z :=
    setRegN_zero_self (fun S hS ↦ laPre_zero G z _ (Or.inl ⟨by omega, by omega⟩))
  unfold uqPreN
  rw [e1, e2]

theorem la_A2 (G : LAGeom dim W g L P rb ob w ab anc pl ph ctrl cb) (z : Nat) :
    rwClearN P L ob (laX1 P L g ob w W ab anc pl ph ctrl tOff cb T z) =
      laX1 P L g ob w W ab anc pl ph ctrl tOff cb T z := by
  rw [la_x1_eq G z]
  unfold rwClearN
  apply Nat.eq_of_testBit_eq
  intro q
  by_cases hq : ∃ k, k < P ∧ q = ob + L + (L + 1) * k
  · obtain ⟨k, hk, rfl⟩ := hq
    have h1 : (L + 1) * k + (L + 1) ≤ (L + 1) * P := by
      have := Nat.mul_le_mul_left (L + 1) (show k + 1 ≤ P by omega)
      rw [Nat.mul_add, Nat.mul_one] at this; exact this
    have e : P * (L + 1) = (L + 1) * P := Nat.mul_comm _ _
    rw [setRegSN_at (Nat.succ_pos L) hk, Nat.zero_testBit,
      testBit_posXorN_off _ _ _ _ _ _ W _ (fun i _ he ↦ la_pos_ne_carry G.hg G.hgL he.symm)]
    exact (laPre_zero G z _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))).symm
  · push Not at hq
    rw [setRegSN_off (Nat.succ_pos L) hq]

/-- the runway add's sum is the source's `runwayLookupAdd` -/
theorem la_sum_eq (G : LAGeom dim W g L P rb ob w ab anc pl ph ctrl cb) (z : Nat)
    (hY : T (tOff + getRegN z ab w) < 2 ^ W) :
    rwSumSO L rb ob (laX1 P L g ob w W ab anc pl ph ctrl tOff cb T z) P =
      rlaN P L g (getRegN z rb (P * L)) (T (tOff + getRegN z ab w)) := by
  have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := G
  have := Nat.two_pow_pos (w / 2)
  have := Nat.two_pow_pos (w - w / 2)
  have hinj : PosInj ob 1 g (L + 1) W := la_posInj hg hgL
  rw [la_x1_eq G z]
  unfold rwSumSO rlaN
  congr 1
  apply List.map_congr_left
  intro k hk
  have hk' := List.mem_range.mp hk
  have h1 : k * L + L ≤ P * L := by
    have := Nat.mul_le_mul_right L (show k + 1 ≤ P by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  have h2 : (L + 1) * k + (L + 1) ≤ (L + 1) * P := by
    have := Nat.mul_le_mul_left (L + 1) (show k + 1 ≤ P by omega)
    rw [Nat.mul_add, Nat.mul_one] at this; exact this
  have e2 : P * (L + 1) = (L + 1) * P := Nat.mul_comm _ _
  have e3 : k * (L + 1) = (L + 1) * k := Nat.mul_comm _ _
  have hrun : getRegN (posXorN ob 1 g (L + 1) (laPreN P L ob w anc pl ph ctrl cb W z)
      (T (tOff + getRegN z ab w)) W) (rb + k * L) L =
      getRegN z rb (P * L) / 2 ^ (k * L) % 2 ^ L := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [testBit_getRegN, Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow,
      Nat.testBit_shiftRight, testBit_getRegN]
    by_cases hj : j < L
    · rw [testBit_posXorN_off _ _ _ _ _ _ W _ (fun i hi he ↦ by
        have := la_pos_band G hi; omega), laPre_keep G z _ (Or.inl (by omega))]
      simp [hj, show k * L + j < P * L by omega, Nat.add_assoc]
    · simp [hj]
  have hadd : getRegN (posXorN ob 1 g (L + 1) (laPreN P L ob w anc pl ph ctrl cb W z)
      (T (tOff + getRegN z ab w)) W) (ob + k * (L + 1)) L =
      T (tOff + getRegN z ab w) / 2 ^ (k * g) % 2 ^ g := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [testBit_getRegN, Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow,
      Nat.testBit_shiftRight]
    by_cases hjL : j < L
    · have hzero : (laPreN P L ob w anc pl ph ctrl cb W z).testBit
          (ob + k * (L + 1) + j) = false :=
        laPre_zero G z _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
      by_cases hjg : j < g
      · have hpos : ob + k * (L + 1) + j =
            posWireN ob 1 g (L + 1) (k * g + j) := by
          rw [la_pos_seg _ _ _ _ _ hjg]; ring
        by_cases hiW : k * g + j < W
        · rw [hpos, testBit_posXorN_at _ _ _ _ _ _ W _ hinj hiW, ← hpos, hzero]
          simp [hjL, hjg]
        · have hoff : ∀ i, i < W → ob + k * (L + 1) + j ≠ posWireN ob 1 g
              (L + 1) i := fun i hi he ↦ by
            have := la_pos_at (i := i) (k := k) (j := j) hg hgL (by omega)
              (by rw [← he]; ring)
            omega
          rw [testBit_posXorN_off _ _ _ _ _ _ W _ hoff, hzero]
          have hb : (T (tOff + getRegN z ab w)).testBit (k * g + j) = false :=
            Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hY
              (Nat.pow_le_pow_right (by decide) (by omega)))
          simp [hb]
      · have hoff : ∀ i, i < W → ob + k * (L + 1) + j ≠ posWireN ob 1 g
            (L + 1) i := fun i hi he ↦ by
          have := la_pos_at (i := i) (k := k) (j := j) hg hgL (by omega) (by rw [← he]; ring)
          omega
        rw [testBit_posXorN_off _ _ _ _ _ _ W _ hoff, hzero]
        simp [hjg]
    · simp [hjL, show ¬ j < g by omega]
  unfold rwTermO
  rw [hrun, hadd]

#verify_clean la_x1_eq
#verify_clean la_A2
#verify_clean la_sum_eq

end LAIds

end FormalRV.Audit.SharedGadgets.FullState
