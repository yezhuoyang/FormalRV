import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.ModExpWords
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedStateAction
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareModExpError
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Top.Prefix

/-!
# The full-state rows' mod-exp output is the production reference family

The success bound of GE2021 is stated on the production reference state, the production inverse QFT
`giqftMat` applied to the arithmetic family. This module proves that the mod-exp row's output on the
prepared state is that family term for term: each output word is the production label
`HoareModExpError.actualFamily` of the same seed, with the same amplitude (`top_word_actual`, from the
production `modexp_fold_words` and `modexp_fold_off`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## The rows' state is the production reference state

The success bound of GE2021 (`iqft_pure_bound_of_requires`) is stated on the production
reference `iqftKet = giqftMat * arithmeticKet`. The mod-exp row's output on the prepared state
is `arithmeticKet` term for term: each output word is the production label `actualFamily` of the
same seed (`top_word_actual`, from the production `modexp_fold_words`/`modexp_fold_off`), with the
same amplitude. -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.QParamSpec (writeBits)
open FormalRV.Audit.GidneyEkera2021
open GEWordContract
open Matrix

theorem writeBits_one_apply (a v n : Nat) (f : Nat → Bool) (q : Nat) :
    writeBits (strideWires a 1 n) v f q = if a ≤ q ∧ q < a + n then v.testBit (q - a) else f q := by
  by_cases h : a ≤ q ∧ q < a + n
  · rw [ite_eq_left h]
    have e : q = a + 1 * (q - a) := by omega
    rw [e, writeBits_stride_at a 1 v (by decide) n f (q - a) (by omega)]
    congr 1; omega
  · rw [ite_eq_right h]
    exact writeBits_stride_off a 1 v n f q (fun i hi he ↦ h ⟨by omega, by omega⟩)

theorem topU4_bit (bits N pb wb xw n ctrl e j j' q : Nat) :
    (topU4 bits N pb wb xw n ctrl e j j').testBit q =
      if ctrl ≤ q ∧ q < ctrl + 1 then true
      else if xw ≤ q ∧ q < xw + n then e.testBit (q - xw)
      else if wb ≤ q ∧ q < wb + bits then (j' * N).testBit (q - wb)
      else if pb ≤ q ∧ q < pb + bits then (1 + j * N).testBit (q - pb) else false := by
  unfold topU4
  simp only [testBit_setRegN, Nat.zero_testBit]
  split_ifs <;> first | rfl | (simp; omega) | simp_all

theorem getRegN_eq_of_bits {x b n v : Nat} (hv : v < 2 ^ n)
    (h : ∀ i, i < n → x.testBit (b + i) = v.testBit i) : getRegN x b n = v := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_getRegN]
  by_cases hi : i < n
  · simp [hi, h i hi]
  · have hp : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    simp [hi, Nat.testBit_lt_two_pow (by omega : v < 2 ^ i)]

/-- each mod-exp output word is the production label of its seed -/
theorem top_word_actual {dim bits cm N g gInv wE wM nA nM nW tSize pb wb az nZ xw ctrl cb MR : Nat}
    (T : Nat → Nat) (hN : 1 < N) (hcap : N * 2 ^ cm ≤ 2 ^ bits) (hcover : bits ≤ nW * wM)
    (hnw : nW * wM ≤ 2 * bits + 1) (hpw : pb + (2 * bits + 1) ≤ wb)
    (hwz : wb + (2 * bits + 1) ≤ az) (hze : az + nZ ≤ xw) (hxc : xw + nM * wE ≤ ctrl)
    (hcc : ctrl < cb) (e j j' : Nat) (he : e < 2 ^ (nM * wE)) (hj : j < 2 ^ cm)
    (hj' : j' < 2 ^ cm) :
    word dim (setRegN (meQN T bits pb wb az nZ ctrl xw nM wE wM nW tSize
        (topU4 bits N pb wb xw (nM * wE) ctrl e j j')) cb MR 0) =
      f_to_vec dim (HoareModExpError.actualFamily bits cm N g gInv wE wM nA nM nW tSize pb wb xw
        (nM * wE) nM T (FormalRV.Framework.update (fun _ ↦ false) ctrl true)
        ((⟨e, he⟩, ⟨j, hj⟩), ⟨j', hj'⟩)) := by
  set n := nM * wE
  set U := topU4 bits N pb wb xw n ctrl e j j' with hU
  have hjN : (j + 1) * N ≤ 2 ^ bits := le_trans (Nat.mul_le_mul_right N hj) (by linarith)
  have hj'N : (j' + 1) * N ≤ 2 ^ bits := le_trans (Nat.mul_le_mul_right N hj') (by linarith)
  have hx : 1 + j * N < 2 ^ bits := by rw [Nat.add_mul, Nat.one_mul] at hjN; omega
  have hy : j' * N < 2 ^ bits := by rw [Nat.add_mul, Nat.one_mul] at hj'N; omega
  have hUb := fun q ↦ topU4_bit bits N pb wb xw n ctrl e j j' q
  have gP : getRegN U pb bits = 1 + j * N := getRegN_eq_of_bits hx (fun i hi ↦ by
    rw [hUb, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1; omega)
  have gW : getRegN U wb bits = j' * N := getRegN_eq_of_bits hy (fun i hi ↦ by
    rw [hUb, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1; omega)
  have gE : getRegN U xw n = e := getRegN_eq_of_bits he (fun i hi ↦ by
    rw [hUb, ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1; omega)
  set S := meSN T bits pb wb xw nM wE wM nW tSize nM U with hS
  have hSv : S = HoareLoadedStateValue.stateN bits wE wM (1 + j * N) (j' * N) e nW tSize T nM := by
    rw [hS, meSN, gP, gW, gE]
  -- the production seed, bit by bit
  set bg : Nat → Bool := FormalRV.Framework.update (fun _ ↦ false) ctrl true with hbg
  have hbg1 : ∀ q, bg q = decide (q = ctrl) := fun q ↦ by
    by_cases h : q = ctrl
    · subst h; simp [hbg, FormalRV.Framework.update_eq]
    · simp [hbg, FormalRV.Framework.update_neq _ _ _ _ h, h]
  set f0 := HoareLoadedNormalization.twoCosetBasis bits cm N pb wb xw n bg (fun _ ↦ 1) (fun _ ↦ 0)
    ((⟨e, he⟩, ⟨j, hj⟩), ⟨j', hj'⟩) with hf0
  have hf0b : ∀ q, f0 q = if wb ≤ q ∧ q < wb + bits then (j' * N).testBit (q - wb)
      else if pb ≤ q ∧ q < pb + bits then (1 + j * N).testBit (q - pb)
      else if xw ≤ q ∧ q < xw + n then e.testBit (q - xw) else decide (q = ctrl) := by
    intro q
    rw [hf0, HoareLoadedNormalization.twoCosetBasis, writeBits_one_apply, writeBits_one_apply,
      writeBits_one_apply, hbg1, Nat.zero_add]
  have hpb : ∀ i, i < nW * wM → f0 (pb + i) = (1 + j * N).testBit i := by
    intro i hi
    rw [hf0b, ite_eq_right (by omega)]
    by_cases hib : i < bits
    · rw [ite_eq_left (by omega)]; congr 1; omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))]
      simp; omega
  have hwb : ∀ i, i < nW * wM → f0 (wb + i) = (j' * N).testBit i := by
    intro i hi
    by_cases hib : i < bits
    · rw [hf0b, ite_eq_left (by omega)]; congr 1; omega
    · rw [hf0b, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega)))]
      simp; omega
  have hexp : ∀ i, i < nM * wE → f0 (xw + i) = e.testBit i := by
    intro i hi
    rw [hf0b, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1; omega
  have hfold := HoareLoadedStateAction.modexp_fold_words wE wM bits pb wb xw nM nW tSize e
    (1 + j * N) (j' * N) T f0 hcover (by omega) (by omega) hx hy hpb hwb hexp
  unfold word
  apply f_to_vec_congr
  intro q hq
  rw [HoareModExpError.actualFamily, HoareModExpError.initial_family bits cm N g gInv wE nA nM
    pb wb xw n bg hN (by omega)]
  change _ = ((List.range nM).foldl
    (fun g m ↦ HoareLoadedModExp.multiplicationAction wE wM bits pb wb xw m nW tSize T g) f0) q
  have hQ : (setRegN (meQN T bits pb wb az nZ ctrl xw nM wE wM nW tSize U) cb MR 0).testBit q =
      if cb ≤ q ∧ q < cb + MR then false
      else if wb ≤ q ∧ q < wb + bits then (S / 2 ^ bits).testBit (q - wb)
      else if pb ≤ q ∧ q < pb + bits then (S % 2 ^ bits).testBit (q - pb)
      else if ctrl ≤ q ∧ q < ctrl + 1 then true
      else if az ≤ q ∧ q < az + nZ then false
      else if wb + bits ≤ q ∧ q < wb + bits + (bits + 1) then false
      else if pb + bits ≤ q ∧ q < pb + bits + (bits + 1) then false
      else U.testBit q := by
    simp only [meQN, maClrN, testBit_setRegN, Nat.zero_testBit]
    split_ifs <;> first | rfl | simp_all | omega
  rw [hQ]
  by_cases h1 : cb ≤ q ∧ q < cb + MR
  · rw [ite_eq_left h1, HoareLoadedModExp.modexp_fold_off wE wM bits pb wb xw nW tSize q nM T
      (by omega) (by omega) (by omega), hf0b, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    simp; omega
  rw [ite_eq_right h1]
  by_cases h2 : wb ≤ q ∧ q < wb + bits
  · rw [ite_eq_left h2, hSv]
    have := hfold.2 (q - wb) (by omega)
    rw [show wb + (q - wb) = q by omega] at this
    rw [this]
  rw [ite_eq_right h2]
  by_cases h3 : pb ≤ q ∧ q < pb + bits
  · rw [ite_eq_left h3, hSv]
    have := hfold.1 (q - pb) (by omega)
    rw [show pb + (q - pb) = q by omega] at this
    rw [this]
  rw [ite_eq_right h3, HoareLoadedModExp.modexp_fold_off wE wM bits pb wb xw nW tSize q nM T
    (by omega) h3 h2, hf0b, ite_eq_right h2, ite_eq_right h3]
  by_cases h4 : ctrl ≤ q ∧ q < ctrl + 1
  · rw [ite_eq_left h4, ite_eq_right (by omega)]; simp; omega
  rw [ite_eq_right h4]
  by_cases h5 : az ≤ q ∧ q < az + nZ
  · rw [ite_eq_left h5, ite_eq_right (by omega)]; simp; omega
  rw [ite_eq_right h5]
  by_cases h6 : wb + bits ≤ q ∧ q < wb + bits + (bits + 1)
  · rw [ite_eq_left h6, ite_eq_right (by omega)]; simp; omega
  rw [ite_eq_right h6]
  by_cases h7 : pb + bits ≤ q ∧ q < pb + bits + (bits + 1)
  · rw [ite_eq_left h7, ite_eq_right (by omega)]; simp; omega
  rw [ite_eq_right h7, hUb, ite_eq_right h4]
  by_cases h8 : xw ≤ q ∧ q < xw + n
  · rw [ite_eq_left h8, ite_eq_left h8]
  · rw [ite_eq_right h8, ite_eq_right h8, ite_eq_right h2, ite_eq_right h3]; simp; omega

#verify_clean top_word_actual

end GEFullStatePilot
