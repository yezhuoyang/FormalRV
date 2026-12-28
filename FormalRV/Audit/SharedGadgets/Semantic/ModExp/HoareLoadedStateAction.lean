import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedLoop
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedModExp
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedStateValue

/-!
# The scalar state recurrence from the source-pass actions

This module proves that the scalar state recurrence of the modular exponentiation is the arithmetic
of the source-pass actions. Both passes give the exact finite-register arithmetic (`pass_word_bits`,
`multiplicationAction_words`), and the complete data fold realizes the source recurrence
(`modexp_fold_words`); source-word padding is kept, so later windows read the correct
finite-register word.
-/

set_option autoImplicit false

namespace FormalRV.Audit.SharedGadgets.HoareLoadedStateAction

open scoped BigOperators
open FormalRV.Arithmetic
open FormalRV.Shor.WindowedArith
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.SharedGadgets.HoareLoadedArithmetic FormalRV.Audit.SharedGadgets.HoareLoadedLoop
  FormalRV.Audit.SharedGadgets.HoareLoadedModExp FormalRV.Audit.SharedGadgets.HoareLoadedStateValue

private theorem pass_word_bits (we wm n es src rb count e y x m pass ts : Nat)
    (T : Nat → Nat) (f : Nat → Bool) (hcover : n ≤ count * wm)
    (hsep : src + count * wm ≤ rb ∨ rb + count * wm ≤ src)
    (hre : rb + count * wm ≤ es)
    (hex : e < 2 ^ we) (hx : x < 2 ^ n)
    (hebits : ∀ i, i < we → f (es + i) = e.testBit i)
    (hsrc : ∀ i, i < count * wm → f (src + i) = y.testBit i)
    (htgt : ∀ i, i < count * wm → f (rb + i) = x.testBit i) :
    let f' := (List.range count).foldl
      (fun g k => loadedAddAction we wm n es (src + k * wm) rb
        (((2 * m + pass) * count + k) * ts) T g) f
    (∀ i, i < count * wm → f' (src + i) = y.testBit i) ∧
    (∀ i, i < count * wm →
      f' (rb + i) = (updateN n we wm x y e m pass count ts T).testBit i) ∧
    (∀ i, i < we → f' (es + i) = e.testBit i) := by
  have hd : decodeReg (fun i => rb + i) n f = x := by
    rw [FormalRV.Arithmetic.decodeReg_eq_mod_of_testBit _ _ _ _
      (fun i hi => htgt i (hi.trans_le hcover)), Nat.mod_eq_of_lt hx]
  have hf := loaded_fold_values we wm n es src rb count e y
    (fun k => ((2 * m + pass) * count + k) * ts) T
    (by intros; omega)
    (by
      intro k hk i hi
      have hki : k * wm + i < count * wm := by nlinarith
      rcases hsep with hsep | hsep <;> omega)
    f hex hebits hsrc
  rw [hd] at hf
  change _ = (fun q => if rb ≤ q ∧ q < rb + n then
    (updateN n we wm x y e m pass count ts T).testBit (q - rb) else f q) at hf
  dsimp only
  rw [hf]
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [ite_eq_right (by rcases hsep with h | h <;> omega)]
    exact hsrc i hi
  · intro i hi
    by_cases hin : i < n
    · rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · rw [ite_eq_right (by omega), htgt i hi]
      have hu : updateN n we wm x y e m pass count ts T < 2 ^ n :=
        Nat.mod_lt _ (Nat.two_pow_pos n)
      rw [Nat.testBit_eq_false_of_lt (hx.trans_le
          (Nat.pow_le_pow_right (by decide) (by omega : n ≤ i))),
        Nat.testBit_eq_false_of_lt (hu.trans_le
          (Nat.pow_le_pow_right (by decide) (by omega : n ≤ i)))]
  · intro i hi
    rw [ite_eq_right (by omega)]
    exact hebits i hi

/-- Both actual source passes give the exact finite-register arithmetic in the
authored geMulP/geMulW expressions, including the zero padding read by later windows. -/
theorem multiplicationAction_words (we wm n pb wb eb m count ts e x y : Nat)
    (T : Nat → Nat) (f : Nat → Bool) (hcover : n ≤ count * wm)
    (hpw : pb + count * wm ≤ wb) (hwe : wb + count * wm ≤ eb + m * we)
    (he : e < 2 ^ we) (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (hpb : ∀ i, i < count * wm → f (pb + i) = x.testBit i)
    (hwb : ∀ i, i < count * wm → f (wb + i) = y.testBit i)
    (heb : ∀ i, i < we → f (eb + m * we + i) = e.testBit i) :
    (∀ i, i < count * wm → multiplicationAction we wm n pb wb eb m count ts T f (pb + i) =
      (mulPN n we wm x y e m count ts T).testBit i) ∧
    (∀ i, i < count * wm → multiplicationAction we wm n pb wb eb m count ts T f (wb + i) =
      (mulWN n we wm x y e m count ts T).testBit i) := by
  have hpe : pb + count * wm ≤ eb + m * we := by omega
  have horder : pb ≤ wb := by omega
  by_cases hm : m % 2 = 0
  · have hm' : (m + 1) % 2 = 1 := by omega
    have ha : activeBase pb wb m = pb := by simp [activeBase, hm]
    have hb : activeBase pb wb (m + 1) = wb := by
      simp [activeBase, hm', Nat.add_sub_of_le horder]
    have hfirst := pass_word_bits we wm n (eb + m * we) pb wb count e x y m 0 ts T f
      hcover (Or.inl hpw) hwe he hy heb hpb hwb
    have hsecond := pass_word_bits we wm n (eb + m * we) wb pb count e
      (updateN n we wm y x e m 0 count ts T) x m 1 ts T
      ((List.range count).foldl (fun g k => loadedAddAction we wm n (eb + m * we)
        (pb + k * wm) wb (((2 * m + 0) * count + k) * ts) T g) f)
      hcover (Or.inr hpw) hpe he hx
      hfirst.2.2 hfirst.2.1 hfirst.1
    simpa only [multiplicationAction, ha, hb, mulPN, mulWN, hm, ite_true] using
      And.intro hsecond.2.1 hsecond.1
  · have hm0 : m % 2 = 1 := by omega
    have hm' : (m + 1) % 2 = 0 := by omega
    have ha : activeBase pb wb m = wb := by
      simp [activeBase, hm0, Nat.add_sub_of_le horder]
    have hb : activeBase pb wb (m + 1) = pb := by simp [activeBase, hm']
    have hfirst := pass_word_bits we wm n (eb + m * we) wb pb count e y x m 0 ts T f
      hcover (Or.inr hpw) hpe he hx heb hwb hpb
    have hsecond := pass_word_bits we wm n (eb + m * we) pb wb count e
      (updateN n we wm x y e m 0 count ts T) y m 1 ts T
      ((List.range count).foldl (fun g k => loadedAddAction we wm n (eb + m * we)
        (wb + k * wm) pb (((2 * m + 0) * count + k) * ts) T g) f)
      hcover (Or.inl hpw) hwe he hy
      hfirst.2.2 hfirst.2.1 hfirst.1
    simpa only [multiplicationAction, ha, hb, mulPN, mulWN, hm, ite_false] using
      And.intro hsecond.1 hsecond.2.1

#verify_clean multiplicationAction_words

/-- The complete actual data fold realizes the source recurrence for every
physical exponent word, retaining padding on both arithmetic registers. -/
theorem modexp_fold_words (we wm n pb wb eb r count ts e x y : Nat)
    (T : Nat → Nat) (f : Nat → Bool) (hcover : n ≤ count * wm)
    (hpw : pb + count * wm ≤ wb) (hwe : wb + count * wm ≤ eb)
    (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (hpb : ∀ i, i < count * wm → f (pb + i) = x.testBit i)
    (hwb : ∀ i, i < count * wm → f (wb + i) = y.testBit i) :
    (∀ i, i < r * we → f (eb + i) = e.testBit i) →
    let f' := (List.range r).foldl
      (fun g m => multiplicationAction we wm n pb wb eb m count ts T g) f
    (∀ i, i < count * wm → f' (pb + i) =
      (stateN n we wm x y e count ts T r % 2 ^ n).testBit i) ∧
    (∀ i, i < count * wm → f' (wb + i) =
      (stateN n we wm x y e count ts T r / 2 ^ n).testBit i) := by
  induction r with
  | zero =>
      intro _
      have hzero := state_zero_words n we wm x y e count ts T hx
      simpa only [List.range_zero, List.foldl_nil, hzero.1, hzero.2] using And.intro hpb hwb
  | succ r ih =>
      intro hexp
      have hprev := ih (fun i hi => hexp i (by nlinarith))
      let G := (List.range r).foldl
        (fun g m => multiplicationAction we wm n pb wb eb m count ts T g) f
      have hE : ∀ i, i < we → G (eb + r * we + i) =
          ((e >>> (r * we)) % 2 ^ we).testBit i := by
        intro i hi
        dsimp only [G]
        rw [modexp_fold_off we wm n pb wb eb count ts (eb + r * we + i) r T
          (by omega) (by omega) (by omega)]
        rw [show eb + r * we + i = eb + (r * we + i) by omega,
          hexp (r * we + i) (by nlinarith), Nat.testBit_mod_two_pow]
        simp only [hi, decide_true, Bool.true_and, Nat.testBit_shiftRight, Nat.add_comm]
      have hbound := state_bound n we wm x y e count ts r T hx hy
      have hp : stateN n we wm x y e count ts T r % 2 ^ n < 2 ^ n :=
        Nat.mod_lt _ (Nat.two_pow_pos n)
      have hw : stateN n we wm x y e count ts T r / 2 ^ n < 2 ^ n :=
        (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)).2 hbound
      have hnext := multiplicationAction_words we wm n pb wb eb r count ts
        ((e >>> (r * we)) % 2 ^ we)
        (stateN n we wm x y e count ts T r % 2 ^ n)
        (stateN n we wm x y e count ts T r / 2 ^ n) T G hcover hpw (by omega)
        (Nat.mod_lt _ (Nat.two_pow_pos we)) hp hw hprev.1 hprev.2 hE
      have hword := step_words n we wm (stateN n we wm x y e count ts T r) e r count ts T
      simpa only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        stateN, hword.1, hword.2] using hnext

#verify_clean modexp_fold_words

end FormalRV.Audit.SharedGadgets.HoareLoadedStateAction
