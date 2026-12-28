import FormalRV.Audit.IonQ.Semantic.Compilation.Run.ModArith
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.SquareSub

/-!
# The square-subtract modulo `p = 2^n − K`

`SquareSub.squareSub_run` gives the target after `iqSquareSub` as a function of bits
(`squareSubVal`).  This module reads it modulo `p = 2^n − K`: outside the failure sets it names,
the target loses the square of the argument.

* `CDigExact`, `cdigVal_zmod`, `CDigsExact`, `cdigsVal_zmod`: the positioned wrap digits add the
  signed digits times the addend's truncations;
* `AccExact`, `accVal_int`, `HsExact`, `hsVal_int`, `ChainOk`, `chainVal_int`, `cmH_int`: `H` is the
  signed sum of the bits of `S` that the digits push past the top;
* `GExact`, `gVal_int`, `cmG_int`: `G` is the constant's signed digits times `H`;
* `split_zmod`, `CmExact`, `cmVal_zmod`: `iqAddCMinus` subtracts `K·S` when the five signed digits
  spell `K`;
* `shift_zmod`, `SqLowExact`, `sqLow_zmod`, `SqHighExact`, `sqHigh_zmod`, `SqCrossExact`,
  `sqCross_zmod`: the three parts add `(2^h − 1)·L²` and `(2^h − K)·M²` and subtract
  `2^h·(L + M)²`, `L` and `M` the argument's halves;
* `SquareSubExact`, `squareSub_zmod`: **the target loses `X²` modulo `p`**, for `n` even.

The failure sets are the approximate arithmetic's, which the paper's failure rate bounds.
-/

set_option autoImplicit false

namespace FormalRV.Audit.IonQ.Compilation.Run

open FormalRV.Audit.Shared.WordContract (setRegN)

/-- When a positioned digit is exact: its wrap addition, or its wrap subtraction. -/
def CDigExact (sg n kap K d X T : Nat) : Prop :=
  if sg = 0 then WrapExact (n - d) kap d K X T else WrapSubExact (n - d) kap d K X T

/-- **A positioned digit adds or subtracts the addend's low `n − d` bits at `2^d`** modulo
`2^n − K`, when exact. -/
theorem cdigVal_zmod {sg n kap K d X T : Nat} (hd : d ≤ n) (hK : K ≤ 2 ^ n)
    (h : CDigExact sg n kap K d X T) :
    ((cdigVal sg n kap K d X T : ℕ) : ZMod (2 ^ n - K)) =
      T + (dSign sg : ZMod (2 ^ n - K)) * 2 ^ d * (X % 2 ^ (n - d) : ℕ) := by
  unfold cdigVal dSign
  unfold CDigExact at h
  by_cases hs : sg = 0
  · rw [ite_eq_left hs] at h
    rw [ite_eq_left hs, ite_eq_left hs, wrapVal_zmod (by omega) hK h]; push_cast; ring
  · rw [ite_eq_right hs] at h
    rw [ite_eq_right hs, ite_eq_right hs, wrapSubVal_zmod (by omega) hK h]; push_cast; ring

/-- When the first `k` positioned digits are exact, each on the target the digits before leave. -/
def CDigsExact (sg t : Nat → Nat) (n kap K X : Nat) : Nat → Nat → Prop
  | 0, _ => True
  | k + 1, T => CDigsExact sg t n kap K X k T ∧
      CDigExact (sg k) n kap K (t k) X (cdigsVal sg t n kap K X k T)

/-- **The positioned digits add the signed digits times the addend's truncations** modulo
`2^n − K`, when exact. -/
theorem cdigsVal_zmod {sg t : Nat → Nat} {n kap K X : Nat} (ht : ∀ k, t k ≤ n)
    (hK : K ≤ 2 ^ n) : ∀ k T, CDigsExact sg t n kap K X k T →
      ((cdigsVal sg t n kap K X k T : ℕ) : ZMod (2 ^ n - K)) = T +
        ∑ j ∈ Finset.range k, (dSign (sg j) : ZMod (2 ^ n - K)) * 2 ^ t j *
          (X % 2 ^ (n - t j) : ℕ)
  | 0, T, _ => by simp [cdigsVal]
  | k + 1, T, ⟨h1, h2⟩ => by
      show ((cdigVal (sg k) n kap K (t k) X (cdigsVal sg t n kap K X k T) : ℕ) :
        ZMod (2 ^ n - K)) = _
      rw [cdigVal_zmod (ht k) hK h2, cdigsVal_zmod ht hK k T h1, Finset.sum_range_succ]
      ring

/-! ## The constant times `S`: the registers `H` and `G` -/

/-- When an accumulating step is exact: the window holds `Y`, and a subtraction does not borrow. -/
def AccExact (sg w rr X Y : Nat) : Prop := Y < 2 ^ (w + rr) ∧ (sg = 0 ∨ X % 2 ^ w ≤ Y)

/-- **An accumulating step adds or subtracts the slice**, when exact. -/
theorem accVal_int {sg w rr X Y : Nat} (h : AccExact sg w rr X Y) :
    (accVal sg w rr X Y : ℤ) = Y + dSign sg * (X % 2 ^ w : ℕ) := by
  obtain ⟨hY, h⟩ := h
  unfold accVal dSign
  by_cases hs : sg = 0
  · rw [ite_eq_left hs, ite_eq_left hs]; push_cast; ring
  · rw [ite_eq_right hs, ite_eq_right hs]
    have hX : X % 2 ^ w ≤ Y := h.resolve_left hs
    unfold cmplN
    rw [Nat.mod_eq_of_lt hY]
    generalize X % 2 ^ w = x at hX ⊢
    generalize 2 ^ (w + rr) = N at hY ⊢
    rw [Nat.mod_eq_of_lt (by omega : x + (N - 1 - Y) < N)]
    omega

/-- When a digit's step on `H` is exact: the digit is at `0`, or its accumulation is exact. -/
def HsExact (sg d n hw S H : Nat) : Prop := d = 0 ∨ AccExact sg d (hw - d) (S >>> (n - d)) H

/-- **A digit at `d` adds or subtracts the top `d` bits of `S` into `H`**, when exact. -/
theorem hsVal_int {sg d n hw S H : Nat} (hS : S < 2 ^ n) (hd : d ≤ n)
    (h : HsExact sg d n hw S H) :
    (hsVal sg d n hw S H : ℤ) = H + dSign sg * (S / 2 ^ (n - d) : ℕ) := by
  unfold hsVal
  by_cases h0 : d = 0
  · subst h0
    rw [ite_eq_left rfl, Nat.sub_zero, Nat.div_eq_of_lt hS]; simp
  · have hlt : S / 2 ^ (n - d) < 2 ^ d := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.add_sub_cancel' hd]
      exact hS
    rw [ite_eq_right h0, accVal_int (h.resolve_left h0), Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt hlt]

/-- When the first `k` steps of a chain are exact, each on the target the steps before leave. -/
def ChainOk (val : Nat → Nat → Nat) (ok : Nat → Nat → Prop) : Nat → Nat → Prop
  | 0, _ => True
  | k + 1, T => ChainOk val ok k T ∧ ok k (chainVal val k T)

/-- **A chain of exact steps adds their increments.** -/
theorem chainVal_int {val : Nat → Nat → Nat} {ok : Nat → Nat → Prop} {δ : Nat → ℤ}
    (hv : ∀ i T, ok i T → (val i T : ℤ) = T + δ i) :
    ∀ k T, ChainOk val ok k T → (chainVal val k T : ℤ) = T + ∑ j ∈ Finset.range k, δ j
  | 0, T, _ => by simp [chainVal]
  | k + 1, T, ⟨h1, h2⟩ => by
      show ((val k (chainVal val k T) : ℕ) : ℤ) = _
      rw [hv k _ h2, chainVal_int hv k T h1, Finset.sum_range_succ]; ring

/-- **`H` is the signed sum of the bits of `S` that the digits push past the top**, when exact. -/
theorem cmH_int {sg t : Nat → Nat} {n hw S : Nat} (hS : S < 2 ^ n) (ht : ∀ i, t i ≤ n)
    (h : ChainOk (fun i ↦ hsVal (sg i) (t i) n hw S) (fun i H ↦ HsExact (sg i) (t i) n hw S H)
      5 0) :
    (cmH sg t n hw S : ℤ) = ∑ j ∈ Finset.range 5, dSign (sg j) * (S / 2 ^ (n - t j) : ℕ) := by
  unfold cmH
  rw [chainVal_int (val := fun i ↦ hsVal (sg i) (t i) n hw S)
    (fun i H hH ↦ hsVal_int hS (ht i) hH) 5 0 h, Nat.cast_zero, zero_add]

/-- When a digit's step on `G` is exact: `G` and `H` fit their registers, and the addition into
the bits of `G` from `d` neither overflows nor borrows. -/
def GExact (sg gw hw d H G : Nat) : Prop :=
  G < 2 ^ gw ∧ d + hw ≤ gw ∧ H < 2 ^ hw ∧
    if sg = 0 then G / 2 ^ d + H < 2 ^ (gw - d) else H ≤ G / 2 ^ d

/-- **A digit at `d` adds or subtracts `2^d·H` into `G`**, when exact. -/
theorem gVal_int {sg gw hw d H G : Nat} (h : GExact sg gw hw d H G) :
    (gVal sg gw hw d H G : ℤ) = G + dSign sg * 2 ^ d * H := by
  obtain ⟨hG, hdw, hH, hc⟩ := h
  have hY : G / 2 ^ d < 2 ^ (gw - d) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.sub_add_cancel (by omega)]
    exact hG
  have hA : AccExact sg hw (gw - d - hw) H (G / 2 ^ d) := by
    refine ⟨by rw [show hw + (gw - d - hw) = gw - d by omega]; exact hY, ?_⟩
    by_cases hs : sg = 0
    · exact Or.inl hs
    · rw [ite_eq_right hs] at hc; exact Or.inr (by rw [Nat.mod_eq_of_lt hH]; exact hc)
  have hv := accVal_int hA
  rw [Nat.mod_eq_of_lt hH] at hv
  have hAlt : accVal sg hw (gw - d - hw) H (G / 2 ^ d) < 2 ^ (gw - d) := by
    generalize accVal sg hw (gw - d - hw) H (G / 2 ^ d) = A at hv ⊢
    generalize G / 2 ^ d = Y at hY hc hv
    generalize 2 ^ (gw - d) = N at hY hc ⊢
    unfold dSign at hv
    by_cases hs : sg = 0
    · rw [ite_eq_left hs] at hc hv; omega
    · rw [ite_eq_right hs] at hv; omega
  unfold gVal setRegN
  rw [Nat.shiftRight_eq_div_pow G d, Nat.add_sub_cancel' (by omega : d ≤ gw),
    Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hG, mul_zero, add_zero, Nat.mod_eq_of_lt hAlt]
  have hGs : G % 2 ^ d + 2 ^ d * (G / 2 ^ d) = G := Nat.mod_add_div G _
  generalize accVal sg hw (gw - d - hw) H (G / 2 ^ d) = A at hv ⊢
  generalize G % 2 ^ d = r at hGs ⊢
  generalize G / 2 ^ d = Y at hGs hv
  have hGz := congrArg (Nat.cast : ℕ → ℤ) hGs
  push_cast at hGz ⊢
  linear_combination (2 : ℤ) ^ d * hv + hGz

/-- **`G` is the constant's signed digits times `H`**, when exact. -/
theorem cmG_int {sg t : Nat → Nat} {n gw hw S : Nat}
    (h : ChainOk (fun i ↦ gVal (sg i) gw hw (t i) (cmH sg t n hw S))
      (fun i G ↦ GExact (sg i) gw hw (t i) (cmH sg t n hw S) G) 5 0) :
    (cmG sg t n gw hw S : ℤ) =
      (∑ j ∈ Finset.range 5, dSign (sg j) * 2 ^ t j) * cmH sg t n hw S := by
  unfold cmG
  rw [chainVal_int (val := fun i ↦ gVal (sg i) gw hw (t i) (cmH sg t n hw S))
    (fun i G hG ↦ gVal_int hG) 5 0 h, Nat.cast_zero, zero_add, Finset.sum_mul]

/-- A number's bits below and above `n − d`, the high part folded back modulo `2^n − K`. -/
theorem split_zmod {n K d S : Nat} (hd : d ≤ n) (hK : K ≤ 2 ^ n) :
    (2 ^ d * (S % 2 ^ (n - d) : ℕ) + K * (S / 2 ^ (n - d) : ℕ) : ZMod (2 ^ n - K)) =
      2 ^ d * S := by
  have hS : S % 2 ^ (n - d) + 2 ^ (n - d) * (S / 2 ^ (n - d)) = S := Nat.mod_add_div S _
  generalize S % 2 ^ (n - d) = a at hS ⊢
  generalize S / 2 ^ (n - d) = b at hS ⊢
  subst hS
  have h2 := two_pow_zmod hK
  push_cast at h2 ⊢
  rw [← h2, show (2 : ZMod (2 ^ n - K)) ^ n = 2 ^ d * 2 ^ (n - d) by
    rw [← pow_add, Nat.add_sub_cancel' hd]]
  ring

/-- When `iqAddCMinus` is exact: `H`'s and `G`'s chains, `G` fitting its register, the wrap digits
and the final subtraction of `G`. -/
def CmExact (sg t : Nat → Nat) (n kap K gw hw rr S T : Nat) : Prop :=
  ChainOk (fun i ↦ hsVal (sg i) (t i) n hw S) (fun i H ↦ HsExact (sg i) (t i) n hw S H) 5 0 ∧
  ChainOk (fun i ↦ gVal (sg i) gw hw (t i) (cmH sg t n hw S))
    (fun i G ↦ GExact (sg i) gw hw (t i) (cmH sg t n hw S) G) 5 0 ∧
  cmG sg t n gw hw S < 2 ^ gw ∧
  CDigsExact (fun i ↦ 1 - sg i) t n kap K S 5 T ∧
  LocalSubExact n kap K gw rr 0 (cmG sg t n gw hw S)
    (cdigsVal (fun i ↦ 1 - sg i) t n kap K S 5 T)

/-- **`iqAddCMinus` subtracts `K·S` modulo `2^n − K`**, when exact and the five signed digits
spell `K`. -/
theorem cmVal_zmod {sg t : Nat → Nat} {n kap K gw hw rr S T : Nat} (hS : S < 2 ^ n)
    (ht : ∀ i, t i ≤ n) (hK : K ≤ 2 ^ n)
    (hc : (∑ j ∈ Finset.range 5, dSign (sg j) * 2 ^ t j : ℤ) = K)
    (h : CmExact sg t n kap K gw hw rr S T) :
    ((cmVal sg t n kap K gw hw rr S T : ℕ) : ZMod (2 ^ n - K)) = T - K * S := by
  obtain ⟨hH, hG, hGw, hD, hL⟩ := h
  have hle := hL.2.2.2.1
  rw [Nat.pow_zero, one_mul, Nat.mod_eq_of_lt hGw] at hle
  unfold cmVal
  rw [localSubVal_eq hL, Nat.pow_zero, one_mul, Nat.mod_eq_of_lt hGw, Nat.cast_sub hle,
    cdigsVal_zmod ht hK 5 T hD]
  have hGi := cmG_int hG
  rw [hc] at hGi
  have hGz := congrArg (Int.cast : ℤ → ZMod (2 ^ n - K)) hGi
  have hHz := congrArg (Int.cast : ℤ → ZMod (2 ^ n - K)) (cmH_int hS ht hH)
  have hKz := congrArg (Int.cast : ℤ → ZMod (2 ^ n - K)) hc
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
    at hGz hHz hKz
  rw [hGz, hHz]
  have key : ∀ j ∈ Finset.range 5,
      (dSign (sg j) : ZMod (2 ^ n - K)) * 2 ^ t j * (S % 2 ^ (n - t j) : ℕ) +
        K * ((dSign (sg j) : ZMod (2 ^ n - K)) * (S / 2 ^ (n - t j) : ℕ)) =
      (dSign (sg j) : ZMod (2 ^ n - K)) * 2 ^ t j * S := by
    intro j _
    have := split_zmod (S := S) (ht j) hK
    linear_combination (dSign (sg j) : ZMod (2 ^ n - K)) * this
  have hsum := Finset.sum_congr rfl key
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  simp only [dSign_flip, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
  linear_combination (-1 : ZMod (2 ^ n - K)) * hsum - (S : ZMod (2 ^ n - K)) * hKz

/-! ## The square-subtract -/

/-- **A number's bits from `h` folded back modulo `2^n − K`**, `n = h + h`: `2^h` times its low
`h` bits and `K` times the rest, the rest on `w` bits, is `2^h` times the number. -/
theorem shift_zmod {n K h w S : Nat} (hn : h + h = n) (hK : K ≤ 2 ^ n) (hS : S < 2 ^ (h + w)) :
    (2 ^ h * (S % 2 ^ h : ℕ) + K * (S >>> h % 2 ^ w : ℕ) : ZMod (2 ^ n - K)) = 2 ^ h * S := by
  have hlt : S / 2 ^ h < 2 ^ w := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.add_comm]; exact hS
  rw [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hlt]
  have e := split_zmod (n := n) (K := K) (d := h) (S := S) (by omega) hK
  rwa [show n - h = h by omega] at e

theorem sq_lt_pow {a b : Nat} (h : a < 2 ^ b) : a ^ 2 < 2 ^ (b + b) := by
  rw [pow_add, ← pow_two]; exact Nat.pow_lt_pow_left h (by norm_num)

/-- When `iqSqLow` is exact: its wrap addition at half the width, its five digits and its wrap
subtraction. -/
def SqLowExact (sg t : Nat → Nat) (n kap K rr X T : Nat) : Prop :=
  WrapExact (n / 2) kap (n / 2) K ((X % 2 ^ (n / 2)) ^ 2) T ∧
  DigitsExact sg t n kap K (n - n / 2) rr ((X % 2 ^ (n / 2)) ^ 2 >>> (n / 2)) 5
    (wrapVal (n / 2) kap (n / 2) K ((X % 2 ^ (n / 2)) ^ 2) T) ∧
  WrapSubExact n kap 0 K ((X % 2 ^ (n / 2)) ^ 2)
    (digitsVal sg t n kap K (n - n / 2) rr ((X % 2 ^ (n / 2)) ^ 2 >>> (n / 2)) 5
      (wrapVal (n / 2) kap (n / 2) K ((X % 2 ^ (n / 2)) ^ 2) T))

/-- **`iqSqLow` adds `(2^h − 1)·L²`** modulo `2^n − K`, `L` the argument's low half, when exact
and the five signed digits spell `K`. -/
theorem sqLow_zmod {sg t : Nat → Nat} {n kap K rr X T : Nat} (hn : n / 2 + n / 2 = n)
    (hK : K ≤ 2 ^ n) (hc : (∑ j ∈ Finset.range 5, dSign (sg j) * 2 ^ t j : ℤ) = K)
    (h : SqLowExact sg t n kap K rr X T) :
    ((sqLowVal sg t n kap K rr X T : ℕ) : ZMod (2 ^ n - K)) =
      T + 2 ^ (n / 2) * ((X % 2 ^ (n / 2)) ^ 2 : ℕ) - ((X % 2 ^ (n / 2)) ^ 2 : ℕ) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hSq : (X % 2 ^ (n / 2)) ^ 2 < 2 ^ (n / 2 + n / 2) := sq_lt_pow (Nat.mod_lt _ (by positivity))
  have hD := digitsVal_int 5 _ h2
  rw [hc] at hD
  have hDz := congrArg (Int.cast : ℤ → ZMod (2 ^ n - K)) hD
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at hDz
  unfold sqLowVal
  rw [wrapSubVal_zmod (Nat.zero_add n) hK h3, hDz, wrapVal_zmod hn hK h1, pow_zero, one_mul,
    Nat.mod_eq_of_lt (show (X % 2 ^ (n / 2)) ^ 2 < 2 ^ n by rwa [hn] at hSq)]
  have e := shift_zmod (w := n - n / 2) hn hK
    (show (X % 2 ^ (n / 2)) ^ 2 < 2 ^ (n / 2 + (n - n / 2)) by
      rwa [show n - n / 2 = n / 2 by omega])
  push_cast at e ⊢
  linear_combination e

/-- When `iqSqHigh` is exact: its wrap addition at half the width, its five digits and
`iqAddCMinus`. -/
def SqHighExact (sg t : Nat → Nat) (n kap K gw hw rr X T : Nat) : Prop :=
  WrapExact (n / 2) kap (n / 2) K ((X >>> (n / 2) % 2 ^ (n / 2)) ^ 2) T ∧
  DigitsExact sg t n kap K (n - n / 2) rr ((X >>> (n / 2) % 2 ^ (n / 2)) ^ 2 >>> (n / 2)) 5
    (wrapVal (n / 2) kap (n / 2) K ((X >>> (n / 2) % 2 ^ (n / 2)) ^ 2) T) ∧
  CmExact sg t n kap K gw hw rr ((X >>> (n / 2) % 2 ^ (n / 2)) ^ 2)
    (digitsVal sg t n kap K (n - n / 2) rr ((X >>> (n / 2) % 2 ^ (n / 2)) ^ 2 >>> (n / 2)) 5
      (wrapVal (n / 2) kap (n / 2) K ((X >>> (n / 2) % 2 ^ (n / 2)) ^ 2) T))

/-- **`iqSqHigh` adds `(2^h − K)·M²`** modulo `2^n − K`, `M` the argument's high half, when exact
and the five signed digits spell `K`. -/
theorem sqHigh_zmod {sg t : Nat → Nat} {n kap K gw hw rr X T : Nat} (hn : n / 2 + n / 2 = n)
    (hK : K ≤ 2 ^ n) (ht : ∀ i, t i ≤ n)
    (hc : (∑ j ∈ Finset.range 5, dSign (sg j) * 2 ^ t j : ℤ) = K)
    (h : SqHighExact sg t n kap K gw hw rr X T) :
    ((sqHighVal sg t n kap K gw hw rr X T : ℕ) : ZMod (2 ^ n - K)) =
      T + 2 ^ (n / 2) * ((X >>> (n / 2) % 2 ^ (n / 2)) ^ 2 : ℕ) -
        K * ((X >>> (n / 2) % 2 ^ (n / 2)) ^ 2 : ℕ) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hSq : (X >>> (n / 2) % 2 ^ (n / 2)) ^ 2 < 2 ^ (n / 2 + n / 2) :=
    sq_lt_pow (Nat.mod_lt _ (by positivity))
  have hD := digitsVal_int 5 _ h2
  rw [hc] at hD
  have hDz := congrArg (Int.cast : ℤ → ZMod (2 ^ n - K)) hD
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at hDz
  unfold sqHighVal
  rw [cmVal_zmod (by rwa [hn] at hSq) ht hK hc h3, hDz, wrapVal_zmod hn hK h1]
  have e := shift_zmod (w := n - n / 2) hn hK
    (show (X >>> (n / 2) % 2 ^ (n / 2)) ^ 2 < 2 ^ (n / 2 + (n - n / 2)) by
      rwa [show n - n / 2 = n / 2 by omega])
  push_cast at e ⊢
  linear_combination e

/-- When `iqSqCross` is exact: its wrap subtraction at half the width and its five digits. -/
def SqCrossExact (sg t : Nat → Nat) (n kap K rr X T : Nat) : Prop :=
  WrapSubExact (n / 2) kap (n / 2) K (sqCrossS n X) T ∧
  DigitsExact (fun i ↦ 1 - sg i) t n kap K (n + 2 - n / 2) rr (sqCrossS n X >>> (n / 2)) 5
    (wrapSubVal (n / 2) kap (n / 2) K (sqCrossS n X) T)

/-- **`iqSqCross` subtracts `2^h` times the square of the halves' sum** modulo `2^n − K`, when
exact and the five signed digits spell `K`. -/
theorem sqCross_zmod {sg t : Nat → Nat} {n kap K rr X T : Nat} (hn : n / 2 + n / 2 = n)
    (hK : K ≤ 2 ^ n) (hc : (∑ j ∈ Finset.range 5, dSign (sg j) * 2 ^ t j : ℤ) = K)
    (h : SqCrossExact sg t n kap K rr X T) :
    ((sqCrossVal sg t n kap K rr X T : ℕ) : ZMod (2 ^ n - K)) =
      T - 2 ^ (n / 2) * (sqCrossS n X : ℕ) := by
  obtain ⟨h1, h2⟩ := h
  have hSq : sqCrossS n X < 2 ^ (n / 2 + (n + 2 - n / 2)) := by
    unfold sqCrossS
    rw [show n / 2 + (n + 2 - n / 2) = (n / 2 + 1) + (n / 2 + 1) by omega]
    exact sq_lt_pow (Nat.mod_lt _ (by positivity))
  have hD := digitsVal_int 5 _ h2
  simp only [dSign_flip, neg_mul, Finset.sum_neg_distrib, hc] at hD
  have hDz := congrArg (Int.cast : ℤ → ZMod (2 ^ n - K)) hD
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_neg] at hDz
  unfold sqCrossVal
  rw [hDz, wrapSubVal_zmod hn hK h1]
  have e := shift_zmod (w := n + 2 - n / 2) hn hK hSq
  linear_combination -e

/-- When `iqSquareSub` is exact: its three parts, each on the target the parts before leave. -/
def SquareSubExact (sg t : Nat → Nat) (n kap K gw hw rr X T : Nat) : Prop :=
  SqLowExact sg t n kap K rr X T ∧
    SqHighExact sg t n kap K gw hw rr X (sqLowVal sg t n kap K rr X T) ∧
    SqCrossExact sg t n kap K rr X
      (sqHighVal sg t n kap K gw hw rr X (sqLowVal sg t n kap K rr X T))

/-- **`iqSquareSub` subtracts the square of the argument modulo `2^n − K`**, for an argument of
`n` bits, `n` even, when exact and the five signed digits spell `K`. -/
theorem squareSub_zmod {sg t : Nat → Nat} {n kap K gw hw rr X T : Nat} (hn : n / 2 + n / 2 = n)
    (hK : K ≤ 2 ^ n) (hX : X < 2 ^ n) (ht : ∀ i, t i ≤ n)
    (hc : (∑ j ∈ Finset.range 5, dSign (sg j) * 2 ^ t j : ℤ) = K)
    (h : SquareSubExact sg t n kap K gw hw rr X T) :
    ((squareSubVal sg t n kap K gw hw rr X T : ℕ) : ZMod (2 ^ n - K)) = T - X ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold squareSubVal
  rw [sqCross_zmod hn hK hc h3, sqHigh_zmod hn hK ht hc h2, sqLow_zmod hn hK hc h1]
  have hHi : X >>> (n / 2) < 2 ^ (n / 2) := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (by rw [← pow_add, hn]; exact hX)
  have hL : X % 2 ^ (n / 2) < 2 ^ (n / 2) := Nat.mod_lt _ (by positivity)
  have hsum : X % 2 ^ (n / 2) + X >>> (n / 2) < 2 ^ (n / 2 + 1) := by rw [pow_succ]; omega
  have hX2 : X % 2 ^ (n / 2) + 2 ^ (n / 2) * (X >>> (n / 2)) = X := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.mod_add_div X _
  have hKz : (K : ZMod (2 ^ n - K)) = 2 ^ (n / 2) * 2 ^ (n / 2) := by
    rw [← two_pow_zmod hK, ← pow_add, hn]; push_cast; rfl
  unfold sqCrossS
  rw [Nat.mod_eq_of_lt hHi, Nat.mod_eq_of_lt hsum]
  conv_rhs => rw [← hX2]
  generalize X % 2 ^ (n / 2) = L at *
  generalize X >>> (n / 2) = M at *
  push_cast
  rw [hKz]
  ring

#verify_clean cdigsVal_zmod
#verify_clean cmVal_zmod
#verify_clean squareSub_zmod

end FormalRV.Audit.IonQ.Compilation.Run
