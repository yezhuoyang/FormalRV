import FormalRV.Audit.IonQ.Semantic.Compilation.Run.ModArith
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdParts
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.SquareValue

/-!
# The recorded binary GCD's arithmetic modulo `p = 2^n − K`

The runs give the registers of the GCD's replays as functions of bits (`HalveMod.halveVal`,
`doubleVal`, `ZeroPSwap.zswapVal`, `GcdDivAdd.divAddVal`, `GcdMulStep.mulStepVal`).  This module
reads them modulo `p = 2^n − K`: outside the failure sets they name, a step of the division
halves the accumulator plus or minus the operand, and a step of the multiplication doubles it
and adds or subtracts the operand.

* `cmplLow_val`, `hmSub_clear`, `hmSub_set`, `halveVal_eq`, `HalveExact`, `halveVal_zmod`: the
  halving adds `2^n − K` to an odd register and halves, unless subtracting `K` from its low
  `kap` bits borrows;
* `doubleVal_eq`, `DoubleExact`, `doubleVal_zmod`: the doubling folds `2^n` into `K`, unless
  adding `K` overflows the low `kap` bits or the double lies in `[2^n − K, 2^n)`;
* `topAll_zero`, `ZswapExact`, `zswapVal_eq`, `zswapVal_zmod`: the swap of `0` and `2^n − K`
  keeps the number when it fires on those two only;
* `xorAll_zmod`, `DivAddExact`, `divAddVal_zmod`, `DivStepExact`, `divStep_zmod`: a step of the
  division, `2·D = B ± A`;
* `MulStepExact`, `mulStepVal_zmod`: a step of the multiplication, `2·B ± A`.

The failure sets are the approximate arithmetic's, which the paper's failure rate bounds.
-/

set_option autoImplicit false

namespace FormalRV.Audit.IonQ.Compilation.Run

open GEWordContract (setRegN testBit_setRegN)

/-- A register's `kap` low bits complemented. -/
theorem cmplLow_val (kap V : Nat) :
    cmplLow kap V = (2 ^ kap - 1 - V % 2 ^ kap) + 2 ^ kap * (V / 2 ^ kap) := by
  unfold cmplLow cmplN
  rw [setRegN_low, Nat.mod_eq_of_lt (show 2 ^ kap - 1 - V % 2 ^ kap < 2 ^ kap by
    have := Nat.two_pow_pos kap; omega)]

/-- Bit `n ≥ kap` is not among the complemented low bits. -/
theorem cmplLow_testBit {kap n V : Nat} (h : kap ≤ n) :
    (cmplLow kap V).testBit n = V.testBit n := by
  unfold cmplLow
  rw [testBit_setRegN, if_neg (by omega)]

/-- **The halving's subtraction**: with bit `n` clear the register is kept; with it set and the
low `kap` bits at least `K`, `K` is subtracted. -/
theorem hmSub_clear {n kap K V : Nat} (hk : kap ≤ n) (h : V.testBit n = false) :
    hmSub n kap K V = V := by
  unfold hmSub
  rw [cmplLow_testBit hk, h, if_neg Bool.false_ne_true, Nat.zero_add]
  rw [show setRegN (cmplLow kap V) 0 kap (cmplLow kap V) = cmplLow kap V by
    rw [setRegN_low]; exact Nat.mod_add_div _ _]
  rw [cmplLow_val, cmplLow_val]
  have h1 := Nat.mod_lt V (Nat.two_pow_pos kap)
  have e1 : (2 ^ kap - 1 - V % 2 ^ kap + 2 ^ kap * (V / 2 ^ kap)) % 2 ^ kap =
      2 ^ kap - 1 - V % 2 ^ kap := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have e2 : (2 ^ kap - 1 - V % 2 ^ kap + 2 ^ kap * (V / 2 ^ kap)) / 2 ^ kap = V / 2 ^ kap := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos kap), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  rw [e1, e2]
  have := Nat.mod_add_div V (2 ^ kap)
  omega

theorem hmSub_set {n kap K V : Nat} (hk : kap ≤ n) (h : V.testBit n = true)
    (hK : K ≤ V % 2 ^ kap) : hmSub n kap K V = V - K := by
  unfold hmSub
  rw [cmplLow_testBit hk, h, if_pos rfl, setRegN_low, cmplLow_val, cmplLow_val]
  have h1 := Nat.mod_lt V (Nat.two_pow_pos kap)
  have e0 : (K + (2 ^ kap - 1 - V % 2 ^ kap + 2 ^ kap * (V / 2 ^ kap))) % 2 ^ kap =
      K + (2 ^ kap - 1 - V % 2 ^ kap) := by
    rw [← Nat.add_assoc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have e1 : (2 ^ kap - 1 - V % 2 ^ kap + 2 ^ kap * (V / 2 ^ kap)) / 2 ^ kap = V / 2 ^ kap := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos kap), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  rw [e0, e1]
  have e2 : (K + (2 ^ kap - 1 - V % 2 ^ kap) + 2 ^ kap * (V / 2 ^ kap)) % 2 ^ kap =
      K + (2 ^ kap - 1 - V % 2 ^ kap) := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have e3 : (K + (2 ^ kap - 1 - V % 2 ^ kap) + 2 ^ kap * (V / 2 ^ kap)) / 2 ^ kap =
      V / 2 ^ kap := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos kap), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  rw [e2, e3]
  have := Nat.mod_add_div V (2 ^ kap)
  omega

/-- **The halving modulo `2^n − K`**: an even register halved, an odd one with `2^n − K` added
first, when the odd one's low `kap` bits are at least `K`. -/
theorem halveVal_eq {n kap K B : Nat} (hn : 1 ≤ n) (hk : kap ≤ n) (hB : B < 2 ^ n)
    (hK : B % 2 = 1 → K ≤ B % 2 ^ kap ∧ K % 2 = 1) :
    halveVal n kap K B = if B % 2 = 0 then B / 2 else (B + (2 ^ n - K)) / 2 := by
  have hb0 : B.testBit 0 = decide (B % 2 = 1) := Nat.testBit_zero B
  have hn1 : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  unfold halveVal
  by_cases hp : B % 2 = 0
  · rw [if_pos hp]
    have hb : B.testBit 0 = false := by rw [hb0]; simp [hp]
    rw [hb, show flipIf false n B = B from rfl, hmSub_clear hk (Nat.testBit_lt_two_pow hB)]
    unfold hmShr shrVal hmEnd
    rw [hb, if_neg Bool.false_ne_true, Nat.mod_eq_of_lt hB, setRegN_low,
      Nat.div_eq_of_lt hB, Nat.mul_zero, Nat.add_zero, Nat.shiftRight_eq_div_pow, pow_one,
      Nat.mod_eq_of_lt (by omega)]
    have h2 : B / 2 < 2 ^ (n - 1) := by omega
    rw [Nat.testBit_lt_two_pow (show B / 2 < 2 ^ n by omega), show flipIf false (n - 1) (B / 2) =
      B / 2 from rfl, Nat.testBit_lt_two_pow h2]
    rfl
  · rw [if_neg hp]
    have hp1 : B % 2 = 1 := by omega
    obtain ⟨hKl, hKo⟩ := hK hp1
    have hb : B.testBit 0 = true := by rw [hb0]; simp [hp1]
    have hlow : (2 ^ n + B) % 2 ^ kap = B % 2 ^ kap := by
      obtain ⟨d, rfl⟩ : ∃ d, n = kap + d := ⟨n - kap, by omega⟩
      rw [pow_add, Nat.mul_add_mod]
    have hKB : K ≤ B := le_trans hKl (Nat.mod_le _ _)
    rw [hb, show flipIf true n B = B ^^^ 2 ^ n from rfl, xor_two_pow_of_lt hB,
      hmSub_set hk (by rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hB]; rfl)
        (by rw [hlow]; exact hKl)]
    have hev : (B - K) % 2 = 0 := by omega
    have hV : 2 ^ n + B - K = 2 ^ n + (B - K) := by omega
    rw [hV]
    unfold hmShr shrVal hmEnd
    have hBK : B - K < 2 ^ n := by omega
    have hb2 : (2 ^ n + (B - K)).testBit 0 = false := by
      rw [Nat.testBit_zero]
      simp only [decide_eq_false_iff_not]
      omega
    rw [hb2, if_neg Bool.false_ne_true, Nat.add_mod_left, Nat.mod_eq_of_lt hBK, setRegN_low,
      Nat.shiftRight_eq_div_pow, pow_one, Nat.mod_eq_of_lt (by omega),
      show (2 ^ n + (B - K)) / 2 ^ n = 1 by
        rw [Nat.add_div_left _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hBK], Nat.mul_one]
    have hh : (B - K) / 2 < 2 ^ (n - 1) := by omega
    have t1 : ((B - K) / 2 + 2 ^ n).testBit n = true := by
      rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by omega)]; rfl
    rw [t1, show flipIf true (n - 1) ((B - K) / 2 + 2 ^ n) =
      ((B - K) / 2 + 2 ^ n) ^^^ 2 ^ (n - 1) from rfl]
    have x1 : ((B - K) / 2 + 2 ^ n) ^^^ 2 ^ (n - 1) = 2 ^ n + (2 ^ (n - 1) + (B - K) / 2) := by
      rw [Nat.add_comm, ← xor_two_pow_of_lt (show (B - K) / 2 < 2 ^ n by omega), Nat.xor_assoc,
        Nat.xor_comm (2 ^ n), ← Nat.xor_assoc, xor_two_pow_of_lt hh,
        xor_two_pow_of_lt (show 2 ^ (n - 1) + (B - K) / 2 < 2 ^ n by omega)]
    rw [x1]
    have t2 : (2 ^ n + (2 ^ (n - 1) + (B - K) / 2)).testBit (n - 1) = true := by
      rw [Nat.testBit_two_pow_add_gt (by omega), Nat.testBit_two_pow_add_eq,
        Nat.testBit_lt_two_pow hh]; rfl
    rw [t2, show flipIf true n (2 ^ n + (2 ^ (n - 1) + (B - K) / 2)) =
      (2 ^ n + (2 ^ (n - 1) + (B - K) / 2)) ^^^ 2 ^ n from rfl,
      xor_two_pow_of_ge (by omega) (by rw [pow_succ]; omega)]
    omega

/-- **The doubling modulo `2^n − K`**: a register below `2^(n − 1)` doubled; above it, doubled
with `2^n` folded into `K`, when adding `K` does not overflow the low `kap` bits. -/
theorem doubleVal_eq {n kap K B : Nat} (hn : 1 ≤ n) (hk : kap ≤ n) (hB : B < 2 ^ n)
    (hK : 2 ^ (n - 1) ≤ B → K % 2 = 1 ∧ K + 2 * (B - 2 ^ (n - 1)) % 2 ^ kap < 2 ^ kap) :
    doubleVal n kap K B = if B < 2 ^ (n - 1) then 2 * B else 2 * B - 2 ^ n + K := by
  have hn1 : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  unfold doubleVal
  by_cases hlo : B < 2 ^ (n - 1)
  · rw [if_pos hlo]
    have d1 : dmStart n B = B := by
      unfold dmStart
      rw [Nat.testBit_lt_two_pow hlo, show flipIf false n B = B from rfl,
        Nat.testBit_lt_two_pow hB]
      rfl
    have d2 : dmShl n B = 2 * B := by
      unfold dmShl shlVal
      rw [Nat.testBit_lt_two_pow hlo, if_neg Bool.false_ne_true, Nat.shiftLeft_eq, pow_one,
        setRegN_low, Nat.mod_mod, Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt hB]
      omega
    have d3 : dmAdd n kap K (2 * B) = 2 * B := by
      unfold dmAdd
      rw [Nat.testBit_lt_two_pow (show 2 * B < 2 ^ n by omega), if_neg Bool.false_ne_true,
        Nat.zero_add, setRegN_low, Nat.mod_add_div]
    have h0 : (2 * B).testBit 0 = false := by
      rw [Nat.testBit_zero]; simp
    rw [d1, d2, d3, h0]
    rfl
  · rw [if_neg hlo]
    obtain ⟨hKo, hKl⟩ := hK (by omega)
    have hr : B - 2 ^ (n - 1) < 2 ^ (n - 1) := by omega
    have hb1 : B.testBit (n - 1) = true := by
      have e : B = 2 ^ (n - 1) + (B - 2 ^ (n - 1)) := by omega
      rw [e, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hr]; rfl
    have d1 : dmStart n B = 2 ^ n + (B - 2 ^ (n - 1)) := by
      unfold dmStart
      have s1 : flipIf true n B = 2 ^ n + B := xor_two_pow_of_lt hB
      have s2 : (2 ^ n + B).testBit n = true := by
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hB]; rfl
      rw [hb1, s1, s2]
      show (2 ^ n + B) ^^^ 2 ^ (n - 1) = _
      rw [← xor_two_pow_of_lt hB, Nat.xor_assoc, Nat.xor_comm (2 ^ n), ← Nat.xor_assoc,
        xor_two_pow_of_ge (V := B) (t := n - 1) (by omega) (by rw [Nat.sub_add_cancel hn]; omega),
        xor_two_pow_of_lt (V := B - 2 ^ (n - 1)) (t := n) (by omega)]
    rw [d1]
    generalize hrr : B - 2 ^ (n - 1) = r at hr hKl ⊢
    have d2 : dmShl n (2 ^ n + r) = 2 ^ n + 2 * r := by
      unfold dmShl shlVal
      have s4 : (2 ^ n + r).testBit (n - 1) = false := by
        rw [Nat.testBit_two_pow_add_gt (by omega), Nat.testBit_lt_two_pow hr]
      have e5 : (2 ^ n + r) <<< 1 % 2 ^ n = 2 * r := by
        rw [Nat.shiftLeft_eq, pow_one, show (2 ^ n + r) * 2 = 2 * r + 2 ^ n * 2 by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have e6 : (2 ^ n + r) / 2 ^ n = 1 := by
        rw [Nat.add_div_left _ (Nat.two_pow_pos n), Nat.div_eq_of_lt (by omega)]
      rw [s4, if_neg Bool.false_ne_true, e5, setRegN_low, Nat.mod_eq_of_lt (by omega), e6]
      omega
    rw [d2]
    have hlt : 2 * r + K < 2 ^ n := by
      obtain ⟨d, hd⟩ : ∃ d, n = kap + d := ⟨n - kap, by omega⟩
      have h1 := Nat.mod_add_div (2 * r) (2 ^ kap)
      have h2 : 2 * r / 2 ^ kap < 2 ^ d := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.add_comm, ← hd]; omega
      have h3 : 2 ^ kap * (2 * r / 2 ^ kap) + 2 ^ kap ≤ 2 ^ n := by
        rw [hd, pow_add, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h2
      omega
    have d3 : dmAdd n kap K (2 ^ n + 2 * r) = 2 ^ n + (2 * r + K) := by
      unfold dmAdd
      have s5 : (2 ^ n + 2 * r).testBit n = true := by
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by omega)]; rfl
      rw [s5, if_pos rfl, setRegN_low]
      obtain ⟨d, hd⟩ : ∃ d, n = kap + d := ⟨n - kap, by omega⟩
      have hm : (K + (2 ^ n + 2 * r)) % 2 ^ kap = K + 2 * r % 2 ^ kap := by
        rw [hd, pow_add, Nat.add_comm (2 ^ kap * 2 ^ d), ← Nat.add_assoc,
          Nat.add_mul_mod_self_left, Nat.add_mod, Nat.mod_eq_of_lt (show K < 2 ^ kap by omega),
          Nat.mod_eq_of_lt hKl]
      have hq := Nat.mod_add_div (2 ^ n + 2 * r) (2 ^ kap)
      have hq2 : (2 ^ n + 2 * r) % 2 ^ kap = 2 * r % 2 ^ kap := by
        rw [hd, pow_add, Nat.mul_add_mod]
      rw [hm]
      omega
    rw [d3]
    have s6 : (2 ^ n + (2 * r + K)).testBit 0 = true := by
      rw [Nat.testBit_zero]; simp; omega
    rw [s6, show flipIf true n (2 ^ n + (2 * r + K)) = (2 ^ n + (2 * r + K)) ^^^ 2 ^ n from rfl,
      xor_two_pow_of_ge (by omega) (by rw [pow_succ]; omega)]
    omega

/-- When the halving is exact: an odd register's low `kap` bits are at least `K`. -/
def HalveExact (kap K B : Nat) : Prop := B % 2 = 1 → K ≤ B % 2 ^ kap

/-- **The halving halves modulo `2^n − K`**, and keeps a reduced register reduced. -/
theorem halveVal_zmod {n kap K B : Nat} (hn : 1 ≤ n) (hk : kap ≤ n) (hKo : K % 2 = 1)
    (hB : B < 2 ^ n - K) (h : HalveExact kap K B) :
    (halveVal n kap K B : ZMod (2 ^ n - K)) * 2 = B ∧ halveVal n kap K B < 2 ^ n - K := by
  rw [halveVal_eq hn hk (by omega) (fun h1 ↦ ⟨h h1, hKo⟩)]
  by_cases hp : B % 2 = 0
  · rw [if_pos hp]
    refine ⟨?_, by omega⟩
    have e := congrArg (Nat.cast : ℕ → ZMod (2 ^ n - K))
      (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hp))
    exact_mod_cast e
  · rw [if_neg hp]
    have hd : 2 ∣ B + (2 ^ n - K) := by
      have : 2 ^ n % 2 = 0 := by
        rw [show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_mod_left]
      omega
    refine ⟨?_, by omega⟩
    have e := congrArg (Nat.cast : ℕ → ZMod (2 ^ n - K)) (Nat.div_mul_cancel hd)
    rw [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self, add_zero] at e
    exact_mod_cast e

/-- When the doubling is exact: above `2^(n − 1)` adding `K` does not overflow the low `kap`
bits, and below it the double avoids `[2^n − K, 2^n)`. -/
def DoubleExact (n kap K B : Nat) : Prop :=
  if B < 2 ^ (n - 1) then 2 * B < 2 ^ n - K
  else K + 2 * (B - 2 ^ (n - 1)) % 2 ^ kap < 2 ^ kap

/-- **The doubling doubles modulo `2^n − K`**, and keeps a reduced register reduced. -/
theorem doubleVal_zmod {n kap K B : Nat} (hn : 1 ≤ n) (hk : kap ≤ n) (hKo : K % 2 = 1)
    (hB : B < 2 ^ n - K) (h : DoubleExact n kap K B) :
    (doubleVal n kap K B : ZMod (2 ^ n - K)) = 2 * B ∧ doubleVal n kap K B < 2 ^ n - K := by
  have hn1 : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  unfold DoubleExact at h
  rw [doubleVal_eq hn hk (by omega) (fun h1 ↦ ⟨hKo, by rwa [if_neg (by omega)] at h⟩)]
  by_cases hlo : B < 2 ^ (n - 1)
  · rw [if_pos hlo] at h ⊢
    exact ⟨by push_cast; ring, h⟩
  · rw [if_neg hlo]
    refine ⟨?_, by omega⟩
    rw [show 2 * B - 2 ^ n + K = 2 * B - (2 ^ n - K) by omega, Nat.cast_sub (by omega),
      ZMod.natCast_self, sub_zero]
    push_cast; ring

/-- The complement of a register of `n` bits is `K − 1` minus it modulo `2^n − K`. -/
theorem cpl_zmod {n K V : Nat} (hK : K ≤ 2 ^ n) (hK1 : 1 ≤ K) (hV : V < 2 ^ n) :
    ((2 ^ n - 1 - V : ℕ) : ZMod (2 ^ n - K)) = K - 1 - V := by
  have h2 := two_pow_zmod hK
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), h2]
  push_cast; ring

/-- The ladder over the zero register is set. -/
theorem ladd_true {e : Nat → Bool} {top : Nat} (he : ∀ m, e m = true) :
    ∀ k, ladd e top k = true
  | 0 => rfl
  | k + 1 => by simp only [ladd, ladd_true he k, he, Bool.and_self]

theorem topAll_zero (n tau : Nat) : topAll n tau 0 = true :=
  ladd_true (fun _ ↦ by simp) tau

/-- When the swap of zero and the modulus is exact: it fires only on `0` and `2^n − K`. -/
def ZswapExact (n tau K : Nat) (z : Bool) (T : Nat) : Prop :=
  (z && topAll n tau T) = true → T = 0 ∨ T = 2 ^ n - K

/-- **The swap of zero and the modulus keeps the number modulo `2^n − K`**, when exact. -/
theorem zswapVal_zmod {n tau K : Nat} {z : Bool} {T : Nat} (h : ZswapExact n tau K z T) :
    (zswapVal n tau K z T : ZMod (2 ^ n - K)) = T := by
  unfold zswapVal
  by_cases hc : (z && topAll n tau T) = true
  · rw [if_pos hc]
    rcases h hc with rfl | rfl
    · rw [Nat.zero_xor, ZMod.natCast_self, Nat.cast_zero]
    · rw [Nat.xor_self, Nat.cast_zero, ZMod.natCast_self]
  · rw [if_neg hc, Nat.xor_zero]

/-- The swap's value: `0` and `2^n − K` exchanged when it fires, else the register. -/
theorem zswapVal_eq {n tau K : Nat} {z : Bool} {T : Nat} (h : ZswapExact n tau K z T) :
    zswapVal n tau K z T =
      if (z && topAll n tau T) = true then (if T = 0 then 2 ^ n - K else 0) else T := by
  unfold zswapVal
  by_cases hc : (z && topAll n tau T) = true
  · rw [if_pos hc, if_pos hc]
    rcases h hc with rfl | h2
    · rw [if_pos rfl, Nat.zero_xor]
    · by_cases h0 : T = 0
      · subst h0; rw [if_pos rfl, Nat.zero_xor]
      · rw [if_neg h0, h2, Nat.xor_self]
  · rw [if_neg hc, if_neg hc, Nat.xor_zero]

/-! ## A step of the division -/

theorem xorAll_lt (z : Bool) {n V : Nat} (hV : V < 2 ^ n) : xorAll z n V < 2 ^ n := by
  unfold xorAll cmplN; cases z <;> simp <;> omega

theorem xorLow_lt (z : Bool) {n V : Nat} (hV : V < 2 ^ n) : xorLow z n V = xorAll z n V := by
  unfold xorLow
  rw [setRegN_low, Nat.mod_eq_of_lt (xorAll_lt z hV), Nat.div_eq_of_lt hV, Nat.mul_zero,
    Nat.add_zero]

theorem addLow_lt {n kap K A V : Nat} (hV : V < 2 ^ n) :
    addLow n kap K A V = wrapVal n kap 0 K A V % 2 ^ n := by
  unfold addLow
  rw [setRegN_low, Nat.div_eq_of_lt hV, Nat.mul_zero, Nat.add_zero]

/-- The register `xorAll z n V` modulo `2^n − K`: `V`, or `K − 1 − V`. -/
theorem xorAll_zmod {n K : Nat} (z : Bool) {V : Nat} (hK : K ≤ 2 ^ n) (hK1 : 1 ≤ K)
    (hV : V < 2 ^ n) :
    (xorAll z n V : ZMod (2 ^ n - K)) = if z then (K : ZMod (2 ^ n - K)) - 1 - V else V := by
  unfold xorAll cmplN
  cases z
  · rfl
  · simp only [if_true]
    rw [Nat.mod_eq_of_lt hV, cpl_zmod hK hK1 hV]

/-- When a step of the division is exact: the operand reduced, the register complemented under
the flag reduced, its wrap addition exact, the sum complemented back reduced, and its halving
exact. -/
def DivAddExact (n kap K : Nat) (z : Bool) (A B : Nat) : Prop :=
  A < 2 ^ n - K ∧ B < 2 ^ n ∧ xorAll z n B < 2 ^ n - K ∧ AddOk n kap K A (xorAll z n B) ∧
    xorAll z n ((A + xorAll z n B) % (2 ^ n - K)) < 2 ^ n - K ∧
    HalveExact kap K (xorAll z n ((A + xorAll z n B) % (2 ^ n - K)))

/-- **A step of the division halves the register plus or minus the operand** modulo `2^n − K`,
when exact: `2·D = B ± A`, `D` reduced. -/
theorem divAddVal_zmod {n kap K : Nat} {z : Bool} {A B : Nat} (hn : 1 ≤ n) (hk : kap ≤ n)
    (hKo : K % 2 = 1) (hK : K ≤ 2 ^ n) (h : DivAddExact n kap K z A B) :
    (divAddVal n kap K z A B : ZMod (2 ^ n - K)) * 2 = B + (if z then -(A : ZMod (2 ^ n - K))
      else A) ∧ divAddVal n kap K z A B < 2 ^ n - K := by
  obtain ⟨hA, hB, hV, hok, hV2, hh⟩ := h
  have hK1 : 1 ≤ K := by omega
  unfold divAddVal
  rw [xorLow_lt z hB, addLow_lt (xorAll_lt z hB), wrapVal_mod hA hV hok,
    Nat.mod_eq_of_lt (show (A + xorAll z n B) % (2 ^ n - K) < 2 ^ n by
      have := Nat.mod_lt (A + xorAll z n B) (show 0 < 2 ^ n - K by omega); omega),
    xorLow_lt z (show (A + xorAll z n B) % (2 ^ n - K) < 2 ^ n by
      have := Nat.mod_lt (A + xorAll z n B) (show 0 < 2 ^ n - K by omega); omega)]
  obtain ⟨e, hlt⟩ := halveVal_zmod hn hk hKo hV2 hh
  refine ⟨?_, hlt⟩
  rw [e, xorAll_zmod z hK hK1 (show (A + xorAll z n B) % (2 ^ n - K) < 2 ^ n by
      have := Nat.mod_lt (A + xorAll z n B) (show 0 < 2 ^ n - K by omega); omega),
    ZMod.natCast_mod, Nat.cast_add, xorAll_zmod z hK hK1 hB]
  cases z
  · simp only [Bool.false_eq_true, if_false]; ring
  · simp only [if_true]; ring

theorem zswapVal_lt {n tau K : Nat} {z : Bool} {T : Nat} (hK : 1 ≤ K) (hT : T < 2 ^ n) :
    zswapVal n tau K z T < 2 ^ n := by
  unfold zswapVal
  split_ifs
  · exact Nat.xor_lt_two_pow hT (by omega)
  · rw [Nat.xor_zero]; exact hT

theorem fixLow_lt {n tau fix K : Nat} {z : Bool} {V : Nat} (hK : 1 ≤ K) (hV : V < 2 ^ n) :
    fixLow n tau fix K z V = if fix = 0 then V else zswapVal n tau K z V := by
  unfold fixLow
  split_ifs
  · rfl
  · rw [setRegN_low, Nat.mod_eq_of_lt (zswapVal_lt hK hV), Nat.div_eq_of_lt hV, Nat.mul_zero,
      Nat.add_zero]

/-- When a step of the division is exact: the swap of zero and the modulus, when the step asks
for it, and the halved addition. -/
def DivStepExact (n kap tau fix K : Nat) (z : Bool) (A B : Nat) : Prop :=
  (fix ≠ 0 → ZswapExact n tau K z B) ∧ DivAddExact n kap K z A (fixLow n tau fix K z B)

/-- **A step of the division** modulo `2^n − K`, when exact: `2·D = B ± A`, `D` reduced. -/
theorem divStep_zmod {n kap tau fix K : Nat} {z : Bool} {A B : Nat} (hn : 1 ≤ n) (hk : kap ≤ n)
    (hKo : K % 2 = 1) (hK : K ≤ 2 ^ n) (hB : B < 2 ^ n) (h : DivStepExact n kap tau fix K z A B) :
    (divAddVal n kap K z A (fixLow n tau fix K z B) : ZMod (2 ^ n - K)) * 2 =
      B + (if z then -(A : ZMod (2 ^ n - K)) else A) ∧
    divAddVal n kap K z A (fixLow n tau fix K z B) < 2 ^ n - K := by
  obtain ⟨e, hlt⟩ := divAddVal_zmod hn hk hKo hK h.2
  refine ⟨?_, hlt⟩
  rw [e, fixLow_lt (by omega) hB]
  by_cases hf : fix = 0
  · rw [if_pos hf]
  · rw [if_neg hf, zswapVal_zmod (h.1 hf)]

/-- When a step of the multiplication is exact: the accumulator and the operand reduced, the
doubling exact, the double complemented unless the flag is set reduced, the wrap addition exact,
the sum complemented back reduced, and the swap of zero and the modulus, when the step asks for
it, exact and reduced. -/
def MulStepExact (n kap tau fix K : Nat) (z : Bool) (A B : Nat) : Prop :=
  A < 2 ^ n - K ∧ B < 2 ^ n - K ∧ DoubleExact n kap K B ∧
    xorAll (!z) n (doubleVal n kap K B) < 2 ^ n - K ∧
    AddOk n kap K A (xorAll (!z) n (doubleVal n kap K B)) ∧
    xorAll (!z) n ((A + xorAll (!z) n (doubleVal n kap K B)) % (2 ^ n - K)) < 2 ^ n - K ∧
    (fix ≠ 0 →
      ZswapExact n tau K z
        (xorAll (!z) n ((A + xorAll (!z) n (doubleVal n kap K B)) % (2 ^ n - K))) ∧
      zswapVal n tau K z
        (xorAll (!z) n ((A + xorAll (!z) n (doubleVal n kap K B)) % (2 ^ n - K))) < 2 ^ n - K)

/-- **A step of the multiplication doubles the accumulator and adds or subtracts the operand**
modulo `2^n − K`, when exact: `2·B ± A`, reduced. -/
theorem mulStepVal_zmod {n kap tau fix K : Nat} {z : Bool} {A B : Nat} (hn : 1 ≤ n)
    (hk : kap ≤ n) (hKo : K % 2 = 1) (hK : K ≤ 2 ^ n) (h : MulStepExact n kap tau fix K z A B) :
    (mulStepVal n kap tau fix K z A B : ZMod (2 ^ n - K)) =
      2 * B + (if z then (A : ZMod (2 ^ n - K)) else -A) ∧
    mulStepVal n kap tau fix K z A B < 2 ^ n - K := by
  obtain ⟨hA, hB, hD, hV, hok, hV2, hz⟩ := h
  have hK1 : 1 ≤ K := by omega
  obtain ⟨eD, hDl⟩ := doubleVal_zmod hn hk hKo hB hD
  have hS : (A + xorAll (!z) n (doubleVal n kap K B)) % (2 ^ n - K) < 2 ^ n := by
    have := Nat.mod_lt (A + xorAll (!z) n (doubleVal n kap K B)) (show 0 < 2 ^ n - K by omega)
    omega
  unfold mulStepVal
  rw [xorLow_lt (!z) (show doubleVal n kap K B < 2 ^ n by omega),
    addLow_lt (xorAll_lt (!z) (show doubleVal n kap K B < 2 ^ n by omega)),
    wrapVal_mod hA hV hok, Nat.mod_eq_of_lt hS, xorLow_lt (!z) hS,
    fixLow_lt hK1 (xorAll_lt (!z) hS)]
  have hval : (xorAll (!z) n ((A + xorAll (!z) n (doubleVal n kap K B)) % (2 ^ n - K)) :
      ZMod (2 ^ n - K)) = 2 * B + (if z then (A : ZMod (2 ^ n - K)) else -A) := by
    rw [xorAll_zmod (!z) hK hK1 hS, ZMod.natCast_mod, Nat.cast_add,
      xorAll_zmod (!z) hK hK1 (show doubleVal n kap K B < 2 ^ n by omega), eD]
    cases z
    · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false]; ring
    · simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true]; ring
  by_cases hf : fix = 0
  · rw [if_pos hf]; exact ⟨hval, hV2⟩
  · rw [if_neg hf]
    obtain ⟨hz1, hz2⟩ := hz hf
    exact ⟨by rw [zswapVal_zmod hz1, hval], hz2⟩

#verify_clean halveVal_zmod
#verify_clean doubleVal_zmod
#verify_clean divStep_zmod
#verify_clean mulStepVal_zmod

end FormalRV.Audit.IonQ.Compilation.Run
