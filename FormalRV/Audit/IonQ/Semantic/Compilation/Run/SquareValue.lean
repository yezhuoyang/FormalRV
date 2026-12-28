import FormalRV.Audit.IonQ.Semantic.Compilation.Run.Square

/-!
# The squarer computes the square

`Square.sqVal n X V` is the square register after `iqSquare`, written as the gadget runs: a
subtraction of the argument, then for each bit a sign extension and a subtraction of the bit's
addend, then a flip of the top bit.  From a clear register this is the square of the argument's
`n` low bits.

The register is read as a signed number.  Before the step of bit `i` it holds, on `n + 1 + i`
bits in two's complement, `sqSigned x i = x² − 4^i·Y·(Y + 1)` with `Y = x / 2^i`:

* `sqSigned_bounds`: this number fits `n + 1 + i` signed bits, so the copy of the top bit one
  place up is a sign extension;
* `sqSigned_succ`: the step's addend, shifted to bit `2·i + 1`, takes it to the number of the
  next bit, up to a multiple of `2^(n + 2 + i)`;
* `sqLoop_inv`: so the register holds `sqSigned x i` modulo `2^(n + 1 + i)` after `i` steps;
* `sqVal_zero`: after the last step it holds `x² − 2^(2n−1)·x_(n−1)` modulo `2^(2n)`, and the
  flip of the top bit under the argument's top bit leaves `x²`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.IonQ.Compilation.Run

open FormalRV.Audit.Shared.WordContract (setRegN)

/-! ## Bits and powers of two -/

/-- Below `2^t`, flipping bit `t` adds `2^t`. -/
theorem xor_two_pow_of_lt {V t : Nat} (h : V < 2 ^ t) : V ^^^ 2 ^ t = 2 ^ t + V := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  rcases Nat.lt_trichotomy q t with hq | rfl | hq
  · rw [Nat.testBit_two_pow_add_gt hq]
    simp [Nat.ne_of_gt hq]
  · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow h]
    simp
  · have h1 : V < 2 ^ q :=
      Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt hq))
    have h2 : 2 ^ t + V < 2 ^ q := by
      have h3 : 2 ^ (t + 1) ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
      rw [pow_succ] at h3
      omega
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
    simp [Nat.ne_of_lt hq]

/-- With bit `t` on top, flipping it subtracts `2^t`. -/
theorem xor_two_pow_of_ge {V t : Nat} (h1 : 2 ^ t ≤ V) (h2 : V < 2 ^ (t + 1)) :
    V ^^^ 2 ^ t = V - 2 ^ t := by
  have hU : V - 2 ^ t < 2 ^ t := by
    rw [pow_succ] at h2
    omega
  have e := xor_two_pow_of_lt hU
  rw [show 2 ^ t + (V - 2 ^ t) = V by omega] at e
  calc V ^^^ 2 ^ t = (V - 2 ^ t) ^^^ 2 ^ t ^^^ 2 ^ t := by rw [e]
    _ = V - 2 ^ t := Nat.xor_xor_cancel_right _ _

/-- A number below `P`, congruent to a signed number of half the range: it is the signed
number, or the signed number plus `P`. -/
theorem signed_cases {R s q P H : ℤ} (h : R = s + q * P) (h0 : 0 ≤ R) (h1 : R < P)
    (hs0 : -H ≤ s) (hs1 : s < H) (hP : P = 2 * H) :
    (0 ≤ s ∧ R = s) ∨ (s < 0 ∧ R = s + P) := by
  have hq0 : 0 ≤ q := by
    by_contra hneg
    have hq : q ≤ -1 := by omega
    have := mul_le_mul_of_nonneg_right hq (by linarith : (0 : ℤ) ≤ P)
    linarith
  have hq1 : q ≤ 1 := by
    by_contra hbig
    have hq : 2 ≤ q := by omega
    have := mul_le_mul_of_nonneg_right hq (by linarith : (0 : ℤ) ≤ P)
    linarith
  rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩

/-- Two numbers below `P` that differ by a multiple of `P` are equal. -/
theorem mod_unique {R s q P : ℤ} (h : R = s + q * P) (h0 : 0 ≤ R) (h1 : R < P) (hs0 : 0 ≤ s)
    (hs1 : s < P) : R = s := by
  have hq0 : 0 ≤ q := by
    by_contra hneg
    have hq : q ≤ -1 := by omega
    have := mul_le_mul_of_nonneg_right hq (by linarith : (0 : ℤ) ≤ P)
    linarith
  have hq1 : q ≤ 0 := by
    by_contra hbig
    have hq : 1 ≤ q := by omega
    have := mul_le_mul_of_nonneg_right hq (by linarith : (0 : ℤ) ≤ P)
    linarith
  have hq : q = 0 := by omega
  rw [h, hq]
  ring

/-! ## The subtraction in a window that reaches the top -/

/-- **A subtraction in a window that reaches the top of a number**: the number minus the
shifted addend, up to a multiple of the top power. -/
theorem subWin_eq {t m A V : Nat} (hV : V < 2 ^ (t + m)) :
    subWin t m A V < 2 ^ (t + m) ∧
      ∃ k, subWin t m A V + 2 ^ t * A = V + 2 ^ (t + m) * k := by
  have hP := Nat.two_pow_pos m
  have hT := Nat.two_pow_pos t
  have hsh : V >>> (t + m) = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt hV
  have hdm := Nat.div_add_mod V (2 ^ t)
  have hml := Nat.mod_lt V hT
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = V >>> t := ⟨_, rfl⟩
  have hYdiv : Y = V / 2 ^ t := by rw [hYd, Nat.shiftRight_eq_div_pow]
  have hY : Y < 2 ^ m := by
    rw [hYdiv, Nat.div_lt_iff_lt_mul hT, ← pow_add, Nat.add_comm]
    exact hV
  obtain ⟨B, hB⟩ : ∃ B, B = A + cmplN m Y := ⟨_, rfl⟩
  have hc : cmplN m B < 2 ^ m := cmplN_lt m B
  have hkey : cmplN m B + A = Y + 2 ^ m * (B / 2 ^ m) := by
    have h1 := Nat.div_add_mod B (2 ^ m)
    have h2 := Nat.mod_lt B hP
    have h3 : cmplN m Y = 2 ^ m - 1 - Y := by
      unfold cmplN
      rw [Nat.mod_eq_of_lt hY]
    have h4 : cmplN m B = 2 ^ m - 1 - B % 2 ^ m := rfl
    omega
  have hval : subWin t m A V = V % 2 ^ t + 2 ^ t * cmplN m B := by
    unfold subWin setRegN
    rw [← hYd, ← hB, hsh, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hc]
  have e1 : 2 ^ t * cmplN m B + 2 ^ t * A = 2 ^ t * (V / 2 ^ t) + 2 ^ (t + m) * (B / 2 ^ m) := by
    rw [← Nat.mul_add, hkey, Nat.mul_add, ← Nat.mul_assoc, ← pow_add, hYdiv]
  refine ⟨?_, B / 2 ^ m, ?_⟩
  · rw [hval, pow_add]
    have h5 : 2 ^ t * cmplN m B + 2 ^ t ≤ 2 ^ t * 2 ^ m := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ hc
    omega
  · rw [hval]
    omega

/-! ## The signed value of the square register -/

/-- **The signed value of the square register before the step of bit `i`**:
`x² − 4^i·Y·(Y + 1)` with `Y = x / 2^i`. -/
def sqSigned (x i : Nat) : ℤ :=
  (x : ℤ) ^ 2 - 4 ^ i * ((x / 2 ^ i : ℕ) : ℤ) * (((x / 2 ^ i : ℕ) : ℤ) + 1)

/-- The signed value fits `n + 1 + i` signed bits. -/
theorem sqSigned_bounds {n x i : Nat} (hx : x < 2 ^ n) :
    -(2 : ℤ) ^ (n + i) ≤ sqSigned x i ∧ sqSigned x i < 2 ^ (n + i) := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = 2 ^ i := ⟨_, rfl⟩
  have hapos : 0 < a := by
    rw [ha]
    exact Nat.two_pow_pos i
  have hdm := Nat.div_add_mod x a
  have hL := Nat.mod_lt x hapos
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ, Y = x / a := ⟨_, rfl⟩
  obtain ⟨L, hLd⟩ : ∃ L : ℕ, L = x % a := ⟨_, rfl⟩
  rw [← hY, ← hLd] at hdm
  rw [← hLd] at hL
  obtain ⟨N, hNd⟩ : ∃ N : ℕ, N = 2 ^ n := ⟨_, rfl⟩
  rw [← hNd] at hx
  have h4 : (4 : ℤ) ^ i = (a : ℤ) * a := by
    rw [ha]
    push_cast
    rw [← mul_pow]
    norm_num
  have hN : (2 : ℤ) ^ (n + i) = (N : ℤ) * (a : ℤ) := by
    rw [ha, hNd]
    push_cast
    rw [pow_add]
  have hxz : (x : ℤ) = a * Y + L := by exact_mod_cast hdm.symm
  have hxN : (a : ℤ) * Y + L + 1 ≤ N := by
    rw [← hxz]
    exact_mod_cast hx
  have hLa : (L : ℤ) + 1 ≤ a := by exact_mod_cast hL
  have hY0 : (0 : ℤ) ≤ Y := by positivity
  have hL0 : (0 : ℤ) ≤ L := by positivity
  have ha0 : (0 : ℤ) < a := by exact_mod_cast hapos
  have hprod := mul_le_mul_of_nonneg_left hxN ha0.le
  unfold sqSigned
  rw [← ha, ← hY, h4, hN, hxz]
  constructor
  · nlinarith [mul_nonneg (mul_nonneg ha0.le hY0) hL0, mul_nonneg hL0 hL0, mul_nonneg ha0.le hL0]
  · nlinarith [mul_nonneg (mul_nonneg ha0.le hY0) (by linarith : (0 : ℤ) ≤ a - L),
      mul_nonneg hL0 (by linarith : (0 : ℤ) ≤ a - L)]

/-- The step's addend as a number: the bits above `i`, complemented with two ones on top when
bit `i` is set. -/
theorem sqAdd_eq {n i X : Nat} (hi : i + 2 ≤ n) :
    sqAdd n i X = if X % 2 ^ n / 2 ^ i % 2 = 1 then
      2 ^ (n + 1 - i) - 1 - X % 2 ^ n / 2 ^ (i + 1) else X % 2 ^ n / 2 ^ (i + 1) := by
  have hY' : (X >>> (i + 1)) % 2 ^ (n - 1 - i) = X % 2 ^ n / 2 ^ (i + 1) := by
    rw [Nat.shiftRight_eq_div_pow, ← Nat.mod_mul_right_div_self, ← pow_add,
      show i + 1 + (n - 1 - i) = n by omega]
  have hb : X.testBit i = decide (X % 2 ^ n / 2 ^ i % 2 = 1) := by
    rw [← Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_mod_two_pow]
    simp [show i < n by omega]
  have hlt : X % 2 ^ n / 2 ^ (i + 1) < 2 ^ (n + 1 - i) := by
    rw [← hY']
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  unfold sqAdd
  rw [hY', hb, show n - 1 - i + 2 = n + 1 - i by omega]
  by_cases hbit : X % 2 ^ n / 2 ^ i % 2 = 1
  · rw [ite_eq_left hbit, ite_eq_left (decide_eq_true hbit)]
    unfold cmplN
    rw [Nat.mod_eq_of_lt hlt]
  · rw [ite_eq_right hbit, ite_eq_right (fun h ↦ hbit (of_decide_eq_true h))]

/-- **A step takes the signed value of bit `i` to the one of bit `i + 1`**, up to a multiple
of `2^(n + 2 + i)`. -/
theorem sqSigned_succ {n i X : Nat} (hi : i + 2 ≤ n) :
    ∃ e : ℤ, sqSigned (X % 2 ^ n) (i + 1) =
      sqSigned (X % 2 ^ n) i - 2 ^ (2 * i + 1) * (sqAdd n i X : ℤ) + e * 2 ^ (n + 2 + i) := by
  rw [sqAdd_eq hi]
  obtain ⟨x, hx⟩ : ∃ x, x = X % 2 ^ n := ⟨_, rfl⟩
  rw [← hx]
  obtain ⟨Y', hY'⟩ : ∃ Y' : ℕ, Y' = x / 2 ^ (i + 1) := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y : ℕ, Y = x / 2 ^ i := ⟨_, rfl⟩
  have hdiv : Y = 2 * Y' + Y % 2 := by
    have h := Nat.div_add_mod Y 2
    have h2 : Y / 2 = Y' := by rw [hYd, hY', Nat.div_div_eq_div_mul, ← pow_succ]
    omega
  have hlt : Y' < 2 ^ (n - 1 - i) := by
    rw [hY', Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
      show n - 1 - i + (i + 1) = n by omega, hx]
    exact Nat.mod_lt _ (Nat.two_pow_pos n)
  have hle : 2 ^ (n - 1 - i) ≤ 2 ^ (n + 1 - i) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : (4 : ℤ) ^ (i + 1) = 4 * 4 ^ i := by
    rw [pow_succ]
    ring
  have h2 : (2 : ℤ) ^ (2 * i + 1) = 2 * 4 ^ i := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  have hpow : (2 : ℤ) ^ (2 * i + 1) * 2 ^ (n + 1 - i) = 2 ^ (n + 2 + i) := by
    rw [← pow_add]
    congr 1
    omega
  unfold sqSigned
  rw [← hY', ← hYd]
  by_cases hbit : Y % 2 = 1
  · have hYv : Y = 2 * Y' + 1 := by omega
    obtain ⟨c, hc⟩ : ∃ c : ℕ, c = 2 ^ (n + 1 - i) - 1 - Y' := ⟨_, rfl⟩
    have hc2 : c + Y' + 1 = 2 ^ (n + 1 - i) := by omega
    have hcz : (c : ℤ) + Y' + 1 = 2 ^ (n + 1 - i) := by exact_mod_cast hc2
    refine ⟨1, ?_⟩
    rw [ite_eq_left hbit, ← hc, hYv]
    push_cast
    rw [h4, ← hpow, h2, ← hcz]
    ring
  · have hYv : Y = 2 * Y' := by omega
    refine ⟨0, ?_⟩
    rw [ite_eq_right hbit, hYv]
    push_cast
    rw [h4, h2]
    ring

/-! ## The invariant -/

/-- **After `i` steps the square register holds the signed value of bit `i`** on `n + 1 + i`
bits, from a clear register. -/
theorem sqLoop_inv {n X : Nat} (x : Nat) (hx : x = X % 2 ^ n) :
    ∀ i, i ≤ n - 1 → sqLoop n X i (subWin 0 (n + 1) x 0) < 2 ^ (n + 1 + i) ∧
      ∃ q : ℤ, ((sqLoop n X i (subWin 0 (n + 1) x 0) : ℕ) : ℤ) =
        sqSigned x i + q * 2 ^ (n + 1 + i)
  | 0, _ => by
      obtain ⟨hlt, k, hk⟩ := subWin_eq (t := 0) (m := n + 1) (A := x) (V := 0)
        (Nat.two_pow_pos _)
      rw [Nat.zero_add] at hlt
      rw [Nat.zero_add, Nat.zero_add] at hk
      have hs0 : sqSigned x 0 = -(x : ℤ) := by
        unfold sqSigned
        rw [pow_zero, pow_zero, Nat.div_one]
        ring
      have hz : ((subWin 0 (n + 1) x 0 : ℕ) : ℤ) + ((2 ^ 0 * x : ℕ) : ℤ) =
          ((2 ^ (n + 1) * k : ℕ) : ℤ) := by exact_mod_cast hk
      push_cast at hz
      refine ⟨hlt, k, ?_⟩
      show ((subWin 0 (n + 1) x 0 : ℕ) : ℤ) = sqSigned x 0 + k * 2 ^ (n + 1)
      rw [hs0]
      linear_combination hz
  | i + 1, h => by
      obtain ⟨hlt, q, hq⟩ := sqLoop_inv x hx i (by omega)
      obtain ⟨V, hVd⟩ : ∃ V, V = sqLoop n X i (subWin 0 (n + 1) x 0) := ⟨_, rfl⟩
      rw [← hVd] at hlt hq
      have hb := sqSigned_bounds (n := n) (x := x) (i := i)
        (by rw [hx]; exact Nat.mod_lt _ (Nat.two_pow_pos n))
      have hP : (2 : ℤ) ^ (n + 1 + i) = 2 * 2 ^ (n + i) := by
        rw [show n + 1 + i = n + i + 1 by omega, pow_succ]
        ring
      have hV0 : (0 : ℤ) ≤ V := by positivity
      have hV1 : (V : ℤ) < 2 ^ (n + 1 + i) := by exact_mod_cast hlt
      have hlt1 : V < 2 ^ (n + i + 1) := by
        rw [show n + i + 1 = n + 1 + i by omega]
        exact hlt
      have hext : sqExt n i V < 2 ^ (n + 2 + i) ∧
          ∃ q' : ℤ, ((sqExt n i V : ℕ) : ℤ) = sqSigned x i + q' * 2 ^ (n + 2 + i) := by
        rcases signed_cases hq hV0 hV1 hb.1 hb.2 hP with ⟨hs, hVs⟩ | ⟨hs, hVs⟩
        · have hVlt : V < 2 ^ (n + i) := by
            have h1 : (V : ℤ) < 2 ^ (n + i) := by
              rw [hVs]
              exact hb.2
            exact_mod_cast h1
          have he : sqExt n i V = V := by
            rw [sqExt, Nat.testBit_lt_two_pow hVlt]
            unfold flipIf
            rw [ite_eq_right Bool.false_ne_true]
          rw [he]
          refine ⟨Nat.lt_of_lt_of_le hVlt (Nat.pow_le_pow_right (by norm_num) (by omega)), 0, ?_⟩
          rw [hVs]
          ring
        · have hVge : 2 ^ (n + i) ≤ V := by
            have h1 : (2 : ℤ) ^ (n + i) ≤ V := by
              rw [hVs, hP]
              linarith [hb.1]
            exact_mod_cast h1
          have he : sqExt n i V = 2 ^ (n + i + 1) + V := by
            rw [sqExt, Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hVge hlt1]
            unfold flipIf
            rw [ite_eq_left rfl]
            exact xor_two_pow_of_lt hlt1
          rw [he]
          refine ⟨?_, 1, ?_⟩
          · rw [show n + 2 + i = n + i + 1 + 1 by omega, pow_succ 2 (n + i + 1)]
            omega
          · push_cast
            rw [hVs, show n + i + 1 = n + 1 + i by omega, show n + 2 + i = n + 1 + i + 1 by omega,
              pow_succ]
            ring
      obtain ⟨hlt', q', hq'⟩ := hext
      obtain ⟨V', hV'd⟩ : ∃ V', V' = sqExt n i V := ⟨_, rfl⟩
      rw [← hV'd] at hlt' hq'
      have htm : 2 * i + 1 + (n + 1 - i) = n + 2 + i := by omega
      obtain ⟨hR, k, hk⟩ := subWin_eq (t := 2 * i + 1) (m := n + 1 - i) (A := sqAdd n i X)
        (V := V') (by rw [htm]; exact hlt')
      rw [htm] at hR hk
      obtain ⟨e, he⟩ := sqSigned_succ (n := n) (i := i) (X := X) (by omega)
      rw [← hx] at he
      have hRdef : sqLoop n X (i + 1) (subWin 0 (n + 1) x 0) =
          subWin (2 * i + 1) (n + 1 - i) (sqAdd n i X) V' := by
        rw [hV'd, hVd]
        rfl
      rw [hRdef, show n + 1 + (i + 1) = n + 2 + i by omega]
      refine ⟨hR, q' + k - e, ?_⟩
      have hkz : ((subWin (2 * i + 1) (n + 1 - i) (sqAdd n i X) V' : ℕ) : ℤ) +
          2 ^ (2 * i + 1) * (sqAdd n i X : ℤ) = V' + 2 ^ (n + 2 + i) * k := by
        exact_mod_cast hk
      rw [he]
      linear_combination hkz + hq'

/-! ## The square -/

/-- **The squarer computes the square**: from a clear register, `iqSquare` leaves the square of
the argument's `n` low bits. -/
theorem sqVal_zero {n : Nat} (hn : 1 ≤ n) (X : Nat) : sqVal n X 0 = (X % 2 ^ n) ^ 2 := by
  obtain ⟨x, hx⟩ : ∃ x, x = X % 2 ^ n := ⟨_, rfl⟩
  have hxlt : x < 2 ^ n := by
    rw [hx]
    exact Nat.mod_lt _ (Nat.two_pow_pos n)
  obtain ⟨hlt, q, hq⟩ := sqLoop_inv x hx (n - 1) (Nat.le_refl _)
  have hbitX : X.testBit (n - 1) = decide (x / 2 ^ (n - 1) % 2 = 1) := by
    rw [hx, ← Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_mod_two_pow]
    simp [show n - 1 < n by omega]
  have hYlt : x / 2 ^ (n - 1) < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_succ', show n - 1 + 1 = n by omega]
    exact hxlt
  have hx2 : x ^ 2 < 2 ^ (2 * n) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_lt_pow_left hxlt (by norm_num)
  unfold sqVal
  rw [← hx]
  obtain ⟨V, hVd⟩ : ∃ V, V = sqLoop n X (n - 1) (subWin 0 (n + 1) x 0) := ⟨_, rfl⟩
  rw [← hVd] at hlt hq ⊢
  rw [show n + 1 + (n - 1) = 2 * n by omega] at hlt hq
  have hH : (2 : ℤ) ^ (2 * n) = 2 * 2 ^ (2 * n - 1) := by
    rw [← pow_succ', show 2 * n - 1 + 1 = 2 * n by omega]
  have h4 : (4 : ℤ) ^ (n - 1) * 2 = 2 ^ (2 * n - 1) := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_succ,
      show 2 * (n - 1) + 1 = 2 * n - 1 by omega]
  have hx2z : (x : ℤ) ^ 2 < 2 ^ (2 * n) := by exact_mod_cast hx2
  have hV0 : (0 : ℤ) ≤ V := by positivity
  have hV1 : (V : ℤ) < 2 ^ (2 * n) := by exact_mod_cast hlt
  unfold sqSigned at hq
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = x / 2 ^ (n - 1) := ⟨_, rfl⟩
  rw [← hYd] at hq hbitX hYlt
  rw [hbitX]
  by_cases hbit : Y % 2 = 1
  · have hY1 : Y = 1 := by omega
    rw [hY1] at hq
    push_cast at hq
    have hq2 : (V : ℤ) = ((x : ℤ) ^ 2 - 2 ^ (2 * n - 1)) + q * 2 ^ (2 * n) := by
      rw [hq, ← h4]
      ring
    rw [decide_eq_true hbit]
    unfold flipIf
    rw [ite_eq_left rfl]
    rcases signed_cases hq2 hV0 hV1 (by linarith [sq_nonneg (x : ℤ)]) (by linarith) hH with
      ⟨hs, hVs⟩ | ⟨hs, hVs⟩
    · have hVlt : V < 2 ^ (2 * n - 1) := by
        have h1 : (V : ℤ) < 2 ^ (2 * n - 1) := by
          rw [hVs]
          linarith
        exact_mod_cast h1
      rw [xor_two_pow_of_lt hVlt]
      have h1 : ((2 ^ (2 * n - 1) + V : ℕ) : ℤ) = ((x ^ 2 : ℕ) : ℤ) := by
        push_cast
        rw [hVs]
        ring
      exact_mod_cast h1
    · have hVeq : V = x ^ 2 + 2 ^ (2 * n - 1) := by
        have h1 : (V : ℤ) = ((x ^ 2 + 2 ^ (2 * n - 1) : ℕ) : ℤ) := by
          push_cast
          rw [hVs, hH]
          ring
        exact_mod_cast h1
      rw [xor_two_pow_of_ge (by omega) (by rw [show 2 * n - 1 + 1 = 2 * n by omega]; exact hlt)]
      omega
  · have hY0 : Y = 0 := by omega
    rw [hY0] at hq
    push_cast at hq
    have hq2 : (V : ℤ) = (x : ℤ) ^ 2 + q * 2 ^ (2 * n) := by
      rw [hq]
      ring
    rw [decide_eq_false hbit]
    unfold flipIf
    rw [ite_eq_right Bool.false_ne_true]
    have h1 := mod_unique hq2 hV0 hV1 (by positivity) hx2z
    exact_mod_cast h1

/-- **The inverse squarer clears the square.** -/
theorem sqInvVal_sq {n : Nat} (hn : 1 ≤ n) (X : Nat) : sqInvVal n X ((X % 2 ^ n) ^ 2) = 0 := by
  rw [← sqVal_zero hn X, sqInv_sq]

#verify_clean sqSigned_bounds
#verify_clean sqSigned_succ
#verify_clean sqLoop_inv
#verify_clean sqVal_zero
#verify_clean sqInvVal_sq

end FormalRV.Audit.IonQ.Compilation.Run
