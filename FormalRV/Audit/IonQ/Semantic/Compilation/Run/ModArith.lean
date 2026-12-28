import FormalRV.Audit.IonQ.Semantic.Compilation.Run.Slices
import FormalRV.QParamSpec.Basis.Arithmetic.CarryAddBridge

/-!
# The modular operations modulo `p = 2^n − K`

The runs give each modular gadget's register as a function of bits (`ModAdd.wrapVal`,
`ModSub.complVal`, `subVal`, `ModNeg.negVal`).  This module reads them modulo `p = 2^n − K`: on
reduced operands each is the reduced residue, outside a failure set it names.

* `setRegN_low`: a register written over the low bits (the carry as the overflow is
  `BasisCarryTree.carryAtB_iff`);
* `wrapVal_eq`, `AddOk`, `wrapVal_mod`: the wrap addition is addition modulo `p` unless the sum
  lies in `[p, 2^n)` or adding `K` after the carry overflows the low `kap` bits;
  `wrapVal_zmod0`: congruent to the sum, not reduced, unless the low bits overflow;
* `CompOk`, `complVal_eq`: the complement is `2^n − 1 − T − K` unless subtracting `K` from its low
  `kap` bits borrows;
* `SubOk`, `subVal_mod`: the subtraction `T − X` modulo `p`, when its complements and addition
  are exact;
* `NegOk`, `negVal_mod`: the negation modulo `p`, when its complement is exact and its value is
  `0` or has a top `tau` bit unlike its low bit.

* `wrapS`, `wrapC`, `wrapVal_gen`, `WrapExact`, `wrapVal_zmod`: the wrap addition into the top
  `w` bits of a target of `t + w` bits adds `2^t·X` modulo `2^(t + w) − K` unless adding `K`
  after the carry overflows the low `kap` bits;
* `complCVal_eq`, `WrapSubExact`, `wrapSubVal_pos`, `wrapSubVal_zmod`: the wrap subtraction
  subtracts `2^t·X` modulo `2^(t + w) − K` when its complements and addition are exact;
* `localAddVal_eq`, `LocalSubExact`, `localSubVal_eq`: the addition into a window, and the
  subtraction from it, are exact when the window does not carry out or borrow;
* `dSign`, `DigitExact`, `digitVal_int`, `DigitsExact`, `digitsVal_int`: the five digits of the
  constant add the signed digit sum times the slice, when each is exact.

These failure sets are the approximate arithmetic's, which the paper's failure rate bounds.
-/

set_option autoImplicit false

namespace FormalRV.Audit.IonQ.Compilation.Run

open FormalRV.QParamSpec.BasisCarryTree (carryAtB carryAtB_iff carryAtB_congr_below)
open FormalRV.Audit.Shared.WordContract (setRegN)

/-- A register written over the low `kap` bits of a number, the rest kept. -/
theorem setRegN_low (z kap v : Nat) :
    setRegN z 0 kap v = v % 2 ^ kap + 2 ^ kap * (z / 2 ^ kap) := by
  unfold setRegN
  simp [Nat.shiftRight_eq_div_pow, Nat.mod_one]

/-- **The wrap addition's value**: the `w`-bit sum, and `K` added into its low `kap` bits when
the addition carried out, when that does not overflow the low bits. -/
theorem wrapVal_eq {w kap K X T : Nat} (hX : X < 2 ^ w) (hT : T < 2 ^ w)
    (hov : (X + T) % 2 ^ w % 2 ^ kap + (if 2 ^ w ≤ X + T then K else 0) < 2 ^ kap) :
    wrapVal w kap 0 K X T = (X + T) % 2 ^ w + (if 2 ^ w ≤ X + T then K else 0) := by
  have hs : setRegN T 0 w (X + (T >>> 0)) = (X + T) % 2 ^ w := by
    rw [Nat.shiftRight_zero, setRegN_low, Nat.div_eq_of_lt hT, Nat.mul_zero, Nat.add_zero]
  unfold wrapVal wrapCarry
  rw [hs, Nat.shiftRight_zero, carryAtB_iff hX hT, setRegN_low]
  generalize (X + T) % 2 ^ w = S at hov ⊢
  by_cases hc : 2 ^ w ≤ X + T
  · simp only [decide_eq_true hc, ite_true, ite_eq_left hc] at hov ⊢
    have hK : K < 2 ^ kap := by omega
    rw [Nat.add_mod, Nat.mod_eq_of_lt hK, Nat.mod_eq_of_lt (by omega : K + S % 2 ^ kap < 2 ^ kap)]
    have := Nat.mod_add_div S (2 ^ kap)
    omega
  · simp only [decide_eq_false hc, ite_eq_right hc, Bool.false_eq_true, ite_false, Nat.zero_add,
      Nat.add_zero] at hov ⊢
    exact (Nat.mod_add_div S (2 ^ kap))

/-! ## Modulo `p = 2^n − K` -/

/-- **The wrap addition of `X` to `T` is exact**: the sum avoids `[2^n − K, 2^n)`, and adding `K`
after a carry does not overflow the low `kap` bits. -/
def AddOk (n kap K X T : Nat) : Prop :=
  (X + T < 2 ^ n - K ∨ 2 ^ n ≤ X + T) ∧
    (X + T) % 2 ^ n % 2 ^ kap + (if 2 ^ n ≤ X + T then K else 0) < 2 ^ kap

/-- **The wrap addition is addition modulo `2^n − K`** on reduced operands, when exact. -/
theorem wrapVal_mod {n kap K X T : Nat} (hX : X < 2 ^ n - K) (hT : T < 2 ^ n - K)
    (h : AddOk n kap K X T) : wrapVal n kap 0 K X T = (X + T) % (2 ^ n - K) := by
  rw [wrapVal_eq (by omega) (by omega) h.2]
  rcases h.1 with hs | hs
  · rw [Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega), Nat.add_zero, Nat.mod_eq_of_lt hs]
  · have h2 : X + T < 2 * 2 ^ n := by omega
    rw [ite_eq_left hs, show (X + T) % 2 ^ n = X + T - 2 ^ n by
        rw [Nat.mod_eq_sub_mod hs, Nat.mod_eq_of_lt (by omega)],
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- **The complement is exact**: subtracting `K` from its low `kap` bits does not borrow. -/
def CompOk (n kap K T : Nat) : Prop := K ≤ cmplN n T % 2 ^ kap

/-- **The complement's value**, when exact: `2^n − 1 − T − K`. -/
theorem complVal_eq {n kap K T : Nat} (hT : T < 2 ^ n) (hK : K ≤ 2 ^ kap) (h : CompOk n kap K T) :
    complVal n kap K T = 2 ^ n - 1 - T - K := by
  have hc : cmplN n T = 2 ^ n - 1 - T := by unfold cmplN; rw [Nat.mod_eq_of_lt hT]
  unfold complVal
  rw [setRegN_low]
  unfold CompOk at h
  generalize cmplN n T = c at h hc ⊢
  have h1 := Nat.mod_add_div c (2 ^ kap)
  have h2 := Nat.mod_lt c (show 0 < 2 ^ kap by positivity)
  rw [show 2 ^ kap - K + c = (c % 2 ^ kap - K) + 2 ^ kap * (c / 2 ^ kap + 1) by
      rw [Nat.mul_add, Nat.mul_one]; omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

/-- **The modular subtraction is exact**: its two complements and its wrap addition are. -/
def SubOk (n kap K X T : Nat) : Prop :=
  CompOk n kap K T ∧ AddOk n kap K X (2 ^ n - 1 - T - K) ∧
    CompOk n kap K ((X + (2 ^ n - 1 - T - K)) % (2 ^ n - K))

/-- **The modular subtraction subtracts modulo `2^n − K`**: the target `T` loses the operand
`X`, on reduced operands, when exact. -/
theorem subVal_mod {n kap K X T : Nat} (hK : K ≤ 2 ^ kap) (hX : X < 2 ^ n - K)
    (hT : T < 2 ^ n - K) (h : SubOk n kap K X T) :
    subVal n kap K X T = (T + (2 ^ n - K) - X) % (2 ^ n - K) := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold subVal
  rw [complVal_eq (by omega) hK h1, wrapVal_mod hX (by omega) h2]
  have hY := Nat.mod_lt (X + (2 ^ n - 1 - T - K)) (show 0 < 2 ^ n - K by omega)
  rw [complVal_eq (by omega) hK h3]
  generalize hN : 2 ^ n = N at *
  by_cases hxt : X ≤ T
  · rw [Nat.mod_eq_of_lt (show X + (N - 1 - T - K) < N - K by omega),
      Nat.mod_eq_sub_mod (show N - K ≤ T + (N - K) - X by omega),
      Nat.mod_eq_of_lt (show T + (N - K) - X - (N - K) < N - K by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (show N - K ≤ X + (N - 1 - T - K) by omega),
      Nat.mod_eq_of_lt (show X + (N - 1 - T - K) - (N - K) < N - K by omega),
      Nat.mod_eq_of_lt (show T + (N - K) - X < N - K by omega)]
    omega

/-- **The modular negation is exact**: its complement is, and its value is `0` or does not have
its top `tau` bits all equal to its low bit. -/
def NegOk (n kap tau K T : Nat) : Prop :=
  CompOk n kap (K - 1) T ∧ (T = 0 ∨ topAll n tau (2 ^ n - K - T) = false)

/-- **The modular negation negates modulo `2^n − K`** on reduced operands, when exact, for a
modulus whose top `tau` bits equal its low bit. -/
theorem negVal_mod {n kap tau K T : Nat} (hK1 : 1 ≤ K) (hK : K - 1 ≤ 2 ^ kap)
    (hT : T < 2 ^ n - K) (htop : topAll n tau (2 ^ n - K) = true) (h : NegOk n kap tau K T) :
    negVal n kap tau K T = (2 ^ n - K - T) % (2 ^ n - K) := by
  obtain ⟨h1, h2⟩ := h
  unfold negVal
  rw [complVal_eq (by omega) hK h1, show 2 ^ n - 1 - T - (K - 1) = 2 ^ n - K - T by omega]
  by_cases h0 : T = 0
  · subst h0
    rw [Nat.sub_zero, htop, ite_eq_left rfl, Nat.xor_self, Nat.mod_self]
  · rcases h2 with h2 | h2
    · exact absurd h2 h0
    · rw [h2, ite_eq_right Bool.false_ne_true, Nat.xor_zero, Nat.mod_eq_of_lt (by omega)]

/-! ## Into the top bits of a register, and digits -/

/-- The target after the wrap addition's `w`-bit sum, before `K` is added. -/
def wrapS (w t X T : Nat) : Nat := T % 2 ^ t + 2 ^ t * ((X % 2 ^ w + T / 2 ^ t) % 2 ^ w)

/-- The wrap addition carries out. -/
def wrapC (w t X T : Nat) : Prop := 2 ^ w ≤ X % 2 ^ w + T / 2 ^ t

instance (w t X T : Nat) : Decidable (wrapC w t X T) := Nat.decLe _ _

/-- **The wrap addition into the top `w` bits of a target of `t + w` bits**: the addend's low `w`
bits added at `2^t`, `2^(t + w)` folded into `K` after a carry, when adding `K` does not overflow
the low `kap` bits. -/
theorem wrapVal_gen {w kap t K X T : Nat} (hT : T < 2 ^ (t + w))
    (hov : wrapS w t X T % 2 ^ kap + (if wrapC w t X T then K else 0) < 2 ^ kap) :
    wrapVal w kap t K X T + (if wrapC w t X T then 2 ^ (t + w) else 0) =
      T + 2 ^ t * (X % 2 ^ w) + (if wrapC w t X T then K else 0) := by
  unfold wrapS wrapC at *
  have hTh : T / 2 ^ t < 2 ^ w := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hT)
  have hx : X % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
  have hcar : carryAtB X (T >>> t) w = decide (2 ^ w ≤ X % 2 ^ w + T / 2 ^ t) := by
    rw [Nat.shiftRight_eq_div_pow, ← carryAtB_iff hx hTh]
    refine carryAtB_congr_below _ _ _ _ w (fun i hi ↦ ?_) (fun _ _ ↦ rfl) w le_rfl
    rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
  have hS : setRegN T t w (X + (T >>> t)) =
      T % 2 ^ t + 2 ^ t * ((X % 2 ^ w + T / 2 ^ t) % 2 ^ w) := by
    unfold setRegN
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt (show T < 2 ^ (t + w) from hT), Nat.mul_zero, Nat.add_zero, Nat.add_mod X,
      Nat.mod_eq_of_lt hTh]
  unfold wrapVal wrapCarry
  rw [hS, hcar, setRegN_low]
  have hTd := Nat.mod_add_div T (2 ^ t)
  generalize hSdef : T % 2 ^ t + 2 ^ t * ((X % 2 ^ w + T / 2 ^ t) % 2 ^ w) = S at hov ⊢
  have hdiv := Nat.mod_add_div S (2 ^ kap)
  have hA : (X % 2 ^ w + T / 2 ^ t) % 2 ^ w +
      (if 2 ^ w ≤ X % 2 ^ w + T / 2 ^ t then 2 ^ w else 0) = X % 2 ^ w + T / 2 ^ t := by
    by_cases hc : 2 ^ w ≤ X % 2 ^ w + T / 2 ^ t
    · rw [ite_eq_left hc, Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [ite_eq_right hc, Nat.mod_eq_of_lt (by omega), Nat.add_zero]
  have hsum := congrArg (fun z ↦ 2 ^ t * z) hA
  simp only [Nat.mul_add] at hsum
  rw [Nat.add_mod]
  by_cases hc : 2 ^ w ≤ X % 2 ^ w + T / 2 ^ t
  · simp only [hc, decide_true, ite_true] at hov hsum ⊢
    have hK : K % 2 ^ kap = K := Nat.mod_eq_of_lt (by omega)
    rw [hK, Nat.add_comm K, Nat.mod_eq_of_lt (by omega), pow_add]
    omega
  · simp only [hc, decide_false, ite_false, Bool.false_eq_true, Nat.mul_zero,
      Nat.add_zero] at hov hsum ⊢
    rw [Nat.zero_mod, Nat.zero_add, Nat.mod_mod]
    omega

/-- The written target's low bits are the target's when `kap ≤ t`. -/
theorem wrapS_low {w kap t X T : Nat} (hkt : kap ≤ t) :
    wrapS w t X T % 2 ^ kap = T % 2 ^ kap := by
  unfold wrapS
  obtain ⟨d, rfl⟩ : ∃ d, t = kap + d := ⟨t - kap, by omega⟩
  rw [pow_add, Nat.mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_mul_right_mod]

/-- **`2^n` is `K` modulo `2^n − K`.** -/
theorem two_pow_zmod {n K : Nat} (hK : K ≤ 2 ^ n) :
    ((2 ^ n : ℕ) : ZMod (2 ^ n - K)) = (K : ZMod (2 ^ n - K)) := by
  rw [congrArg (Nat.cast : ℕ → ZMod (2 ^ n - K)) (show 2 ^ n = (2 ^ n - K) + K by omega),
    Nat.cast_add, ZMod.natCast_self, zero_add]

/-- **The wrap addition adds modulo `2^n − K`** on any operands below `2^n`, its value below
`2^n`, when adding `K` after a carry does not overflow the low `kap` bits; the sum need not be
reduced. -/
theorem wrapVal_zmod0 {n kap K X T : Nat} (hk : kap ≤ n) (hK : K ≤ 2 ^ n) (hX : X < 2 ^ n)
    (hT : T < 2 ^ n)
    (h : (X + T) % 2 ^ n % 2 ^ kap + (if 2 ^ n ≤ X + T then K else 0) < 2 ^ kap) :
    (wrapVal n kap 0 K X T : ZMod (2 ^ n - K)) = X + T ∧ wrapVal n kap 0 K X T < 2 ^ n := by
  rw [wrapVal_eq hX hT h]
  have hpow : 2 ^ n = 2 ^ kap * 2 ^ (n - kap) := by rw [← pow_add, Nat.add_sub_cancel' hk]
  have key : ∀ S, S < 2 ^ n → S % 2 ^ kap + K < 2 ^ kap → S + K < 2 ^ n := by
    intro S hS hS2
    have h1 := Nat.mod_add_div S (2 ^ kap)
    have hq : S / 2 ^ kap + 1 ≤ 2 ^ (n - kap) := by
      rw [Nat.add_one_le_iff, Nat.div_lt_iff_lt_mul (by positivity), Nat.mul_comm, ← hpow]
      exact hS
    have hq2 := Nat.mul_le_mul_left (2 ^ kap) hq
    rw [Nat.mul_add, Nat.mul_one, ← hpow] at hq2
    omega
  split_ifs at h ⊢ with hc
  · have e : (X + T) % 2 ^ n = X + T - 2 ^ n := by
      rw [Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt (by omega)]
    have hb := key _ (Nat.mod_lt _ (by positivity)) h
    rw [e] at hb ⊢
    refine ⟨?_, hb⟩
    rw [Nat.cast_add, Nat.cast_sub hc, two_pow_zmod hK]
    push_cast; ring
  · rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega : X + T < 2 ^ n)]
    exact ⟨by push_cast; ring, by omega⟩

/-- When the wrap addition is exact: the target fits, and adding `K` after a carry does not
overflow the low `kap` bits. -/
def WrapExact (w kap t K X T : Nat) : Prop :=
  T < 2 ^ (t + w) ∧ wrapS w t X T % 2 ^ kap + (if wrapC w t X T then K else 0) < 2 ^ kap

/-- **The wrap addition adds at `2^t` modulo `2^m − K`**, `m = t + w`, when exact. -/
theorem wrapVal_zmod {w kap t K X T m : Nat} (hm : t + w = m) (hK : K ≤ 2 ^ m)
    (hw : WrapExact w kap t K X T) :
    ((wrapVal w kap t K X T : ℕ) : ZMod (2 ^ m - K)) = T + 2 ^ t * (X % 2 ^ w : ℕ) := by
  subst hm
  have h := congrArg (fun z : ℕ ↦ (z : ZMod (2 ^ (t + w) - K)))
    (wrapVal_gen (kap := kap) (K := K) hw.1 hw.2)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at h
  split_ifs at h
  · rw [two_pow_zmod hK] at h
    push_cast at h ⊢
    linear_combination h
  · push_cast at h ⊢
    linear_combination h

/-- **The complement after `K` is added into the low bits**: `2^n − 1 − T − K`, when the low
`kap` bits do not overflow and the sum fits. -/
theorem complCVal_eq {n kap K T : Nat} (hT : T + K < 2 ^ n) (hov : T % 2 ^ kap + K < 2 ^ kap) :
    complCVal n kap K T = 2 ^ n - 1 - T - K := by
  unfold complCVal cmplN
  rw [setRegN_low]
  have h1 := Nat.mod_add_div T (2 ^ kap)
  have hK : (K + T) % 2 ^ kap = T % 2 ^ kap + K := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show K < 2 ^ kap by omega), Nat.add_comm,
      Nat.mod_eq_of_lt hov]
  rw [hK, show T % 2 ^ kap + K + 2 ^ kap * (T / 2 ^ kap) = T + K by omega,
    Nat.mod_eq_of_lt hT]
  omega

/-- When the wrap subtraction is exact: both complements and the wrap addition. -/
def WrapSubExact (w kap t K X T : Nat) : Prop :=
  T + K < 2 ^ (t + w) ∧ T % 2 ^ kap + K < 2 ^ kap ∧
    wrapS w t X (2 ^ (t + w) - 1 - T - K) % 2 ^ kap +
      (if wrapC w t X (2 ^ (t + w) - 1 - T - K) then K else 0) < 2 ^ kap ∧
    wrapVal w kap t K X (2 ^ (t + w) - 1 - T - K) + K < 2 ^ (t + w) ∧
    wrapVal w kap t K X (2 ^ (t + w) - 1 - T - K) % 2 ^ kap + K < 2 ^ kap

/-- **The wrap subtraction subtracts at `2^t` modulo `2^(t + w) − K`**: with `c` the carry of its
wrap addition, `wrapSubVal + 2^t·x = T + c·(2^(t + w) − K)`. -/
theorem wrapSubVal_pos {w kap t K X T : Nat} (hK : K ≤ 2 ^ (t + w))
    (h : WrapSubExact w kap t K X T) :
    wrapSubVal w kap t K X T + 2 ^ t * (X % 2 ^ w) = T +
      (if wrapC w t X (2 ^ (t + w) - 1 - T - K) then 2 ^ (t + w) - K else 0) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold wrapSubVal
  rw [complCVal_eq h1 h2]
  have hw := wrapVal_gen (X := X) (show 2 ^ (t + w) - 1 - T - K < 2 ^ (t + w) by omega) h3
  rw [complCVal_eq h4 h5]
  split_ifs at hw ⊢ with hc
  · omega
  · omega

/-- **The addition into a window is exact addition at `2^t`** when it does not carry out of the
window. -/
theorem localAddVal_eq {w rr t X T : Nat}
    (h : T / 2 ^ t % 2 ^ (w + rr) + X % 2 ^ w < 2 ^ (w + rr)) :
    localAddVal w rr t X T = T + 2 ^ t * (X % 2 ^ w) := by
  unfold localAddVal setRegN
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have h1 : (X % 2 ^ w + T / 2 ^ t) % 2 ^ (w + rr) = X % 2 ^ w + T / 2 ^ t % 2 ^ (w + rr) := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show X % 2 ^ w < 2 ^ (w + rr) from lt_of_lt_of_le
      (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.mod_eq_of_lt (by omega)]
  rw [h1]
  have hT1 := Nat.mod_add_div T (2 ^ t)
  have hT2 := Nat.mod_add_div (T / 2 ^ t) (2 ^ (w + rr))
  rw [Nat.div_div_eq_div_mul, ← pow_add] at hT2
  have e := congrArg (fun z ↦ 2 ^ t * z) hT2
  simp only [Nat.mul_add, ← Nat.mul_assoc, ← pow_add] at e
  rw [Nat.mul_add]
  omega

/-- When the subtraction from a window is exact: both complements and the window's addition. -/
def LocalSubExact (n kap K w rr t X T : Nat) : Prop :=
  T + K < 2 ^ n ∧ T % 2 ^ kap + K < 2 ^ kap ∧
    (2 ^ n - 1 - T - K) / 2 ^ t % 2 ^ (w + rr) + X % 2 ^ w < 2 ^ (w + rr) ∧
    2 ^ t * (X % 2 ^ w) ≤ T ∧
    (2 ^ n - 1 - T - K + 2 ^ t * (X % 2 ^ w)) % 2 ^ kap + K < 2 ^ kap

/-- **The subtraction from a window is exact subtraction at `2^t`**, when exact. -/
theorem localSubVal_eq {n kap K w rr t X T : Nat} (h : LocalSubExact n kap K w rr t X T) :
    localSubVal n kap K w rr t X T = T - 2 ^ t * (X % 2 ^ w) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold localSubVal
  rw [complCVal_eq h1 h2]
  have hl := localAddVal_eq (rr := rr) (t := t) (X := X) h3
  unfold localAddVal at hl
  rw [hl, complCVal_eq (by omega) h5]
  omega

/-! ## Digits -/

/-- The sign of a digit: `+1` for `sg = 0`, `−1` otherwise. -/
def dSign (sg : Nat) : ℤ := if sg = 0 then 1 else -1

/-- The flipped digit has the opposite sign. -/
theorem dSign_flip (s : Nat) : dSign (1 - s) = -dSign s := by
  unfold dSign; split_ifs <;> omega

/-- When a digit is exact: its window addition does not carry out, or its subtraction is exact. -/
def DigitExact (sg n kap K w rr t X T : Nat) : Prop :=
  if sg = 0 then T / 2 ^ t % 2 ^ (w + rr) + X % 2 ^ w < 2 ^ (w + rr)
  else LocalSubExact n kap K w rr t X T

/-- **A digit adds or subtracts at `2^t`**, when exact. -/
theorem digitVal_int {sg n kap K w rr t X T : Nat} (h : DigitExact sg n kap K w rr t X T) :
    (digitVal sg n kap K w rr t X T : ℤ) = T + dSign sg * (2 ^ t * (X % 2 ^ w) : ℕ) := by
  unfold digitVal dSign
  unfold DigitExact at h
  split_ifs at h ⊢ with hs
  · rw [localAddVal_eq h]; push_cast; ring
  · rw [localSubVal_eq h, Nat.cast_sub h.2.2.2.1]; ring

/-- When the first `k` digits are exact, each on the target the digits before it leave. -/
def DigitsExact (sg t : Nat → Nat) (n kap K w rr X : Nat) : Nat → Nat → Prop
  | 0, _ => True
  | k + 1, T => DigitsExact sg t n kap K w rr X k T ∧
      DigitExact (sg k) n kap K w rr (t k) X (digitsVal sg t n kap K w rr X k T)

/-- **The digits add the signed digit sum times the slice**, when exact. -/
theorem digitsVal_int {sg t : Nat → Nat} {n kap K w rr X : Nat} :
    ∀ k T, DigitsExact sg t n kap K w rr X k T →
      (digitsVal sg t n kap K w rr X k T : ℤ) =
        T + (∑ j ∈ Finset.range k, dSign (sg j) * 2 ^ t j) * (X % 2 ^ w : ℕ)
  | 0, T, _ => by simp [digitsVal]
  | k + 1, T, ⟨h1, h2⟩ => by
      show (digitVal (sg k) n kap K w rr (t k) X (digitsVal sg t n kap K w rr X k T) : ℤ) = _
      rw [digitVal_int h2, digitsVal_int k T h1, Finset.sum_range_succ]
      push_cast
      ring

/-- **The wrap subtraction subtracts at `2^t` modulo `2^m − K`**, `m = t + w`, when exact. -/
theorem wrapSubVal_zmod {w kap t K X T m : Nat} (hm : t + w = m) (hK : K ≤ 2 ^ m)
    (h : WrapSubExact w kap t K X T) :
    ((wrapSubVal w kap t K X T : ℕ) : ZMod (2 ^ m - K)) = T - 2 ^ t * (X % 2 ^ w : ℕ) := by
  subst hm
  have e := congrArg (fun z : ℕ ↦ (z : ZMod (2 ^ (t + w) - K))) (wrapSubVal_pos hK h)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at e
  split_ifs at e
  · rw [ZMod.natCast_self, add_zero] at e
    push_cast at e ⊢
    linear_combination e
  · push_cast at e ⊢
    linear_combination e

#verify_clean wrapVal_eq
#verify_clean wrapVal_mod
#verify_clean complVal_eq
#verify_clean subVal_mod
#verify_clean negVal_mod
#verify_clean wrapVal_zmod
#verify_clean wrapSubVal_zmod
#verify_clean localSubVal_eq
#verify_clean digitsVal_int

end FormalRV.Audit.IonQ.Compilation.Run
