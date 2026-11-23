import FormalRV.Audit.IonQ.Semantic.Compilation.Run.ModNeg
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
* `CompOk`, `complVal_eq`: the complement is `2^n − 1 − T − K` unless subtracting `K` from its low
  `kap` bits borrows;
* `SubOk`, `subVal_mod`: the subtraction `T − X` modulo `p`, when its complements and addition
  are exact;
* `NegOk`, `negVal_mod`: the negation modulo `p`, when its complement is exact and its value is
  `0` or has a top `tau` bit unlike its low bit.

These failure sets are the approximate arithmetic's, which the paper's failure rate bounds.
-/

set_option autoImplicit false

namespace FormalRV.Audit.IonQ.Compilation.Run

open FormalRV.QParamSpec.BasisCarryTree (carryAtB carryAtB_iff)
open GEWordContract (setRegN)

/-- A register written over the low `kap` bits of a number, the rest kept. -/
private theorem setRegN_low (z kap v : Nat) :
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
  · simp only [decide_eq_true hc, if_true, if_pos hc] at hov ⊢
    have hK : K < 2 ^ kap := by omega
    rw [Nat.add_mod, Nat.mod_eq_of_lt hK, Nat.mod_eq_of_lt (by omega : K + S % 2 ^ kap < 2 ^ kap)]
    have := Nat.mod_add_div S (2 ^ kap)
    omega
  · simp only [decide_eq_false hc, if_neg hc, Bool.false_eq_true, if_false, Nat.zero_add,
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
  · rw [Nat.mod_eq_of_lt (by omega), if_neg (by omega), Nat.add_zero, Nat.mod_eq_of_lt hs]
  · have h2 : X + T < 2 * 2 ^ n := by omega
    rw [if_pos hs, show (X + T) % 2 ^ n = X + T - 2 ^ n by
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
    rw [Nat.sub_zero, htop, if_pos rfl, Nat.xor_self, Nat.mod_self]
  · rcases h2 with h2 | h2
    · exact absurd h2 h0
    · rw [h2, if_neg Bool.false_ne_true, Nat.xor_zero, Nat.mod_eq_of_lt (by omega)]

#verify_clean wrapVal_eq
#verify_clean wrapVal_mod
#verify_clean complVal_eq
#verify_clean subVal_mod
#verify_clean negVal_mod

end FormalRV.Audit.IonQ.Compilation.Run
