import FormalRV.Arithmetic.Correctness

/-!
# Layout-parametric reversible adder interface

This module defines `Adder`, the interface for a reversible in-place binary adder over the `Gate`
IR: the index functions `augendIdx` and `addendIdx` say where each operand lives relative to a base
offset, and the contract `sumCorrect` states that `circuit n q` leaves `(augend + addend) mod 2^n`
in the augend register when the ancilla block is clean, while `addendRestored`, `ancRestored` and
`frame` keep the addend, the ancillas and everything outside the block unchanged. It also defines
the register decoder `decodeReg` and the block predicate `inBlock`, with lemmas such as
`decodeReg_ext`, `decodeReg_eq_mod_of_testBit`, `decodeReg_lt_two_pow` and `decodeReg_testBit`. The
Gidney patched ripple adder and the Cuccaro adder instantiate the interface in `Arithmetic/Adder/`.
-/

namespace FormalRV.Arithmetic

open FormalRV.Framework
open FormalRV.Framework.Gate

/-- Decode the `n`-bit register sitting at positions `idx 0 … idx (n-1)`,
    LSB-first: bit `i` (at qubit `idx i`) carries weight `2^i`. -/
def decodeReg (idx : Nat → Nat) (n : Nat) (f : Nat → Bool) : Nat :=
  (List.range n).foldl (fun acc i => acc + if f (idx i) then 2 ^ i else 0) 0

/-- `p` lies in the adder block `[q, q + span)`. -/
def inBlock (q span p : Nat) : Prop := q ≤ p ∧ p < q + span

/-- **The adder interface.** At base offset `q` and width `n`, `circuit n q` runs
    on the qubit block `[q, q + span n)` and, given the ancilla block clean,
    computes `augend ← (augend + addend) mod 2^n` in place, restoring the addend
    register and the ancillas and leaving everything outside the block untouched. -/
structure Adder where
  /-- Qubits used by an `n`-bit add (block `[q, q + span n)`). -/
  span      : Nat → Nat
  /-- Qubit holding augend / running-sum bit `i` (modified in place). -/
  augendIdx : Nat → Nat → Nat
  /-- Qubit holding addend bit `i` (the value added in; restored). -/
  addendIdx : Nat → Nat → Nat
  /-- The adder's internal carry / ancilla block is clean (0) in `f`. -/
  ancClean  : (Nat → Bool) → Nat → Nat → Prop
  /-- The adder circuit at width `n`, base offset `q`. -/
  circuit   : Nat → Nat → Gate
  /-- Decode-level correctness: the augend register decodes to `(augend+addend) mod 2^n`. -/
  sumCorrect : ∀ n q f, ancClean f n q →
      decodeReg (augendIdx q) n (Gate.applyNat (circuit n q) f)
        = (decodeReg (augendIdx q) n f + decodeReg (addendIdx q) n f) % 2 ^ n
  /-- The addend register is restored bit-for-bit. -/
  addendRestored : ∀ n q f, ancClean f n q → ∀ i, i < n →
      Gate.applyNat (circuit n q) f (addendIdx q i) = f (addendIdx q i)
  /-- The ancilla block is returned clean (so repeated adds stay in-contract). -/
  ancRestored : ∀ n q f, ancClean f n q → ancClean (Gate.applyNat (circuit n q) f) n q
  /-- Anything outside the block `[q, q + span n)` is untouched (frame). -/
  frame : ∀ n q f p, ¬ inBlock q (span n) p →
      Gate.applyNat (circuit n q) f p = f p
  /-- The circuit is well-typed at dimension `q + span n`. -/
  wellTyped : ∀ n q, Gate.WellTyped (q + span n) (circuit n q)
  /-- Augend positions lie inside the block. -/
  augendIdx_inBlock : ∀ n q i, i < n → inBlock q (span n) (augendIdx q i)
  /-- Addend positions lie inside the block. -/
  addendIdx_inBlock : ∀ n q i, i < n → inBlock q (span n) (addendIdx q i)
  /-- Addend positions are pairwise distinct (so a bit-string written there
      decodes faithfully). -/
  addendIdx_inj : ∀ q i j, addendIdx q i = addendIdx q j → i = j
  /-- Augend and addend positions never collide (writing the addend never
      disturbs the running sum). -/
  augend_addend_disjoint : ∀ q i j, augendIdx q i ≠ addendIdx q j
  /-- `ancClean` looks only at in-block non-data positions: two states that
      agree on every block position off the augend/addend registers agree on
      cleanliness (out-of-block positions are irrelevant to it). -/
  ancClean_ext : ∀ n q f g,
      (∀ p, inBlock q (span n) p →
        (∀ i, i < n → p ≠ augendIdx q i ∧ p ≠ addendIdx q i) → f p = g p) →
      ancClean f n q → ancClean g n q

/-- `decodeReg` depends only on the values of `f` at the index positions. -/
theorem decodeReg_ext (idx : Nat → Nat) (n : Nat) (f g : Nat → Bool)
    (h : ∀ i, i < n → f (idx i) = g (idx i)) :
    decodeReg idx n f = decodeReg idx n g := by
  unfold decodeReg
  have : ∀ (m : Nat) (init : Nat), m ≤ n →
      (List.range m).foldl (fun acc i => acc + if f (idx i) then 2 ^ i else 0) init
        = (List.range m).foldl (fun acc i => acc + if g (idx i) then 2 ^ i else 0) init := by
    intro m
    induction m with
    | zero => intro init _; simp
    | succ k ih =>
        intro init hk
        rw [List.range_succ, List.foldl_append, List.foldl_append, ih init (by omega)]
        simp only [List.foldl_cons, List.foldl_nil]
        rw [h k (by omega)]
  exact this n 0 (le_refl n)

/-- **Register decode of a bit-pattern.**  If the register at `idx` holds the
    binary digits of `M` (bit `i` at `idx i`), it decodes to `M % 2^n`. -/
theorem decodeReg_eq_mod_of_testBit (idx : Nat → Nat) (n M : Nat) (f : Nat → Bool)
    (h : ∀ i, i < n → f (idx i) = M.testBit i) :
    decodeReg idx n f = M % 2 ^ n := by
  induction n with
  | zero => simp [decodeReg, Nat.mod_one]
  | succ k ih =>
    have hk := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    unfold decodeReg at hk ⊢
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [hk, h k (Nat.lt_succ_self k)]
    -- ⊢ M % 2 ^ k + (if M.testBit k then 2 ^ k else 0) = M % 2 ^ (k + 1)
    have hsplit : M % 2 ^ (k + 1) = M % 2 ^ k + 2 ^ k * (M / 2 ^ k % 2) := by
      rw [pow_succ, Nat.mod_mul]
    have hbit : M.testBit k = decide (M / 2 ^ k % 2 = 1) :=
      Nat.testBit_eq_decide_div_mod_eq
    have hr : M / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by omega)
    by_cases hb : M.testBit k
    · rw [ite_eq_left hb]
      rw [hb] at hbit
      have h1 : M / 2 ^ k % 2 = 1 := of_decide_eq_true hbit.symm
      rw [h1, Nat.mul_one] at hsplit
      omega
    · rw [ite_eq_right hb]
      have hbf : M.testBit k = false := by
        cases hM : M.testBit k
        · rfl
        · exact absurd hM hb
      rw [hbf] at hbit
      have h1 : ¬ (M / 2 ^ k % 2 = 1) := of_decide_eq_false hbit.symm
      have h0 : M / 2 ^ k % 2 = 0 := by omega
      rw [h0, Nat.mul_zero, Nat.add_zero] at hsplit
      omega

/-- A register reading all-`false` decodes to `0`. -/
theorem decodeReg_eq_zero (idx : Nat → Nat) (n : Nat) (f : Nat → Bool)
    (h : ∀ i, i < n → f (idx i) = false) :
    decodeReg idx n f = 0 := by
  rw [decodeReg_eq_mod_of_testBit idx n 0 f
        (fun i hi => by rw [h i hi, Nat.zero_testBit]),
      Nat.zero_mod]

/-- `decodeReg` peels its top bit (weight `2^n` at `idx n`). -/
theorem decodeReg_succ_eq (idx : Nat → Nat) (n : Nat) (f : Nat → Bool) :
    decodeReg idx (n + 1) f
      = decodeReg idx n f + (if f (idx n) then 2 ^ n else 0) := by
  unfold decodeReg
  rw [List.range_succ, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]

/-- A `n`-bit register decode is `< 2^n`. -/
theorem decodeReg_lt_two_pow (idx : Nat → Nat) (n : Nat) (f : Nat → Bool) :
    decodeReg idx n f < 2 ^ n := by
  induction n with
  | zero => simp [decodeReg]
  | succ k ih =>
    rw [decodeReg_succ_eq]
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
    by_cases hb : f (idx k)
    · rw [ite_eq_left hb]; omega
    · rw [ite_eq_right hb]; omega

/-- **Decode determines the bits.**  Bit `i` of `decodeReg idx n f` is exactly
    the state bit at `idx i` — the converse of `decodeReg_eq_mod_of_testBit`,
    by uniqueness of binary digits.  (No injectivity of `idx` needed: the
    decode sum indexes over `i`, reading `f (idx i)` once per `i`.) -/
theorem decodeReg_testBit (idx : Nat → Nat) (n : Nat) (f : Nat → Bool)
    (i : Nat) (hi : i < n) :
    (decodeReg idx n f).testBit i = f (idx i) := by
  induction n with
  | zero => omega
  | succ k ih =>
    have hlt : decodeReg idx k f < 2 ^ k := decodeReg_lt_two_pow idx k f
    rw [decodeReg_succ_eq]
    by_cases hik : i = k
    · subst hik
      by_cases hb : f (idx i)
      · rw [ite_eq_left hb, Nat.add_comm, Nat.testBit_two_pow_add_eq,
            Nat.testBit_lt_two_pow hlt, hb]
        rfl
      · rw [ite_eq_right hb, Nat.add_zero, Nat.testBit_lt_two_pow hlt]
        cases hh : f (idx i)
        · rfl
        · exact absurd hh hb
    · have hik' : i < k := by omega
      by_cases hb : f (idx k)
      · rw [ite_eq_left hb, Nat.add_comm, Nat.testBit_two_pow_add_gt hik', ih hik']
      · rw [ite_eq_right hb, Nat.add_zero, ih hik']

end FormalRV.Arithmetic
