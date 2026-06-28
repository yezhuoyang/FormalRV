/-
  FormalRV.QPE.PhaseKickback.ControlBitProductCollapse — Task 3B: the MSB bit-order product-collapse.

  The QPE `controlBit` convention is MSB-first: control qubit `i` of an `m`-qubit register carries the
  binary digit of weight `2^(m-i-1)` (`controlBit_eq_digit`/`controlBitNat_eq_digit`), and the digits
  reassemble the integer (`controlWeightedIndex_eq_val : controlWeightedIndex m x = x.val`).

  These lemmas turn a CONTROLLED-CONSTANT PRODUCT — one factor per control qubit, `base^(2^(weight))`
  included iff the qubit's bit is set — into a single power `base^(exponent)`.  They are EXACT Nat
  identities (`∏ base^(eᵢ) = base^(∑ eᵢ)` via `Finset.prod_pow_eq_pow_sum`); a `% N` corollary follows by
  congruence.  This is the arithmetic backbone of the future two-register controlled-modular-exponentiation
  ladder (Task 3C): control register `[0,a)` selects powers of `g`, register `[a,a+b)` selects powers of
  `y_inv`, so the ladder realises `(g^x · y_inv^y) % N` on a combined control basis `kron_vec_combine x y`.

  NB on inverses for the FUTURE gates (3C), not used here: the forward bases are `g`, `y_inv`; the
  multiplier gate also needs their modular inverses `ginv` (`g*ginv % N = 1`) and `y_inv_inv`
  (`y_inv*y_inv_inv % N = 1`) — `y_inv` is NOT assumed self-inverse.

  Reuse only: `controlBitNat_eq_digit`, `controlWeightedIndex_eq_val`, `kron_vec_combine`,
  `Finset.prod_pow_eq_pow_sum`.  No `sorry`/axioms/native_decide.
-/
import FormalRV.QPE.PhaseKickback.FourierFormQPE
import FormalRV.Core.QuantumLib
import FormalRV.Verifier.ProofGate

namespace FormalRV.QPE.ControlBitProductCollapse

open FormalRV.Framework (kron_vec_combine)
open FormalRV.SQIRPort (controlBit controlBitNat controlBitNat_eq_digit controlWeightedIndex
  controlWeightedIndex_eq_val)

/-- **Single-register product-collapse (exact Nat).**  The product over all `m` control qubits of
    `base^(2^(m-q-1))` — included exactly when qubit `q`'s bit of `x` is set — equals `base^(x.val)`.
    Pure `∏ base^eᵢ = base^(∑ eᵢ)` + `controlWeightedIndex_eq_val`. -/
theorem prod_pow_controlBit_eq_pow_val (base m : Nat) (x : Fin (2 ^ m)) :
    (∏ q ∈ Finset.range m,
        base ^ ((if h : q < m then controlBitNat m q h x else 0) * 2 ^ (m - q - 1)))
      = base ^ x.val := by
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  exact controlWeightedIndex_eq_val m x

/-- **`% N` corollary of the single-register collapse.** -/
theorem prod_pow_controlBit_eq_pow_val_mod (base m N : Nat) (x : Fin (2 ^ m)) :
    (∏ q ∈ Finset.range m,
        base ^ ((if h : q < m then controlBitNat m q h x else 0) * 2 ^ (m - q - 1))) % N
      = base ^ x.val % N := by
  rw [prod_pow_controlBit_eq_pow_val]

/-- **High-register digit split.**  In the combined `(a+b)`-register `|x⟩|y⟩` (= `kron_vec_combine x y`,
    value `x·2^b + y`), a control qubit `q < a` carries exactly `x`'s own `q`-th bit. -/
theorem controlBitNat_combine_high (a b : Nat) (x : Fin (2 ^ a)) (y : Fin (2 ^ b))
    (q : Nat) (hq : q < a) (hq' : q < a + b) :
    controlBitNat (a + b) q hq' (kron_vec_combine x y) = controlBitNat a q hq x := by
  rw [controlBitNat_eq_digit, controlBitNat_eq_digit]
  have hval : (kron_vec_combine x y).val = x.val * 2 ^ b + y.val := rfl
  have hpow : a + b - q - 1 = b + (a - q - 1) := by omega
  rw [hval, hpow, pow_add, ← Nat.div_div_eq_div_mul]
  have hdiv : (x.val * 2 ^ b + y.val) / 2 ^ b = x.val := by
    rw [add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos b), Nat.div_eq_of_lt y.isLt, zero_add]
  rw [hdiv]

/-- **Low-register digit split.**  In the combined `(a+b)`-register, a control qubit `a+r` with `r < b`
    carries exactly `y`'s own `r`-th bit (the `x·2^b` part contributes only even multiples). -/
theorem controlBitNat_combine_low (a b : Nat) (x : Fin (2 ^ a)) (y : Fin (2 ^ b))
    (r : Nat) (hr : r < b) (hr' : a + r < a + b) :
    controlBitNat (a + b) (a + r) hr' (kron_vec_combine x y) = controlBitNat b r hr y := by
  rw [controlBitNat_eq_digit, controlBitNat_eq_digit]
  have hval : (kron_vec_combine x y).val = x.val * 2 ^ b + y.val := rfl
  have hpow : a + b - (a + r) - 1 = b - r - 1 := by omega
  rw [hval, hpow]
  -- `(x·2^b + y) / 2^(b-r-1) = x·2^(r+1) + y/2^(b-r-1)` — rewrite only the `x·2^b` term so we never
  -- touch the `2^b` inside `y`'s type (which would make the rewrite motive ill-typed).
  have key : (x.val * 2 ^ b + y.val) / 2 ^ (b - r - 1)
      = x.val * 2 ^ (r + 1) + y.val / 2 ^ (b - r - 1) := by
    have h2b : x.val * 2 ^ b = x.val * 2 ^ (r + 1) * 2 ^ (b - r - 1) := by
      rw [mul_assoc, ← pow_add]; congr 2; omega
    rw [h2b, add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos (b - r - 1)), add_comm]
  rw [key, add_comm (x.val * 2 ^ (r + 1)) (y.val / 2 ^ (b - r - 1)),
      show x.val * 2 ^ (r + 1) = x.val * 2 ^ r * 2 by rw [pow_succ]; ring,
      Nat.add_mul_mod_self_right]

/-- **Two-register product-collapse (exact Nat).**  Reading the controls off the COMBINED basis
    `kron_vec_combine x y` but weighting each by its OWN register position, the product
      `(∏_{q<a} g^(bitᵍ·2^(a-q-1))) · (∏_{r<b} y_inv^(bitʸ·2^(b-r-1)))`
    collapses to `g^(x.val) · y_inv^(y.val)`.  Combines the high/low digit splits with the single-register
    collapse — exactly the value the Task-3C ladder must realise (`(g^x · y_inv^y) % N` after `% N`). -/
theorem twoReg_prod_pow_controlBit_collapse
    (g y_inv a b : Nat) (x : Fin (2 ^ a)) (y : Fin (2 ^ b)) :
    (∏ q ∈ Finset.range a,
        g ^ ((if h : q < a then
              controlBitNat (a + b) q (Nat.lt_of_lt_of_le h (Nat.le_add_right a b))
                (kron_vec_combine x y)
            else 0) * 2 ^ (a - q - 1)))
      * (∏ r ∈ Finset.range b,
        y_inv ^ ((if h : r < b then
              controlBitNat (a + b) (a + r) (by omega) (kron_vec_combine x y)
            else 0) * 2 ^ (b - r - 1)))
      = g ^ x.val * y_inv ^ y.val := by
  have h1 : (∏ q ∈ Finset.range a,
        g ^ ((if h : q < a then
              controlBitNat (a + b) q (Nat.lt_of_lt_of_le h (Nat.le_add_right a b))
                (kron_vec_combine x y)
            else 0) * 2 ^ (a - q - 1)))
      = ∏ q ∈ Finset.range a,
          g ^ ((if h : q < a then controlBitNat a q h x else 0) * 2 ^ (a - q - 1)) := by
    apply Finset.prod_congr rfl
    intro q hq
    rw [Finset.mem_range] at hq
    rw [dif_pos hq, dif_pos hq,
        controlBitNat_combine_high a b x y q hq (Nat.lt_of_lt_of_le hq (Nat.le_add_right a b))]
  have h2 : (∏ r ∈ Finset.range b,
        y_inv ^ ((if h : r < b then
              controlBitNat (a + b) (a + r) (by omega) (kron_vec_combine x y)
            else 0) * 2 ^ (b - r - 1)))
      = ∏ r ∈ Finset.range b,
          y_inv ^ ((if h : r < b then controlBitNat b r h y else 0) * 2 ^ (b - r - 1)) := by
    apply Finset.prod_congr rfl
    intro r hr
    rw [Finset.mem_range] at hr
    rw [dif_pos hr, dif_pos hr, controlBitNat_combine_low a b x y r hr (by omega)]
  rw [h1, h2, prod_pow_controlBit_eq_pow_val g a x, prod_pow_controlBit_eq_pow_val y_inv b y]

/-- **Reduced-constant two-register collapse (mod N) — the form the CIRCUIT realises.**  The real gates
    multiply by the already-reduced constants `g^(2^(a-q-1)) % N` / `y_inv^(2^(b-r-1)) % N`, each raised to
    the control BIT (0 or 1).  Reducing the base mod N inside the product, then mod N, agrees with the
    unreduced exact collapse (`Nat.pow_mod` per factor via `Finset.prod_nat_mod`), so the whole product
    `% N` equals `(g^x · y_inv^y) % N`.  This is the bridge between the abstract value `(g^x·y_inv^y)%N`
    and what the Task-3C ladder actually computes — NOT a silent reuse of the unreduced theorem. -/
theorem twoReg_prod_reduced_controlBit_collapse_mod
    (g y_inv a b N : Nat) (x : Fin (2 ^ a)) (y : Fin (2 ^ b)) :
    ((∏ q ∈ Finset.range a,
        (g ^ 2 ^ (a - q - 1) % N) ^ (if h : q < a then
            controlBitNat (a + b) q (Nat.lt_of_lt_of_le h (Nat.le_add_right a b))
              (kron_vec_combine x y)
          else 0))
      * (∏ r ∈ Finset.range b,
        (y_inv ^ 2 ^ (b - r - 1) % N) ^ (if h : r < b then
            controlBitNat (a + b) (a + r) (by omega) (kron_vec_combine x y)
          else 0))) % N
      = (g ^ x.val * y_inv ^ y.val) % N := by
  -- Per-factor: `(base^k % N)^bit % N = base^(bit·k) % N`.
  have key1 : (∏ q ∈ Finset.range a,
        (g ^ 2 ^ (a - q - 1) % N) ^ (if h : q < a then
            controlBitNat (a + b) q (Nat.lt_of_lt_of_le h (Nat.le_add_right a b))
              (kron_vec_combine x y)
          else 0)) % N
      = (∏ q ∈ Finset.range a,
        g ^ ((if h : q < a then
              controlBitNat (a + b) q (Nat.lt_of_lt_of_le h (Nat.le_add_right a b))
                (kron_vec_combine x y)
            else 0) * 2 ^ (a - q - 1))) % N := by
    rw [Finset.prod_nat_mod, Finset.prod_nat_mod (f := fun q =>
      g ^ ((if h : q < a then
              controlBitNat (a + b) q (Nat.lt_of_lt_of_le h (Nat.le_add_right a b))
                (kron_vec_combine x y)
            else 0) * 2 ^ (a - q - 1)))]
    congr 1
    apply Finset.prod_congr rfl
    intro q _
    rw [← Nat.pow_mod, ← pow_mul, Nat.mul_comm]
  have key2 : (∏ r ∈ Finset.range b,
        (y_inv ^ 2 ^ (b - r - 1) % N) ^ (if h : r < b then
            controlBitNat (a + b) (a + r) (by omega) (kron_vec_combine x y)
          else 0)) % N
      = (∏ r ∈ Finset.range b,
        y_inv ^ ((if h : r < b then
              controlBitNat (a + b) (a + r) (by omega) (kron_vec_combine x y)
            else 0) * 2 ^ (b - r - 1))) % N := by
    rw [Finset.prod_nat_mod, Finset.prod_nat_mod (f := fun r =>
      y_inv ^ ((if h : r < b then
              controlBitNat (a + b) (a + r) (by omega) (kron_vec_combine x y)
            else 0) * 2 ^ (b - r - 1)))]
    congr 1
    apply Finset.prod_congr rfl
    intro r _
    rw [← Nat.pow_mod, ← pow_mul, Nat.mul_comm]
  rw [Nat.mul_mod, key1, key2, ← Nat.mul_mod, twoReg_prod_pow_controlBit_collapse]

#verify_clean FormalRV.QPE.ControlBitProductCollapse.prod_pow_controlBit_eq_pow_val
#verify_clean FormalRV.QPE.ControlBitProductCollapse.prod_pow_controlBit_eq_pow_val_mod
#verify_clean FormalRV.QPE.ControlBitProductCollapse.controlBitNat_combine_high
#verify_clean FormalRV.QPE.ControlBitProductCollapse.controlBitNat_combine_low
#verify_clean FormalRV.QPE.ControlBitProductCollapse.twoReg_prod_pow_controlBit_collapse
#verify_clean FormalRV.QPE.ControlBitProductCollapse.twoReg_prod_reduced_controlBit_collapse_mod

end FormalRV.QPE.ControlBitProductCollapse
