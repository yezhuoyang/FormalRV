/-
  FormalRV.Shor.WindowedCircuit — WindowedExpAsymFactor: FIRST CONSUMER of the foundational tensor split
  `f_to_vec_kron_split`.  We isolate the first exponent block `e₁` as a tensor factor of the selected-coset
  footprint basis vector, and prove the isolated factor's bits are exactly the `e₁` encoding (independent of the
  accumulator value `v`).  This is the concrete start of the control⊗data factorization the QFT bridge needs —
  the reusable 3-way split `f_to_vec_kron_split3` (data-below ⊗ e₁-block ⊗ rest) plus per-bit correctness.

  Pure gate/action arithmetic (no Shor coset/probability imports).  No sorry / new axioms / native_decide.
-/
import FormalRV.Arithmetic.Windowed.WindowedExpTwoBaseAsym
import FormalRV.Arithmetic.BitReverseVal
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.WindowedCircuit

open FormalRV.Framework (f_to_vec kron_vec f_to_vec_kron_split basis_vector bitReverseVal
  f_to_vec_lsb_testBit_eq_basis_bitReverse)
open FormalRV.BQAlgo

/-- **Reusable 3-way tensor split** — isolate a middle block `[a, a+b)` of a basis vector.
    (Kept here rather than in `Core/QuantumLib` because the `(a+b)+c` vs `a+(b+c)` associativity cast in the
    dependent `Fin (2^·)` dimension fails to elaborate in the low QuantumLib context.) -/
theorem f_to_vec_kron_split3 (a b c : Nat) (f : Nat → Bool) :
    f_to_vec (a + (b + c)) f
      = kron_vec (f_to_vec a f)
          (kron_vec (f_to_vec b (fun j => f (a + j))) (f_to_vec c (fun j => f (a + b + j)))) := by
  rw [f_to_vec_kron_split a (b + c) f, f_to_vec_kron_split b c (fun j => f (a + j))]
  simp only [Nat.add_assoc]

/-- **Every `e₁` control bit is correct.**  On the first exponent block `[eBaseDefault, eBaseDefault+nE1·wE)`
    the footprint basis function is exactly `expMulInputOf … nE1 v e₁` — the `e₁` encoding. -/
theorem twoBaseExpInputOfAsym_e1block (wE wM bits numWin nE1 nE2 v e1 e2 eBase2 j : Nat)
    (hj : j < nE1 * wE) :
    twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v e1 e2 eBase2
        (eBaseDefault wE wM bits numWin + j)
      = expMulInputOf cuccaroAdder wE wM bits numWin nE1 v e1 (eBaseDefault wE wM bits numWin + j) := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  have heTop1 : expTopIdx wE wM bits numWin nE1 = eBaseDefault wE wM bits numWin + nE1 * wE := by
    unfold expTopIdx eBaseDefault; omega
  unfold twoBaseExpInputOfAsym
  rw [if_pos (by omega)]

/-- **Numeric per-bit read of the `e₁` block** — bit `j` is exactly `e₁.testBit j`.

    CONVENTION NOTE (the real obstruction to a raw `|e₁⟩`): `encodeReg` is LSB-first (`testBit j` at position
    `base+j`) while `funbool_to_nat` is MSB-first, so `f_to_vec (nE1·wE)` of this block is
    `basis_vector (2^(nE1·wE)) (bit-reversal of e₁)`, NOT `basis_vector … e₁`.  The literal numeric control
    state `|e₁⟩` therefore requires the QFT's bit-reversal step (the codebase's `IQFTCircuitCorrectness/
    CountdownOutputAndBitReversal`); this per-bit lemma is the complete numeric input to that step. -/
theorem twoBaseExpInputOfAsym_e1bit (wE wM bits numWin nE1 nE2 v e1 e2 eBase2 j : Nat)
    (hj : j < nE1 * wE) :
    twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v e1 e2 eBase2 (eBaseDefault wE wM bits numWin + j)
      = e1.testBit j := by
  rw [twoBaseExpInputOfAsym_e1block wE wM bits numWin nE1 nE2 v e1 e2 eBase2 j hj,
      expMulInputOf_e cuccaroAdder wE wM bits numWin nE1 v e1 (eBaseDefault wE wM bits numWin + j)
        (by unfold eBaseDefault; omega)]
  unfold encodeReg eBaseDefault
  rw [if_pos (by omega)]
  congr 1
  omega

/-- **Numeric per-bit read of the `e₂` block** — bit `j` (of the second block at `eBase2`) is `e₂.testBit j`.
    Same LSB/MSB bit-reversal caveat as `twoBaseExpInputOfAsym_e1bit`. -/
theorem twoBaseExpInputOfAsym_e2bit (wE wM bits numWin nE1 nE2 v e1 e2 eBase2 j : Nat)
    (hj : j < nE2 * wE) (heB2 : expTopIdx wE wM bits numWin nE1 ≤ eBase2) :
    twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v e1 e2 eBase2 (eBase2 + j) = e2.testBit j := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  have heTop1 : expTopIdx wE wM bits numWin nE1 = eBaseDefault wE wM bits numWin + nE1 * wE := by
    unfold expTopIdx eBaseDefault; omega
  unfold twoBaseExpInputOfAsym
  rw [if_neg (by unfold eBaseDefault at *; omega), if_pos (by omega),
      expMulInputOf_e cuccaroAdder wE wM bits numWin nE2 v e2
        (eBaseDefault wE wM bits numWin + (eBase2 + j - eBase2)) (by unfold eBaseDefault; omega)]
  unfold encodeReg eBaseDefault
  rw [if_pos (by omega)]
  congr 1
  omega

/-- **★ CONSUMER — the `e₁` exponent block factors out of the selected-coset footprint basis vector.**  With
    the footprint dimension written `eBaseDefault + nE1·wE + rest`, the basis vector splits as
    `data-below ⊗ (e₁-block) ⊗ rest`, where the middle factor is `f_to_vec (nE1·wE)` of the `e₁` encoding
    (accumulator-independent).  A concrete application of `f_to_vec_kron_split3` to the ACTUAL footprint. -/
theorem twoBaseExpInputOfAsym_e1_factors (wE wM bits numWin nE1 nE2 v e1 e2 eBase2 rest : Nat) :
    f_to_vec (eBaseDefault wE wM bits numWin + (nE1 * wE + rest))
        (twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v e1 e2 eBase2)
      = kron_vec
          (f_to_vec (eBaseDefault wE wM bits numWin)
            (twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v e1 e2 eBase2))
          (kron_vec
            (f_to_vec (nE1 * wE)
              (fun j => expMulInputOf cuccaroAdder wE wM bits numWin nE1 v e1
                (eBaseDefault wE wM bits numWin + j)))
            (f_to_vec rest
              (fun j => twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v e1 e2 eBase2
                (eBaseDefault wE wM bits numWin + nE1 * wE + j)))) := by
  have hmid : f_to_vec (nE1 * wE)
        (fun j => twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v e1 e2 eBase2
          (eBaseDefault wE wM bits numWin + j))
      = f_to_vec (nE1 * wE)
        (fun j => expMulInputOf cuccaroAdder wE wM bits numWin nE1 v e1
          (eBaseDefault wE wM bits numWin + j)) := by
    refine FormalRV.SQIRPort.f_to_vec_congr _ _ _ (fun i hi => ?_)
    exact twoBaseExpInputOfAsym_e1block wE wM bits numWin nE1 nE2 v e1 e2 eBase2 i hi
  rw [f_to_vec_kron_split3 (eBaseDefault wE wM bits numWin) (nE1 * wE) rest, hmid]

/-- **Logical/padding split of the `e₁` block.**  Under `e₁ < 2^a` (logical width `a = ℓ+m ≤ nE1·wE`), the
    physical block bit `j` is `e₁.testBit j` for the LOGICAL positions `j < a`, and `false` for the PADDING
    positions `a ≤ j < nE1·wE` — so padding carries no exponent information (it belongs in the data factor). -/
theorem twoBaseExpInputOfAsym_e1_padding (wE wM bits numWin nE1 nE2 v e1 e2 eBase2 a j : Nat)
    (hj1 : a ≤ j) (hj2 : j < nE1 * wE) (he1 : e1 < 2 ^ a) :
    twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v e1 e2 eBase2 (eBaseDefault wE wM bits numWin + j)
      = false := by
  rw [twoBaseExpInputOfAsym_e1bit wE wM bits numWin nE1 nE2 v e1 e2 eBase2 j hj2]
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le he1 (Nat.pow_le_pow_right (by norm_num) hj1))

/-- **Logical/padding split of the `e₂` block** (analogous, `e₂ < 2^b`, `b = ℓ`). -/
theorem twoBaseExpInputOfAsym_e2_padding (wE wM bits numWin nE1 nE2 v e1 e2 eBase2 b j : Nat)
    (hj1 : b ≤ j) (hj2 : j < nE2 * wE) (he2 : e2 < 2 ^ b)
    (heB2 : expTopIdx wE wM bits numWin nE1 ≤ eBase2) :
    twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v e1 e2 eBase2 (eBase2 + j) = false := by
  rw [twoBaseExpInputOfAsym_e2bit wE wM bits numWin nE1 nE2 v e1 e2 eBase2 j hj2 heB2]
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le he2 (Nat.pow_le_pow_right (by norm_num) hj1))

/-- **★ The `e₁` block factor is the numeric control basis state** `|bitReverseVal (nE1·wE) e₁⟩`.  Combines
    the per-bit read (`_e1bit`) with the bit-order bridge (`f_to_vec_lsb_testBit_eq_basis_bitReverse`).  HONEST:
    the index is `bitReverseVal … e₁`, not `e₁` — `bitReverseVal_involutive` recovers `e₁` after the QFT's
    bit-reversal. -/
theorem twoBaseExpInputOfAsym_e1_factor_basis (wE wM bits numWin nE1 nE2 v e1 e2 eBase2 : Nat) :
    f_to_vec (nE1 * wE)
        (fun j => twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v e1 e2 eBase2
          (eBaseDefault wE wM bits numWin + j))
      = basis_vector (2 ^ (nE1 * wE)) (bitReverseVal (nE1 * wE) e1) := by
  rw [FormalRV.SQIRPort.f_to_vec_congr (nE1 * wE) _ (fun j => e1.testBit j)
        (fun i hi => twoBaseExpInputOfAsym_e1bit wE wM bits numWin nE1 nE2 v e1 e2 eBase2 i hi)]
  exact f_to_vec_lsb_testBit_eq_basis_bitReverse (nE1 * wE) e1

/-- **★ The `e₂` block factor is the numeric control basis state** `|bitReverseVal (nE2·wE) e₂⟩`. -/
theorem twoBaseExpInputOfAsym_e2_factor_basis (wE wM bits numWin nE1 nE2 v e1 e2 eBase2 : Nat)
    (heB2 : expTopIdx wE wM bits numWin nE1 ≤ eBase2) :
    f_to_vec (nE2 * wE)
        (fun j => twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v e1 e2 eBase2 (eBase2 + j))
      = basis_vector (2 ^ (nE2 * wE)) (bitReverseVal (nE2 * wE) e2) := by
  rw [FormalRV.SQIRPort.f_to_vec_congr (nE2 * wE) _ (fun j => e2.testBit j)
        (fun i hi => twoBaseExpInputOfAsym_e2bit wE wM bits numWin nE1 nE2 v e1 e2 eBase2 i hi heB2)]
  exact f_to_vec_lsb_testBit_eq_basis_bitReverse (nE2 * wE) e2

#verify_clean FormalRV.Shor.WindowedCircuit.f_to_vec_kron_split3
#verify_clean FormalRV.Shor.WindowedCircuit.twoBaseExpInputOfAsym_e1block
#verify_clean FormalRV.Shor.WindowedCircuit.twoBaseExpInputOfAsym_e1bit
#verify_clean FormalRV.Shor.WindowedCircuit.twoBaseExpInputOfAsym_e2bit
#verify_clean FormalRV.Shor.WindowedCircuit.twoBaseExpInputOfAsym_e1_padding
#verify_clean FormalRV.Shor.WindowedCircuit.twoBaseExpInputOfAsym_e2_padding
#verify_clean FormalRV.Shor.WindowedCircuit.twoBaseExpInputOfAsym_e1_factor_basis
#verify_clean FormalRV.Shor.WindowedCircuit.twoBaseExpInputOfAsym_e2_factor_basis
#verify_clean FormalRV.Shor.WindowedCircuit.twoBaseExpInputOfAsym_e1_factors

end FormalRV.Shor.WindowedCircuit
