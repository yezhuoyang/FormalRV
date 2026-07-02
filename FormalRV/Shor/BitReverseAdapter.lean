/-
  FormalRV.Shor — BitReverseAdapter: the REAL pre-QFT bit-reversal adapter (audit route A).  The selected-coset
  exponent block is the basis state `|bitReverseVal a e⟩` (LSB-encoded, read MSB-first — NOT `|e⟩`).  Applying
  the SYNTACTIC bit-reversal circuit `bit_reversal_swaps a` to it produces the literal numeric control state
  `|e⟩` (for `e < 2^a`).  This makes the bit-order correction an actual `uc_eval` circuit action, not an
  informal "the QFT reverses it" — so it can be composed BEFORE the two-register QFT without double-counting the
  IQFT's internal reversal.

  Reuse-only: `bit_reversal_swaps(_acts_on_f_to_vec)`, `applySwapsFrom_apply`, `funbool_to_nat_congr`, and the
  `bitReverseVal` bridge (`f_to_vec_lsb_testBit_eq_basis_bitReverse`, `bitReverseVal_testBit`,
  `bitReverseVal_involutive`).  No sorry / new axioms / native_decide.
-/
import FormalRV.QFT.IQFTCircuitCorrectness.CountdownDecomposition
import FormalRV.QFT.IQFTRecursiveArbitrary
import FormalRV.Arithmetic.BitReverseVal
import FormalRV.Arithmetic.Correctness
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.BitReverseAdapter

open FormalRV.Framework (uc_eval f_to_vec basis_vector funbool_to_nat funbool_to_nat_congr bitReverseVal
  f_to_vec_lsb_testBit_eq_basis_bitReverse bitReverseVal_testBit bitReverseVal_involutive)
open FormalRV.SQIRPort (bit_reversal_swaps bit_reversal_swaps_acts_on_f_to_vec applySwapsFrom applySwapsFrom_apply)

/-- **★ Pre-QFT bit-reversal adapter.**  The syntactic circuit `bit_reversal_swaps a` maps the bit-reversed
    control state `|bitReverseVal a e⟩` to the literal numeric control state `|e⟩` (for `a > 0`, `e < 2^a`).
    This is the honest correction that turns the LSB-encoded selected-coset exponent block into the MSB numeric
    `basis_vector` the two-register QFT machinery consumes. -/
theorem bit_reversal_adapter (a e : Nat) (ha : 0 < a) (he : e < 2 ^ a) :
    uc_eval (bit_reversal_swaps a : FormalRV.Framework.BaseUCom a)
        * basis_vector (2 ^ a) (bitReverseVal a e)
      = basis_vector (2 ^ a) e := by
  rw [← f_to_vec_lsb_testBit_eq_basis_bitReverse a e, bit_reversal_swaps_acts_on_f_to_vec a ha]
  have hval : funbool_to_nat a (applySwapsFrom a 0 (fun j => e.testBit j)) = e := by
    have h1 : funbool_to_nat a (applySwapsFrom a 0 (fun j => e.testBit j))
        = funbool_to_nat a (fun i => e.testBit (a - 1 - i)) := by
      apply funbool_to_nat_congr
      intro i hi
      show applySwapsFrom a 0 (fun j => e.testBit j) i = e.testBit (a - 1 - i)
      rw [applySwapsFrom_apply a (fun j => e.testBit j) i hi]
    have h2 : funbool_to_nat a (fun i => e.testBit (a - 1 - i))
        = bitReverseVal a (bitReverseVal a e) := by
      apply funbool_to_nat_congr
      intro i hi
      show e.testBit (a - 1 - i) = (bitReverseVal a e).testBit i
      rw [bitReverseVal_testBit a e i hi]
    rw [h1, h2, bitReverseVal_involutive a e he]
  show f_to_vec a (applySwapsFrom a 0 (fun j => e.testBit j)) = basis_vector (2 ^ a) e
  unfold f_to_vec
  rw [hval]

#verify_clean FormalRV.Shor.BitReverseAdapter.bit_reversal_adapter

end FormalRV.Shor.BitReverseAdapter
