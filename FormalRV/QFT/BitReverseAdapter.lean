/-
  FormalRV.QFT — BitReverseAdapter: the REAL pre-QFT bit-reversal adapter (audit route A).  The selected-coset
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
import FormalRV.QPE.PhaseKickback.ControlFactorization
import FormalRV.QFT.TwoRegisterQFT.Circuit
import FormalRV.Arithmetic.BitReverseVal
import FormalRV.Arithmetic.Correctness
import FormalRV.Verifier.ProofGate

namespace FormalRV.QFT.BitReverseAdapter

open FormalRV.Framework (uc_eval f_to_vec basis_vector kron_vec funbool_to_nat funbool_to_nat_congr
  bitReverseVal f_to_vec_lsb_testBit_eq_basis_bitReverse bitReverseVal_testBit bitReverseVal_involutive)
open FormalRV.SQIRPort (bit_reversal_swaps bit_reversal_swaps_acts_on_f_to_vec applySwapsFrom applySwapsFrom_apply
  bit_reversal_swaps_well_typed uc_eval_control_register_circuit_kron_vec map_qubits)
open FormalRV.QFT.TwoRegisterQFT (uc_eval_map_qubits_shift_kron_vec wellTyped_map_qubits_id_embed)
open FormalRV.SQIRPort (wellTyped_map_qubits_shift)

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

/-- **★ LIFTED adapter — acts on the FIRST (control) factor of `kron_vec ctrl data`.**  The identity-embedded
    bit-reversal circuit on the leading `a` qubits maps `|bitReverseVal a e⟩ ⊗ |data⟩` to `|e⟩ ⊗ |data⟩`,
    leaving the data register untouched.  Reuses `uc_eval_control_register_circuit_kron_vec` + `bit_reversal_
    adapter`; no matrix algebra re-proved. -/
theorem bit_reversal_adapter_kron_left (a anc e : Nat) (ha : 0 < a) (he : e < 2 ^ a)
    (data : Matrix (Fin (2 ^ anc)) (Fin 1) ℂ) :
    uc_eval (map_qubits (fun q => q) (bit_reversal_swaps a) : FormalRV.Framework.BaseUCom (a + anc))
        * kron_vec (basis_vector (2 ^ a) (bitReverseVal a e)) data
      = kron_vec (basis_vector (2 ^ a) e) data := by
  rw [uc_eval_control_register_circuit_kron_vec (bit_reversal_swaps a)
        (bit_reversal_swaps_well_typed a ha) (basis_vector (2 ^ a) (bitReverseVal a e)) data,
      bit_reversal_adapter a e ha he]

/-- **★ LIFTED adapter — acts on the MIDDLE factor of `kron_vec left (kron_vec ctrl right)`.**  The
    bit-reversal circuit on the `b` qubits at offset `a` (shifted past `left`, identity on the trailing `right`)
    maps `|left⟩ ⊗ |bitReverseVal b e⟩ ⊗ |right⟩` to `|left⟩ ⊗ |e⟩ ⊗ |right⟩`.  Reuses
    `uc_eval_map_qubits_shift_kron_vec` (skip `left`) + `bit_reversal_adapter_kron_left` (act on the `b`-block,
    identity on `right`); no matrix algebra re-proved. -/
theorem bit_reversal_adapter_kron_mid (a b anc e : Nat) (hb : 0 < b) (he : e < 2 ^ b)
    (left : Matrix (Fin (2 ^ a)) (Fin 1) ℂ) (right : Matrix (Fin (2 ^ anc)) (Fin 1) ℂ) :
    uc_eval (map_qubits (fun q => a + q)
            (map_qubits (fun q => q) (bit_reversal_swaps b) : FormalRV.Framework.BaseUCom (b + anc))
          : FormalRV.Framework.BaseUCom (a + (b + anc)))
        * kron_vec left (kron_vec (basis_vector (2 ^ b) (bitReverseVal b e)) right)
      = kron_vec left (kron_vec (basis_vector (2 ^ b) e) right) := by
  rw [uc_eval_map_qubits_shift_kron_vec
        (map_qubits (fun q => q) (bit_reversal_swaps b) : FormalRV.Framework.BaseUCom (b + anc))
        (@wellTyped_map_qubits_id_embed b (b + anc) (by omega) (bit_reversal_swaps b)
          (bit_reversal_swaps_well_typed b hb))
        left (kron_vec (basis_vector (2 ^ b) (bitReverseVal b e)) right),
      bit_reversal_adapter_kron_left b anc e hb he right]

/-- **★★ COMBINED two-block logical adapter — the full nested control action.**  Applying the front
    bit-reversal `bit_reversal_swaps a` (on the first logical block) and THEN the shifted `bit_reversal_swaps b`
    (on the second logical block, offset `a + p1`) to the nested selected-coset control shape
    `|bitReverseVal a e₁⟩ ⊗ |pad1⟩ ⊗ |bitReverseVal b e₂⟩ ⊗ |pad2data⟩`
    yields the literal-control state
    `|e₁⟩ ⊗ |pad1⟩ ⊗ |e₂⟩ ⊗ |pad2data⟩`.
    Both are REAL `uc_eval` circuit actions; composed by nesting `uc_eval_map_qubits_shift_kron_vec` (no
    `kron_vec` re-association needed).  This is the first complete nested logical-control correction. -/
theorem bit_reversal_adapter_two_block (a p1 b p2d e1 e2 : Nat)
    (ha : 0 < a) (hb : 0 < b) (he1 : e1 < 2 ^ a) (he2 : e2 < 2 ^ b)
    (pad1 : Matrix (Fin (2 ^ p1)) (Fin 1) ℂ) (pad2data : Matrix (Fin (2 ^ p2d)) (Fin 1) ℂ) :
    uc_eval (map_qubits (fun q => a + q)
          (map_qubits (fun q => p1 + q)
              (map_qubits (fun q => q) (bit_reversal_swaps b) : FormalRV.Framework.BaseUCom (b + p2d))
            : FormalRV.Framework.BaseUCom (p1 + (b + p2d)))
          : FormalRV.Framework.BaseUCom (a + (p1 + (b + p2d))))
        * (uc_eval (map_qubits (fun q => q) (bit_reversal_swaps a)
              : FormalRV.Framework.BaseUCom (a + (p1 + (b + p2d))))
            * kron_vec (basis_vector (2 ^ a) (bitReverseVal a e1))
                (kron_vec pad1 (kron_vec (basis_vector (2 ^ b) (bitReverseVal b e2)) pad2data)))
      = kron_vec (basis_vector (2 ^ a) e1)
          (kron_vec pad1 (kron_vec (basis_vector (2 ^ b) e2) pad2data)) := by
  rw [bit_reversal_adapter_kron_left a (p1 + (b + p2d)) e1 ha he1
        (kron_vec pad1 (kron_vec (basis_vector (2 ^ b) (bitReverseVal b e2)) pad2data)),
      uc_eval_map_qubits_shift_kron_vec
        (map_qubits (fun q => p1 + q)
            (map_qubits (fun q => q) (bit_reversal_swaps b) : FormalRV.Framework.BaseUCom (b + p2d))
          : FormalRV.Framework.BaseUCom (p1 + (b + p2d)))
        (wellTyped_map_qubits_shift
          (map_qubits (fun q => q) (bit_reversal_swaps b) : FormalRV.Framework.BaseUCom (b + p2d))
          (@wellTyped_map_qubits_id_embed b (b + p2d) (by omega) (bit_reversal_swaps b)
            (bit_reversal_swaps_well_typed b hb)))
        (basis_vector (2 ^ a) e1)
        (kron_vec pad1 (kron_vec (basis_vector (2 ^ b) (bitReverseVal b e2)) pad2data)),
      bit_reversal_adapter_kron_mid p1 b p2d e2 hb he2 pad1 pad2data]

/-- **★★ CONTIGUOUS two-block adapter — the `controlBasis` shape.**  With the two logical exponent blocks
    ADJACENT (no padding between them), the front + shifted bit-reversal circuits map
    `|bitReverseVal a e₁⟩ ⊗ |bitReverseVal b e₂⟩ ⊗ |data⟩` to `|e₁⟩ ⊗ |e₂⟩ ⊗ |data⟩`.  This is the exact input
    to `kron_vec_assoc`/`controlBasis` (`|e₁⟩ ⊗ |e₂⟩ = controlBasis a b e₁ e₂` after re-association).  Two real
    `uc_eval` circuit actions; `bit_reversal_adapter_kron_left` then `bit_reversal_adapter_kron_mid`. -/
theorem bit_reversal_adapter_two_block_contig (a b dw e1 e2 : Nat)
    (ha : 0 < a) (hb : 0 < b) (he1 : e1 < 2 ^ a) (he2 : e2 < 2 ^ b)
    (data : Matrix (Fin (2 ^ dw)) (Fin 1) ℂ) :
    uc_eval (map_qubits (fun q => a + q)
          (map_qubits (fun q => q) (bit_reversal_swaps b) : FormalRV.Framework.BaseUCom (b + dw))
          : FormalRV.Framework.BaseUCom (a + (b + dw)))
        * (uc_eval (map_qubits (fun q => q) (bit_reversal_swaps a)
              : FormalRV.Framework.BaseUCom (a + (b + dw)))
            * kron_vec (basis_vector (2 ^ a) (bitReverseVal a e1))
                (kron_vec (basis_vector (2 ^ b) (bitReverseVal b e2)) data))
      = kron_vec (basis_vector (2 ^ a) e1) (kron_vec (basis_vector (2 ^ b) e2) data) := by
  rw [bit_reversal_adapter_kron_left a (b + dw) e1 ha he1
        (kron_vec (basis_vector (2 ^ b) (bitReverseVal b e2)) data),
      bit_reversal_adapter_kron_mid a b dw e2 hb he2 (basis_vector (2 ^ a) e1) data]

#verify_clean FormalRV.QFT.BitReverseAdapter.bit_reversal_adapter
#verify_clean FormalRV.QFT.BitReverseAdapter.bit_reversal_adapter_kron_left
#verify_clean FormalRV.QFT.BitReverseAdapter.bit_reversal_adapter_kron_mid
#verify_clean FormalRV.QFT.BitReverseAdapter.bit_reversal_adapter_two_block
#verify_clean FormalRV.QFT.BitReverseAdapter.bit_reversal_adapter_two_block_contig

end FormalRV.QFT.BitReverseAdapter
