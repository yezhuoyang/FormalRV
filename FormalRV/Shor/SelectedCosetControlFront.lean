/-
  FormalRV.Shor — SelectedCosetControlFront: the CONTROL-FRONT semantic factorization to `controlBasis ⊗ data`.

  A control-front-shaped basis function `cfFun a b e1 e2 dataFun` places the (bit-reversed) logical exponents
  `e1`, `e2` CONTIGUOUSLY at the front (`[0,a)`, `[a,a+b)`) and all other footprint bits (padding, accumulator,
  scratch, gaps) in the trailing data region.  We prove that after the real bit-reversal adapters
  (`bit_reversal_adapter_two_block_contig`) this state equals `controlBasis a b e1 e2 ⊗ dataFactor` (up to the
  `QState.cast` from `kron_vec_assoc`) — exactly the per-term shape of `twoRegOracleState`.

  HONEST SCOPE: this closes the CONTROL-FRONT shape → `controlBasis` step.  The remaining piece for the physical
  selected-coset footprint is the coordinate REINDEX identifying `twoBaseExpInputOfAsym` with `cfFun` (a state
  permutation moving `pad1` out from between `e1` and `e2`), NOT a resource circuit.  This is the coherent
  ideal-QFT semantic bridge only — NOT semi-classical QFT recycling or the GE2021 resource/schedule weld.
  No sorry / new axioms / native_decide.
-/
import FormalRV.QFT.BitReverseAdapter
import FormalRV.QFT.TwoRegisterQFT.CircuitMeasurement
import FormalRV.Shor.PostQFT.PostQFTCompletion
import FormalRV.Arithmetic.Windowed.WindowedExpAsymFactor
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.SelectedCosetControlFront

open FormalRV.Framework (uc_eval f_to_vec basis_vector kron_vec bitReverseVal
  f_to_vec_lsb_testBit_eq_basis_bitReverse)
open FormalRV.SQIRPort (bit_reversal_swaps map_qubits kron_vec_assoc)
open FormalRV.Shor.WindowedCircuit (f_to_vec_kron_split3)
open FormalRV.QFT.BitReverseAdapter (bit_reversal_adapter_two_block_contig)
open FormalRV.QFT.TwoRegisterQFT (controlBasis)

/-- **Control-front basis function.**  `e1` at `[0,a)`, `e2` at `[a,a+b)`, everything else in the trailing
    data region.  This is the SHAPE the footprint reindexes to (the reindex itself — moving padding/accumulator
    into `dataFun` — is a coordinate permutation, not a circuit). -/
def cfFun (a b e1 e2 : Nat) (dataFun : Nat → Bool) : Nat → Bool := fun p =>
  if p < a then e1.testBit p
  else if p < a + b then e2.testBit (p - a)
  else dataFun (p - (a + b))

/-- **f_to_vec of the control-front function factors** into the two (bit-reversed) logical controls ⊗ data. -/
theorem cfFun_f_to_vec (a b dw e1 e2 : Nat) (dataFun : Nat → Bool) :
    f_to_vec (a + (b + dw)) (cfFun a b e1 e2 dataFun)
      = kron_vec (basis_vector (2 ^ a) (bitReverseVal a e1))
          (kron_vec (basis_vector (2 ^ b) (bitReverseVal b e2)) (f_to_vec dw dataFun)) := by
  rw [f_to_vec_kron_split3 a b dw (cfFun a b e1 e2 dataFun)]
  congr 1
  · rw [FormalRV.SQIRPort.f_to_vec_congr a _ (fun j => e1.testBit j)
          (fun i hi => by unfold cfFun; rw [if_pos hi])]
    exact f_to_vec_lsb_testBit_eq_basis_bitReverse a e1
  · congr 1
    · rw [FormalRV.SQIRPort.f_to_vec_congr b _ (fun j => e2.testBit j)
            (fun i hi => by
              show cfFun a b e1 e2 dataFun (a + i) = e2.testBit i
              unfold cfFun; rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega)]
      exact f_to_vec_lsb_testBit_eq_basis_bitReverse b e2
    · refine FormalRV.SQIRPort.f_to_vec_congr dw _ dataFun (fun i hi => ?_)
      show cfFun a b e1 e2 dataFun (a + b + i) = dataFun i
      unfold cfFun; rw [if_neg (by omega), if_neg (by omega)]; congr 1; omega

/-- **★★ Control-front → `controlBasis ⊗ data`.**  After the real bit-reversal adapters, the control-front
    state is `controlBasis a b e1 e2 ⊗ |data⟩` (up to the `kron_vec_assoc` `QState.cast`) — the exact per-term
    shape `twoRegOracleState` consumes. -/
theorem cf_to_controlBasis (a b dw e1 e2 : Nat)
    (ha : 0 < a) (hb : 0 < b) (he1 : e1 < 2 ^ a) (he2 : e2 < 2 ^ b) (dataFun : Nat → Bool) :
    uc_eval (map_qubits (fun q => a + q)
          (map_qubits (fun q => q) (bit_reversal_swaps b) : FormalRV.Framework.BaseUCom (b + dw))
          : FormalRV.Framework.BaseUCom (a + (b + dw)))
        * (uc_eval (map_qubits (fun q => q) (bit_reversal_swaps a)
              : FormalRV.Framework.BaseUCom (a + (b + dw)))
            * f_to_vec (a + (b + dw)) (cfFun a b e1 e2 dataFun))
      = FormalRV.SQIRPort.QState.cast (by rw [Nat.add_assoc])
          (kron_vec (controlBasis a b e1 e2) (f_to_vec dw dataFun)) := by
  rw [cfFun_f_to_vec a b dw e1 e2 dataFun,
      bit_reversal_adapter_two_block_contig a b dw e1 e2 ha hb he1 he2 (f_to_vec dw dataFun)]
  unfold controlBasis
  exact (kron_vec_assoc (basis_vector (2 ^ a) e1) (basis_vector (2 ^ b) e2) (f_to_vec dw dataFun)).symm

#verify_clean FormalRV.Shor.SelectedCosetControlFront.cfFun_f_to_vec
#verify_clean FormalRV.Shor.SelectedCosetControlFront.cf_to_controlBasis

end FormalRV.Shor.SelectedCosetControlFront
