/-
  FormalRV.Shor.TwoRegFullMulInputState — Task 4A/4B: the HONEST full-footprint two-register oracle state
  and the linearity lift of the actual syntactic ladder onto it.

  The compact `twoRegOracleState … (fun _ _ => 0)` (QFT/TwoRegisterQFT/CircuitMeasurement.lean) starts the
  target register at `|0⟩`.  The REAL `twoRegWindowedModexpLadder` starts from the full multiplier footprint
  `mulInputOf … 1` (scratch / control / address / adder / y-register layout), NOT a compact `|0⟩`.  So we
  state the post-oracle superposition over that ACTUAL footprint and lift the ladder onto it by linearity.

  `twoRegWindowedModexpLadder_on_fullMulInputState` (Task 4B) is the SYNTACTIC end-to-end oracle theorem:
  the actual circuit object `twoRegWindowedModexpLadder`, applied to `∑ c x y |x⟩|y⟩⊗|mulInputOf 1⟩`,
  produces `∑ c x y |x⟩|y⟩⊗|mulInputOf ((g^x·y_inv^y)%N)⟩` — derived term-by-term from
  `twoRegWindowedModexpLadder_basis_action`, no abstract oracle Prop.  What remains before the compact
  `twoRegOracleState` is the explicit footprint→target-register bridge (Task 4C, kept separate).

  Reuse only: `controlBasis`, `twoRegWindowedModexpLadder(_basis_action)`, `kron_vec_basis_eq_basis_combine`,
  `Matrix.mul_sum`/`Matrix.mul_smul`.  No `sorry`/axioms/native_decide.
-/
import FormalRV.Shor.TwoRegWindowedModexpLadder
import FormalRV.QFT.TwoRegisterQFT.CircuitMeasurement
import FormalRV.QPE.PhaseKickback.ShiftedCascade
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.TwoRegFullMulInputState

open scoped BigOperators
open FormalRV.Framework (uc_eval kron_vec basis_vector f_to_vec kron_vec_combine)
open FormalRV.BQAlgo (cuccaroAdder)
open FormalRV.Shor.WindowedCircuit (mulInputOf)
open FormalRV.Shor.WindowedModNMulFootprint (modNMulFoot)
open FormalRV.QFT.TwoRegisterQFT (controlBasis)
open FormalRV.SQIRPort (kron_vec_basis_eq_basis_combine)
open FormalRV.Shor.TwoRegWindowedModexpLadder
  (twoRegWindowedModexpLadder twoRegWindowedModexpLadder_basis_action)

/-- **Honest full-footprint two-register oracle state.**  `∑_{x,y} c x y · |x⟩_A|y⟩_B ⊗ |mulInputOf (init x y)⟩`
    over the ACTUAL `modNMulFoot` multiplier footprint (not a compact target register). -/
noncomputable def twoRegFullMulInputState (w bits N numWin a b : Nat)
    (c : ℕ → ℕ → ℂ) (init : ℕ → ℕ → ℕ) :
    Matrix (Fin (2 ^ ((a + b) + modNMulFoot w bits numWin))) (Fin 1) ℂ :=
  ∑ x ∈ Finset.range (2 ^ a), ∑ y ∈ Finset.range (2 ^ b),
    c x y • kron_vec (controlBasis a b x y)
      (f_to_vec (modNMulFoot w bits numWin) (mulInputOf cuccaroAdder w bits numWin (init x y)))

/-- **Task 4B — linearity lift of the SYNTACTIC ladder onto the full-footprint state.**  The actual circuit
    `twoRegWindowedModexpLadder` maps the all-ones footprint superposition to the `(g^x·y_inv^y)%N`
    superposition, term-by-term from `twoRegWindowedModexpLadder_basis_action`. -/
theorem twoRegWindowedModexpLadder_on_fullMulInputState
    (w bits N numWin g ginv y_inv y_inv_inv a b : Nat) (c : ℕ → ℕ → ℂ)
    (hw : 0 < w) (hbits : numWin * w = bits) (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits)
    (hg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1) :
    uc_eval (twoRegWindowedModexpLadder w bits N numWin g ginv y_inv y_inv_inv a b)
      * twoRegFullMulInputState w bits N numWin a b c (fun _ _ => 1)
      = twoRegFullMulInputState w bits N numWin a b c (fun x y => (g ^ x * y_inv ^ y) % N) := by
  unfold twoRegFullMulInputState
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  rw [Finset.mem_range] at hx hy
  rw [Matrix.mul_smul]
  congr 1
  rw [show controlBasis a b x y
        = basis_vector (2 ^ (a + b))
            (kron_vec_combine (⟨x, hx⟩ : Fin (2 ^ a)) (⟨y, hy⟩ : Fin (2 ^ b))).val by
      unfold controlBasis
      exact kron_vec_basis_eq_basis_combine a b ⟨x, hx⟩ ⟨y, hy⟩]
  exact twoRegWindowedModexpLadder_basis_action w bits N numWin g ginv y_inv y_inv_inv a b
    ⟨x, hx⟩ ⟨y, hy⟩ hw hbits hN1 hN2 hg hyi

#verify_clean
  FormalRV.Shor.TwoRegFullMulInputState.twoRegWindowedModexpLadder_on_fullMulInputState

end FormalRV.Shor.TwoRegFullMulInputState
