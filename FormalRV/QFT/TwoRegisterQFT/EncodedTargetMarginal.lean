/-
  FormalRV.QFT.TwoRegisterQFT — EncodedTargetMarginal: the ENCODED-TARGET generalization of the two-register
  QFT post-oracle state.  Instead of a computational basis target `|tgt x y⟩`, the oracle writes an arbitrary
  ENCODED target `enc (tgt x y)` into the data register (`enc : ℕ → data vector`).  This is the paper-faithful
  shape for GE2021's coset-encoded residues: the target family is `cosetState`-encoded residues, not raw basis
  states.  Under an orthonormality hypothesis on `enc`, the ideal-QFT control marginal is the SAME `fiberCtrl`
  fibre sum as the basis-target theorem `prob_partial_meas_twoRegQFTMeasState`.

  This file adds the state + the QFT action (a verbatim generalization of `twoRegQFTMeasState_action`, `enc` for
  `basis_vector`).  The regroup-by-fibre + Born-marginal step (reusing `prob_partial_meas_basis_sum_kron_orth`
  with the `enc`-orthonormality hypothesis) is the next step; see the module docstring note.

  Reuse-only.  No sorry / new axioms / native_decide.  Coherent ideal-QFT semantic layer.
-/
import FormalRV.QFT.TwoRegisterQFT.CircuitMeasurement
import FormalRV.Verifier.ProofGate

namespace FormalRV.QFT.TwoRegisterQFT

open scoped BigOperators
open FormalRV.Framework (uc_eval kron_vec basis_vector kron_vec_smul_left kron_vec_apply)
open FormalRV.SQIRPort (map_qubits uc_eval_control_register_circuit_kron_vec kron_vec_sum_left
  prob_partial_meas prob_partial_meas_basis_sum_kron_orth)

/-- **`kron_vec` distributes over a Finset-range left sum.**  Finset version of `kron_vec_sum_left`
    (which is stated only for Fintype `∑`). -/
theorem kron_vec_finset_sum_left {a b : Nat} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin (2 ^ a)) (Fin 1) ℂ) (φ : Matrix (Fin (2 ^ b)) (Fin 1) ℂ) :
    kron_vec (∑ y ∈ s, f y) φ = ∑ y ∈ s, kron_vec (f y) φ := by
  ext i j
  rw [Matrix.sum_apply, kron_vec_apply, Matrix.sum_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun y _ => (kron_vec_apply (f y) φ i j).symm)

/-- **Encoded-target post-oracle state.**  `∑_{x,y} c x y · |x⟩_A|y⟩_B ⊗ enc(tgt x y)`, with an arbitrary data
    encoding `enc : ℕ → (2^t)-dim vector` (e.g. `cosetState` for GE2021's coset residues), NOT a raw
    `basis_vector`. -/
noncomputable def twoRegEncodedOracleState (a b t : ℕ) (c : ℕ → ℕ → ℂ) (tgt : ℕ → ℕ → ℕ)
    (enc : ℕ → Matrix (Fin (2 ^ t)) (Fin 1) ℂ) : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ :=
  ∑ x ∈ Finset.range (2 ^ a), ∑ y ∈ Finset.range (2 ^ b),
    c x y • kron_vec (controlBasis a b x y) (enc (tgt x y))

/-- **★ QFT ⊗ I_target action on the ENCODED-target state.**  Each control pair `|x⟩|y⟩` is replaced by its
    two-register inverse-QFT image `qftCtrlAmp a b x y`, the encoded target factor `enc(tgt x y)` untouched.
    Verbatim generalization of `twoRegQFTMeasState_action` (`enc` for `basis_vector`); `uc_eval_control_register_
    circuit_kron_vec` acts on the control block and leaves the (arbitrary) data factor. -/
theorem twoRegEncodedQFTMeasState_action (a b t : ℕ) (ha : 0 < a) (hb : 0 < b)
    (c : ℕ → ℕ → ℂ) (tgt : ℕ → ℕ → ℕ) (enc : ℕ → Matrix (Fin (2 ^ t)) (Fin 1) ℂ) :
    uc_eval (liftedTwoRegQFT a b t) * twoRegEncodedOracleState a b t c tgt enc
      = ∑ x ∈ Finset.range (2 ^ a), ∑ y ∈ Finset.range (2 ^ b),
          c x y • kron_vec (qftCtrlAmp a b x y) (enc (tgt x y)) := by
  unfold twoRegEncodedOracleState liftedTwoRegQFT
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Matrix.mul_smul]
  congr 1
  rw [uc_eval_control_register_circuit_kron_vec (twoRegQFT a b) (twoRegQFT_wellTyped a b ha hb)
        (controlBasis a b x y) (enc (tgt x y))]
  unfold controlBasis qftCtrlAmp
  rw [uc_eval_twoRegQFT_kron a b ha hb (basis_vector (2 ^ a) x) (basis_vector (2 ^ b) y)]

/-- **★ Regroup the encoded-target measured state by target fibre.**  `= ∑_i (fiberCtrl i) ⊗ enc(i)`, where
    `fiberCtrl` is the SAME control-amplitude fibre sum as the basis-target case (`enc` only appears as the data
    factor).  Needs `tgt x y < 2^t` so every `(x,y)` lands in exactly one fibre.  Via `kron_vec_sum_left`/
    `kron_vec_smul_left` (distribute) + `Fin.sum_univ_eq_sum_range` + `Finset.sum_fiberwise_of_maps_to`. -/
theorem twoRegEncodedQFTMeasState_regroup (a b t : ℕ) (c : ℕ → ℕ → ℂ) (tgt : ℕ → ℕ → ℕ)
    (enc : ℕ → Matrix (Fin (2 ^ t)) (Fin 1) ℂ)
    (htgt : ∀ x, x < 2 ^ a → ∀ y, y < 2 ^ b → tgt x y < 2 ^ t) :
    (∑ x ∈ Finset.range (2 ^ a), ∑ y ∈ Finset.range (2 ^ b),
        c x y • kron_vec (qftCtrlAmp a b x y) (enc (tgt x y)))
      = ∑ i : Fin (2 ^ t), kron_vec (fiberCtrl a b t c tgt i) (enc i.val) := by
  symm
  rw [show (∑ i : Fin (2 ^ t), kron_vec (fiberCtrl a b t c tgt i) (enc i.val))
        = ∑ i : Fin (2 ^ t), ∑ x ∈ Finset.range (2 ^ a),
            ∑ y ∈ (Finset.range (2 ^ b)).filter (fun y => tgt x y = i.val),
              c x y • kron_vec (qftCtrlAmp a b x y) (enc (tgt x y)) from by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      unfold fiberCtrl
      rw [kron_vec_finset_sum_left]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [kron_vec_finset_sum_left]
      refine Finset.sum_congr rfl (fun y hy => ?_)
      rw [Finset.mem_filter] at hy
      rw [← hy.2, kron_vec_smul_left]]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [Finset.mem_range] at hx
  rw [Fin.sum_univ_eq_sum_range (fun iv => ∑ y ∈ (Finset.range (2 ^ b)).filter (fun y => tgt x y = iv),
        c x y • kron_vec (qftCtrlAmp a b x y) (enc (tgt x y))) (2 ^ t)]
  exact Finset.sum_fiberwise_of_maps_to
    (fun y hy => Finset.mem_range.mpr (htgt x hx y (Finset.mem_range.mp hy))) _

/-- **★★ Encoded-target ideal-QFT control marginal.**  If the encoding `enc` is ORTHONORMAL on the target
    values, the two-register-QFT control Born probability of outcome `(j,k)` equals the SAME target-fibre sum
    `∑_i ‖fiberCtrl … i (j,k)‖²` as the basis-target theorem — no dependence on the encoding beyond
    orthonormality.  Reuses `prob_partial_meas_basis_sum_kron_orth`. -/
theorem prob_partial_meas_twoRegEncodedQFTMeasState (a b t : ℕ) (ha : 0 < a) (hb : 0 < b)
    (c : ℕ → ℕ → ℂ) (tgt : ℕ → ℕ → ℕ) (enc : ℕ → Matrix (Fin (2 ^ t)) (Fin 1) ℂ)
    (htgt : ∀ x, x < 2 ^ a → ∀ y, y < 2 ^ b → tgt x y < 2 ^ t)
    (horth : ∀ i i' : Fin (2 ^ t),
      (∑ z : Fin (2 ^ t), starRingEnd ℂ (enc i'.val z 0) * enc i.val z 0) = if i = i' then (1 : ℂ) else 0)
    (j k : ℕ) (hj : j < 2 ^ a) (hk : k < 2 ^ b) :
    prob_partial_meas
        (basis_vector (2 ^ (a + b)) (FormalRV.Framework.kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a))
          (⟨k, hk⟩ : Fin (2 ^ b))).val)
        (uc_eval (liftedTwoRegQFT a b t) * twoRegEncodedOracleState a b t c tgt enc)
      = ∑ i : Fin (2 ^ t), Complex.normSq
          (fiberCtrl a b t c tgt i
            (FormalRV.Framework.kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))) 0) := by
  rw [twoRegEncodedQFTMeasState_action a b t ha hb c tgt enc,
      twoRegEncodedQFTMeasState_regroup a b t c tgt enc htgt]
  exact prob_partial_meas_basis_sum_kron_orth
    (FormalRV.Framework.kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).val
    (FormalRV.Framework.kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).isLt
    (fun i => fiberCtrl a b t c tgt i) (fun i => enc i.val) horth

/-- **Compatibility: encoded target = basis target.**  Instantiating `enc v := |v⟩` makes the encoded
    oracle state DEFINITIONALLY the basis-target `twoRegOracleState`. -/
theorem twoRegEncodedOracleState_basis (a b t : ℕ) (c : ℕ → ℕ → ℂ) (tgt : ℕ → ℕ → ℕ) :
    twoRegEncodedOracleState a b t c tgt (fun v => basis_vector (2 ^ t) v)
      = twoRegOracleState a b t c tgt := rfl

/-- **★ Compatibility corollary.**  With `enc v := |v⟩` (basis encoding), the encoded-target marginal is
    exactly the basis-target headline `prob_partial_meas_twoRegQFTMeasState` (same fibre sum).  Delegates to
    the existing basis theorem — no `htgt` needed, since basis orthonormality is total. -/
theorem prob_partial_meas_twoRegEncodedQFTMeasState_basis (a b t : ℕ) (ha : 0 < a) (hb : 0 < b)
    (c : ℕ → ℕ → ℂ) (tgt : ℕ → ℕ → ℕ) (j k : ℕ) (hj : j < 2 ^ a) (hk : k < 2 ^ b) :
    prob_partial_meas
        (basis_vector (2 ^ (a + b)) (FormalRV.Framework.kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a))
          (⟨k, hk⟩ : Fin (2 ^ b))).val)
        (uc_eval (liftedTwoRegQFT a b t)
          * twoRegEncodedOracleState a b t c tgt (fun v => basis_vector (2 ^ t) v))
      = ∑ i : Fin (2 ^ t), Complex.normSq
          (fiberCtrl a b t c tgt i
            (FormalRV.Framework.kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))) 0) := by
  have hfold : uc_eval (liftedTwoRegQFT a b t)
        * twoRegEncodedOracleState a b t c tgt (fun v => basis_vector (2 ^ t) v)
      = twoRegQFTMeasState a b t c tgt := rfl
  rw [hfold]
  exact prob_partial_meas_twoRegQFTMeasState a b t ha hb c tgt j k hj hk

#verify_clean FormalRV.QFT.TwoRegisterQFT.twoRegEncodedQFTMeasState_action
#verify_clean FormalRV.QFT.TwoRegisterQFT.twoRegEncodedQFTMeasState_regroup
#verify_clean FormalRV.QFT.TwoRegisterQFT.prob_partial_meas_twoRegEncodedQFTMeasState
#verify_clean FormalRV.QFT.TwoRegisterQFT.prob_partial_meas_twoRegEncodedQFTMeasState_basis

end FormalRV.QFT.TwoRegisterQFT
