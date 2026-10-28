import FormalRV.QParamPPM.Pauli.PauliBasisPin

/-!
# The actual arbitrary Pauli measurement channel

The local basis proof and the measured parity ladder are composed here. All factor addresses
are arbitrary valid, distinct physical wires; all X, Y and Z combinations are included.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.PauliMeasurementChannel

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.PPM.Prog
open FormalRV.PauliRotation
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.LadderConjugation FormalRV.QParamPPM.MeasureResetCore
open FormalRV.QParamPPM.PauliLadderConjugation FormalRV.QParamPPM.PauliLadderChannel
open FormalRV.QParamPPM.PauliBasisConjugation FormalRV.QParamPPM.PauliBasisPin
open FormalRV.QParamSpecPPM.GateDictionary
open FormalRV.QParamSpecPPM.Junk
open Matrix

theorem basisPost_joint_pre (dim M : Nat) (P : PauliProduct)
    (hd : (P.map PFactor.qubit).Nodup) (hM : M ∉ P.map PFactor.qubit) :
    basisPost dim P * (parity dim (P.map PFactor.qubit) * pad_u dim M σz) *
      basisPre dim P = paulis dim P * pad_u dim M σz := by
  have hc := pad_comm_product dim M σz P (fun f ↦ pre f.kind) hM
  change pad_u dim M σz * basisPre dim P = basisPre dim P * pad_u dim M σz at hc
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hc, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, basisPost_parity_pre dim P hd]

theorem basisPost_projector_pre (dim M : Nat) (P : PauliProduct)
    (hd : (P.map PFactor.qubit).Nodup) (hw : ∀ f ∈ P, f.qubit < dim)
    (hM : M ∉ P.map PFactor.qubit) (b : Bool) :
    basisPost dim P * halfProj dim (signOf b)
        (parity dim (P.map PFactor.qubit) * pad_u dim M σz) * basisPre dim P =
      halfProj dim (signOf b) (paulis dim P * pad_u dim M σz) := by
  simp only [halfProj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, basisPost_pre dim P hd hw, basisPost_joint_pre dim M P hd hM]

/-- The production circuit measures the exact full Pauli operator, recording both outcomes. -/
theorem measurement_channel (dim M r : Nat) (P : PauliProduct) (hM : M < dim)
    (hd : (P.map PFactor.qubit).Nodup) (hw : ∀ f ∈ P, f.qubit < dim)
    (hMP : M ∉ P.map PFactor.qubit) (hrP : r ∉ P.map PFactor.qubit) (hrM : r ≠ M)
    (ρ : DensityMat dim) :
    c_eval (measurementCom dim M r P) ρ =
      conjBy (pad_u dim r σx)
        (conjBy (halfProj dim (signOf true) (paulis dim P * pad_u dim M σz)) ρ) +
      conjBy (halfProj dim (signOf false) (paulis dim P * pad_u dim M σz)) ρ := by
  have hvalid : ∀ q ∈ P.map PFactor.qubit, q < dim ∧ q ≠ M := by
    intro q hq
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
    exact ⟨hw f hf, fun he ↦ hMP (he ▸ List.mem_map.mpr ⟨f, hf, rfl⟩)⟩
  have hc := pad_comm_product dim r σx P (fun f ↦ post f.kind) hrP
  change pad_u dim r σx * basisPost dim P = basisPost dim P * pad_u dim r σx at hc
  have hpar : ∀ τ : DensityMat dim, c_eval (recordedParityCom dim M r (P.map PFactor.qubit)) τ =
      conjBy (pad_u dim r σx)
        (conjBy (halfProj dim (signOf true) (parity dim (P.map PFactor.qubit) * pad_u dim M σz)) τ) +
      conjBy (halfProj dim (signOf false) (parity dim (P.map PFactor.qubit) * pad_u dim M σz)) τ := by
    intro τ
    simpa only [conjBy, halfProj, one_div] using
      recorded_parity_channel dim M r _ hM hd hvalid hrP hrM τ
  simp only [measurementCom, c_eval_useq_rw, basisPre_channel dim P hw,
    basisPost_channel dim P hw]
  rw [hpar]
  rw [conjBy_add, conjBy_comm_of hc.symm]
  simp only [← conjBy_mul]
  have hp := fun b ↦ basisPost_projector_pre dim M P hd hw hMP b
  simp only [Matrix.mul_assoc] at hp
  simp only [Matrix.mul_assoc, hp]

/-- On the required clean syndrome wire, its temporary Z factor disappears exactly. -/
theorem joint_projector_clean (dim M : Nat) (C : Square dim) (b : Bool)
    (ρ : DensityMat dim) (hρ : SuppAt dim M false ρ) :
    conjBy (halfProj dim (signOf b) (C * pad_u dim M σz)) ρ =
      conjBy (halfProj dim (signOf b) C) ρ := by
  apply conjBy_reduce_herm _ _ (BaseUCom.proj M dim false) ρ
    (BaseUCom.proj_conjTranspose M dim false) (suppAt_conjBy_eq hρ)
  apply halfProj_mul_of_eq
  rw [Matrix.mul_assoc, padZ_mul_proj0]

theorem measurement_channel_clean (dim M r : Nat) (P : PauliProduct) (hM : M < dim)
    (hd : (P.map PFactor.qubit).Nodup) (hw : ∀ f ∈ P, f.qubit < dim)
    (hMP : M ∉ P.map PFactor.qubit) (hrP : r ∉ P.map PFactor.qubit) (hrM : r ≠ M)
    (ρ : DensityMat dim) (hρ : SuppAt dim M false ρ) :
    c_eval (measurementCom dim M r P) ρ =
      conjBy (pad_u dim r σx) (conjBy (halfProj dim (signOf true) (paulis dim P)) ρ) +
      conjBy (halfProj dim (signOf false) (paulis dim P)) ρ := by
  rw [measurement_channel dim M r P hM hd hw hMP hrP hrM]
  simp only [joint_projector_clean dim M _ _ ρ hρ]

/-- The exact emitted Pauli product is an involution at every valid distinct axis. -/
theorem paulis_squared (dim : Nat) (P : PauliProduct)
    (hd : (P.map PFactor.qubit).Nodup) (hw : ∀ f ∈ P, f.qubit < dim) :
    paulis dim P * paulis dim P = 1 := by
  have hdic := pauli_product_reverse_dictionary dim P hd hw
  change FormalRV.Descent.Dictionary.revPerm dim * axisMat dim P *
    FormalRV.Descent.Dictionary.revPerm dim = paulis dim P at hdic
  rw [← hdic, FormalRV.Descent.Dictionary.revPerm_conj_mul,
    axisMat_mul_self, Matrix.mul_one, FormalRV.Descent.Dictionary.revPerm_mul_self]

/-- Resource operations commute with the entire data Pauli, for arbitrary spectator entanglement. -/
theorem paulis_comm_resource (dim w : Nat) (P : PauliProduct)
    (hw : w ∉ P.map PFactor.qubit) (N : Matrix (Fin 2) (Fin 2) ℂ) :
    paulis dim P * pad_u dim w N = pad_u dim w N * paulis dim P :=
  (pad_comm_product dim w N P (fun f ↦ pauliMatrix f.kind) hw).symm

#verify_clean FormalRV.QParamPPM.PauliMeasurementChannel.measurement_channel
#verify_clean FormalRV.QParamPPM.PauliMeasurementChannel.measurement_channel_clean
#verify_clean FormalRV.QParamPPM.PauliMeasurementChannel.paulis_squared
#verify_clean FormalRV.QParamPPM.PauliMeasurementChannel.paulis_comm_resource

end FormalRV.QParamPPM.PauliMeasurementChannel
