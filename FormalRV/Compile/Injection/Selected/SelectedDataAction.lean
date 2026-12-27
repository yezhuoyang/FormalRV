import FormalRV.Compile.Injection.Canonical.CanonicalDataDiscard
import FormalRV.Compile.Register.WireObservationOperators

/-!
# Source Pauli products acting on the selected data observation

This module transports ordered source Pauli products and their rotations to the selected data observation:
`words` places a source axis on the circuit wires, and `product`, `rotation` and `rotation_quantum` show the
actual product and rotation act on the observed data as the source operators. The transport retains phases and
permits repeated factors; no normalization is assumed. `reduce_mul` and `conjugate` reduce block conjugations,
and `initial` and `canonical_initial` show the observation of an encoded input is the input itself.
-/

namespace FormalRV.Compile.SelectedDataAction

open FormalRV.Framework FormalRV.PauliRotation FormalRV.QParamSpecPPM.Junk
open CanonicalSourceExecution FormalRV.QParamPPM.Instrument
open scoped BigOperators Kronecker

variable {source width : Nat} {H : Type*} [Fintype H] [DecidableEq H]
variable {ports : Fin source → Fin width}

def words (ports : Fin source → Fin width) (axis : List (FormalRV.PPM.Prog.PKind × Fin source)) :
    List Word := axis.map fun w ↦ (w.1, (ports w.2).val)

theorem product (data : WireObservationChart.Certificate ports H)
    (injective : Function.Injective ports) (axis : List (FormalRV.PPM.Prog.PKind × Fin source)) :
    (CanonicalSourceExecution.product width (words ports axis)).submatrix data.index data.index =
      (1 : Matrix H H ℂ) ⊗ₖ CanonicalSourceExecution.product source (words id axis) := by
  have bounds : source ≤ width := by
    simpa only [Fintype.card_fin] using! Fintype.card_le_of_injective _ injective
  induction axis with
  | nil => simp [words, CanonicalSourceExecution.product]
  | cons w ws ih =>
    simp only [words, List.map_cons, CanonicalSourceExecution.product, List.prod_cons] at ih ⊢
    rw [← Matrix.submatrix_mul_equiv _ _ data.index data.index data.index, ih]
    simp only [id_eq]
    rw [CanonicalLogicalAction.logical_word_axis width w.1 (ports w.2),
      WireObservationOperators.axis data bounds injective w.2 w.1,
      CanonicalLogicalAction.logical_word_axis source w.1 w.2,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem rotation (data : WireObservationChart.Certificate ports H)
    (injective : Function.Injective ports) (axis : List (FormalRV.PPM.Prog.PKind × Fin source))
    (θ : ℝ) :
    (rotOf θ (CanonicalSourceExecution.product width (words ports axis))).submatrix
        data.index data.index =
      (1 : Matrix H H ℂ) ⊗ₖ rotOf θ (CanonicalSourceExecution.product source (words id axis)) := by
  change (Real.cos θ : ℂ) • (1 : Density (Fin (2 ^ width))).submatrix data.index data.index -
    ((Real.sin θ : ℂ) * Complex.I) •
      (CanonicalSourceExecution.product width (words ports axis)).submatrix
        data.index data.index = _
  rw [product data injective axis, Matrix.submatrix_one_equiv]
  ext ⟨h, i⟩ ⟨k, j⟩
  simp [rotOf, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_sub, mul_comm]
  split_ifs <;> simp_all

theorem reduce_mul {L : Type*} [Fintype L] [DecidableEq L]
    (U V : Matrix L L ℂ) (ρ : Matrix (H × L) (H × L) ℂ) :
    BlockObservation.reduce (((1 : Matrix H H ℂ) ⊗ₖ U) * ρ * (1 ⊗ₖ V)) =
      U * BlockObservation.reduce ρ * V := by
  ext i j
  simp [BlockObservation.reduce, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, mul_ite,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]

theorem conjugate (data : WireObservationChart.Certificate ports H)
    (U : Density (Fin (2 ^ width))) (u : Density (Fin (2 ^ source)))
    (equation : U.submatrix data.index data.index = (1 : Matrix H H ℂ) ⊗ₖ u)
    (ρ : Density (Fin (2 ^ width))) :
    CanonicalDataDiscard.quantum data (conjBy U ρ) =
      conjBy u (CanonicalDataDiscard.quantum data ρ) := by
  simp only [CanonicalDataDiscard.quantum, conjBy]
  rw [← Matrix.submatrix_mul_equiv _ _ data.index data.index data.index,
    ← Matrix.submatrix_mul_equiv _ _ data.index data.index data.index,
    ← Matrix.conjTranspose_submatrix, equation, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, reduce_mul]

theorem rotation_quantum (data : WireObservationChart.Certificate ports H)
    (injective : Function.Injective ports) (axis : List (FormalRV.PPM.Prog.PKind × Fin source))
    (θ : ℝ) (ρ : Density (Fin (2 ^ width))) :
    CanonicalDataDiscard.quantum data
      (conjBy (rotOf θ (CanonicalSourceExecution.product width (words ports axis))) ρ) =
      conjBy (rotOf θ (CanonicalSourceExecution.product source (words id axis)))
        (CanonicalDataDiscard.quantum data ρ) :=
  conjugate data _ _ (rotation data injective axis θ) ρ

theorem initial (data : WireObservationChart.Certificate ports H) (hidden : H)
    (ρ : Density (Fin (2 ^ source))) :
    CanonicalDataDiscard.quantum data
      (EncodingIsometry.encodeDensity (EncodingIsometry.slice data.index hidden) ρ) = ρ := by
  ext i j
  simp [CanonicalDataDiscard.quantum, BlockObservation.reduce, EncodingIsometry.encodeDensity,
    EncodingIsometry.slice, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    data.index.injective.eq_iff, ite_mul, mul_ite]
  rw [Finset.sum_eq_single hidden]
  · simp
  · intro h _ different
    simp [different]
  · simp

theorem canonical_initial (width actual wanted : Nat)
    (ha : 0 + actual ≤ width) (hw : 0 + wanted ≤ width) (same : actual = wanted)
    (ρ : Density (Fin (2 ^ wanted))) :
    CanonicalDataDiscard.quantum (CanonicalPreparationChart.fromBound width 0 wanted hw)
      (EncodingIsometry.encodeDensity
        (EncodingIsometry.slice (CanonicalPreparationChart.fromBound width 0 actual ha).index 0)
        (ρ.submatrix (finCongr (congrArg (2 ^ ·) same))
          (finCongr (congrArg (2 ^ ·) same)))) = ρ := by
  subst actual
  exact initial (CanonicalPreparationChart.fromBound width 0 wanted hw) 0 ρ

#verify_clean product
#verify_clean rotation
#verify_clean reduce_mul
#verify_clean conjugate
#verify_clean rotation_quantum
#verify_clean initial
#verify_clean canonical_initial

end FormalRV.Compile.SelectedDataAction
