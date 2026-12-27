import FormalRV.Compile.Injection.Canonical.CanonicalPaddedOperator
import FormalRV.Compile.Register.WireObservationOperators
import FormalRV.QParamPPM.Pauli.PauliBasisConjugation

/-!
# Index conversion for the canonical source Pauli axes

This module converts the canonical source Pauli operators to padded circuit operators exactly: a source wire
`i` is the circuit wire `width - i - 1`, and no basis-state relabeling is left implicit. `axis` and
`logical_word` identify a one-wire axis and a logical word with `pad_u` of the local matrix `localAxis`, and
`product` identifies the canonical source product with the Pauli product of `circuitWords`.
-/

namespace FormalRV.Compile.CanonicalInjectionAxes

open FormalRV.Framework FormalRV.PauliRotation FormalRV.PPM.Prog
open scoped Kronecker

noncomputable def localAxis : PKind → Matrix (Fin 2) (Fin 2) ℂ
  | .x => σx
  | .y => σy
  | .z => σz

theorem one_wire (kind : PKind) : axisMat 1 [⟨0, kind⟩] = localAxis kind := by
  cases kind <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [axisMat, opsMat, kindFn_single, pkindToBQ, FormalRV.BQCode.Pauli.toMatrix,
      localAxis, σx, σy, σz, Matrix.reindex_apply, Matrix.kroneckerMap_apply,
      finProdFinEquiv, Fin.divNat, Fin.modNat]

theorem axis (width : Nat) (i : Fin width) (kind : PKind) :
    axisMat width [⟨i.val, kind⟩] = pad_u width (width - i.val - 1) (localAxis kind) := by
  let bounds : i.val + 1 ≤ width := by omega
  let chart := CanonicalPreparationChart.fromBound width i.val 1 bounds
  have injective : Function.Injective
      (CanonicalPreparationChart.boundedPorts width i.val 1 bounds) :=
    fun _ _ _ ↦ Subsingleton.elim _ _
  have hs := WireObservationOperators.axis chart (by omega) injective (0 : Fin 1) kind
  have hp := CanonicalPaddedOperator.partition_operator_at width i.val bounds (localAxis kind)
  have hv : (CanonicalPreparationChart.boundedPorts width i.val 1 bounds 0).val = i.val :=
    Nat.add_zero _
  simp only [hv, Fin.val_zero, one_wire] at hs
  have he := hs.trans hp.symm
  change (axisMat width [⟨i.val, kind⟩]).submatrix chart.index chart.index =
    (pad_u width (width - i.val - 1) (localAxis kind)).submatrix chart.index chart.index at he
  ext a b
  have entry := congrFun (congrFun he (chart.index.symm a)) (chart.index.symm b)
  simpa only [Matrix.submatrix_apply, Equiv.apply_symm_apply] using! entry

theorem logical_word (width : Nat) (i : Fin width) (kind : PKind) :
    SignedPauliMatrix.signedMatrix width (ExactCodeEncoder.logicalWord width kind i.val) =
      pad_u width (width - i.val - 1) (localAxis kind) := by
  rw [CanonicalLogicalAction.logical_word_axis, axis]

def circuitWords (width : Nat) (words : List CanonicalSourceExecution.Word) : PauliProduct :=
  (words.map fun w ↦ (⟨width - w.2 - 1, w.1⟩ : PFactor)).reverse

theorem product (width : Nat) (words : List CanonicalSourceExecution.Word)
    (bounds : ∀ w ∈ words, w.2 < width) :
    CanonicalSourceExecution.product width words =
      FormalRV.QParamPPM.PauliBasisConjugation.paulis width (circuitWords width words) := by
  unfold CanonicalSourceExecution.product FormalRV.QParamPPM.PauliBasisConjugation.paulis
    circuitWords
  rw [List.map_reverse, List.reverse_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro ⟨kind, wire⟩ hw
  rw [logical_word width ⟨wire, bounds (kind, wire) hw⟩ kind]
  cases kind <;> rfl

#verify_clean one_wire
#verify_clean axis
#verify_clean logical_word
#verify_clean product

end FormalRV.Compile.CanonicalInjectionAxes
