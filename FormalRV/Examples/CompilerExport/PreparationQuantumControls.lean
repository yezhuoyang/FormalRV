import FormalRV.Examples.CompilerExport.EncodingControls
import FormalRV.Compile.Preparation.PreparationTensor
import FormalRV.Compile.Execution.PreparationObservation

/-!
Concrete ideal preparation laws from accepted Steane/LP2 encoder receipts. No normalization,
encoder-isometry, or local source/target channel equality is supplied by these controls.
Reset/rebind theorems preserve an arbitrary entangled input and explicitly hide old blocks.
-/

namespace FormalRV.Examples.CompilerExport.PreparationQuantumControls

open FormalRV.QParamPPM
open FormalRV.Compile
open CodeInterpretation PreparationExecution PreparationStates PreparationTensor PreparationObservation
open EncodingControls
open scoped BigOperators Kronecker

def steaneSlot : Fin 2 ↪ Fin (2 ^ steane.k) := Function.Embedding.refl _

def lp2Slot : Fin 2 ↪ Fin (2 ^ lp2.k) where
  toFun i := ⟨i.val, by have := i.isLt; change i.val < 4; omega⟩
  inj' := by
    intro i j h
    apply Fin.ext
    exact congrArg (fun x : Fin (2 ^ lp2.k) ↦ x.val) h

noncomputable def steaneT := encodedCarrier (species := .tState) steaneEncoder steaneSlot 2
noncomputable def steaneY := encodedCarrier (species := .yState) steaneEncoder steaneSlot 2
noncomputable def lp2T := encodedCarrier (species := .tState) lp2Encoder lp2Slot 2
noncomputable def lp2One := portEncoder (species := .tState) lp2Encoder lp2Slot
noncomputable def lp2CCZ := cczCarrier lp2One 2

theorem steane_t_normalized : ∑ i, steaneT.prepared i * star (steaneT.prepared i) = 1 :=
  encodedCarrier_normalized (species := .tState) steaneEncoder steaneSlot 2

theorem steane_y_normalized : ∑ i, steaneY.prepared i * star (steaneY.prepared i) = 1 :=
  encodedCarrier_normalized (species := .yState) steaneEncoder steaneSlot 2

theorem lp2_t_normalized : ∑ i, lp2T.prepared i * star (lp2T.prepared i) = 1 :=
  encodedCarrier_normalized (species := .tState) lp2Encoder lp2Slot 2

theorem lp2_ccz_three_blocks_normalized :
    ∑ i, lp2CCZ.prepared i * star (lp2CCZ.prepared i) = 1 :=
  cczCarrier_normalized lp2One (portEncoder_isometry (species := .tState) lp2Encoder lp2Slot) 2

theorem steane_t_parent_laws (op : FormalRV.QParamQEC.Syntax.CodeOper)
    (hop : op ∈ steane.stabs) (old : Fin (2 ^ steane.n)) :
    Respects ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
      SignedPauliMatrix.signedMatrix steane.n (denseOper steane.n op)) (steaneT.kraus old) :=
  encodedCarrier_respects (species := .tState) steaneEncoder steaneSlot 2 op hop old

theorem steane_y_parent_laws (op : FormalRV.QParamQEC.Syntax.CodeOper)
    (hop : op ∈ steane.stabs) (old : Fin (2 ^ steane.n)) :
    Respects ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
      SignedPauliMatrix.signedMatrix steane.n (denseOper steane.n op)) (steaneY.kraus old) :=
  encodedCarrier_respects (species := .yState) steaneEncoder steaneSlot 2 op hop old

theorem steane_t_fresh_reset (spectators : Nat)
    (source : Matrix (Fin spectators × Fin 2) (Fin spectators × Fin 2) ℂ)
    (physical : Matrix ((Fin spectators × Fin 128) × Fin 128)
      ((Fin spectators × Fin 128) × Fin 128) ℂ)
    (hbefore : observeOld physical = encodePort steaneEncoder.matrix source) :
    observeFresh (deliver (steaneEncoder.matrix.mulVec (ket .tState)) physical) =
      encodePort steaneEncoder.matrix (deliver (ket .tState) source) :=
  fresh_preparation_encoding _ steaneEncoder.isometry _ source physical hbefore

theorem steane_y_fresh_reset (spectators : Nat)
    (source : Matrix (Fin spectators × Fin 2) (Fin spectators × Fin 2) ℂ)
    (physical : Matrix ((Fin spectators × Fin 128) × Fin 128)
      ((Fin spectators × Fin 128) × Fin 128) ℂ)
    (hbefore : observeOld physical = encodePort steaneEncoder.matrix source) :
    observeFresh (deliver (steaneEncoder.matrix.mulVec (ket .yState)) physical) =
      encodePort steaneEncoder.matrix (deliver (ket .yState) source) :=
  fresh_preparation_encoding _ steaneEncoder.isometry _ source physical hbefore

/-- Three separate six-qubit LP2 blocks encode the eight-dimensional CCZ resource. -/
theorem lp2_ccz_fresh_reset (spectators : Nat)
    (source : Matrix (Fin spectators × Fin 8) (Fin spectators × Fin 8) ℂ)
    (physical : Matrix ((Fin spectators × Fin (64 * (64 * 64))) × Fin (64 * (64 * 64)))
      ((Fin spectators × Fin (64 * (64 * 64))) × Fin (64 * (64 * 64))) ℂ)
    (hbefore : observeOld physical = encodePort (triple lp2One) source) :
    observeFresh (deliver ((triple lp2One).mulVec (ket .cczState)) physical) =
      encodePort (triple lp2One) (deliver (ket .cczState) source) :=
  fresh_preparation_encoding _ (triple_isometry _ (portEncoder_isometry (species := .tState) lp2Encoder lp2Slot))
    _ source physical hbefore

#verify_clean steane_t_normalized
#verify_clean steane_y_normalized
#verify_clean lp2_t_normalized
#verify_clean lp2_ccz_three_blocks_normalized
#verify_clean steane_t_parent_laws
#verify_clean steane_y_parent_laws
#verify_clean steane_t_fresh_reset
#verify_clean steane_y_fresh_reset
#verify_clean lp2_ccz_fresh_reset

end FormalRV.Examples.CompilerExport.PreparationQuantumControls
