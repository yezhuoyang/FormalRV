import FormalRV.Compile.Execution.ObservedPreparationExecution
import FormalRV.Compile.Execution.ExecutionEncoding

/-!
# Initial observation of the logical input

The initial active-register observation must recover the original logical input. A finite operator
`Certificate` establishes this from an explicit encoder and a selected discarded basis state, and
`Certificate.correct` holds for every logical density, including unnormalized branches. Initial
inactive code blocks carry fixed encoded junk: `checkEncoding` and `EncodingCertificate` give their
encoding matrix with `EncodingCertificate.isometry` and `EncodingCertificate.codespace`.
-/

namespace FormalRV.Compile.PreparationInitial

open FormalRV.Compile.ObservedPreparationExecution
open FormalRV.Compile.EncodingIsometry
open scoped BigOperators

variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq L]

structure Certificate (observation : Kraus P L) (E : Matrix P L ℂ) where
  selected : Fin observation.count
  equation : ∀ i, observation.operator i * E = if i = selected then 1 else 0

theorem Certificate.correct (observation : Kraus P L) (E : Matrix P L ℂ)
    (c : Certificate observation E) (ρ : Matrix L L ℂ) :
    observation.run (encodeDensity E ρ) = ρ := by
  have hfactor : observation.run (encodeDensity E ρ) =
      ∑ i, (observation.operator i * E) * ρ * (observation.operator i * E).conjTranspose := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [encodeDensity, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hfactor, Finset.sum_eq_single c.selected]
  · rw [c.equation, ite_eq_left rfl]
    simp
  · intro i _ hi
    rw [c.equation, ite_eq_right hi]
    simp
  · simp

#verify_clean Certificate.correct

/-- Initial inactive code blocks carry fixed encoded junk, so they do not need independent
logical addresses. Check orbit injection and every parent range, then use the observation
certificate above to identify the active logical input. -/
def checkEncoding (code : FormalRV.QParamQEC.Syntax.CodeBlock)
    (place : AddressedPauliMatrix.Placement) (inventory : List TranslationValidation.GroundFactor)
    (w : ExecutionEncoding.Witness physicalWidth logicalWidth) : Bool :=
  decide (0 < w.orbitCount ∧ Function.Injective w.address) &&
    ExecutionEncoding.checkParents code place inventory w

structure EncodingCertificate (code : FormalRV.QParamQEC.Syntax.CodeBlock)
    (physicalWidth logicalWidth : Nat) (place : AddressedPauliMatrix.Placement)
    (inventory : List TranslationValidation.GroundFactor) where
  witness : ExecutionEncoding.Witness physicalWidth logicalWidth
  accepted : checkEncoding code place inventory witness = true

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

noncomputable def EncodingCertificate.matrix
    (c : EncodingCertificate code physicalWidth logicalWidth place inventory) :=
    encoder c.witness.address

theorem EncodingCertificate.isometry
    (c : EncodingCertificate code physicalWidth logicalWidth place inventory) :
    c.matrix.conjTranspose * c.matrix = 1 := by
  have h := c.accepted
  simp only [checkEncoding, Bool.and_eq_true, decide_eq_true_eq] at h
  have : Nonempty (Fin c.witness.orbitCount) := ⟨⟨0, h.1.1⟩⟩
  exact encoder_isometry c.witness.address h.1.2

theorem EncodingCertificate.codespace
    (c : EncodingCertificate code physicalWidth logicalWidth place inventory)
    (ρ : AddressedPauliMatrix.Density logicalWidth) :
    AddressedExecution.GlobalSpace code physicalWidth place inventory
    (encodeDensity c.matrix ρ) := by
  have h := c.accepted
  simp only [checkEncoding, Bool.and_eq_true] at h
  exact ExecutionEncoding.checkParents_sound code place inventory c.witness h.2 ρ

#verify_clean EncodingCertificate.isometry
#verify_clean EncodingCertificate.codespace

end FormalRV.Compile.PreparationInitial
