import FormalRV.Compile.System.Protocol.CheckedMergedDeclaration
import FormalRV.Examples.CompilerExport.GeneralCodeControls

/-! The actual emitted five-qubit measurement prefix and both merged-rank cases. -/
namespace FormalRV.CompilerArtifactTests.MergedDeclarationControls

open FormalRV.Compile FormalRV.Framework.PauliSem
open AddressedPauliMatrix TranslationValidation CheckedMergedDeclaration
open SignedPauliMatrix CanonicalStabilizer
open scoped Classical

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def emitted := (readPrefix Parsed.GeneralCode.target.body.spine).get (by decide)
def sourceFactors : List FormalRV.QParamPPM.PFactorS := [⟨.lit 0, .z, .q⟩]
def place : Placement := fun _ i ↦ i

theorem actual_prefix : Parsed.GeneralCode.target.body.spine =
    emitted.1.instructions ++ emitted.2 :=
  readPrefix_sound _ _ _ (by decide)

theorem actual_checked : checkConcreteMeasurement CodeInterpretation.fiveQubit 5 place
    Parsed.GeneralCode.target.mergedDecls {} sourceFactors emitted.1.program = true := by
  decide +kernel

theorem actual_rank_sign_execution (ρ : Density 5)
    (hstate : ∀ factors,
      sourceTarget CodeInterpretation.fiveQubit {} sourceFactors = some factors →
      ∀ g ∈ parentPaulis CodeInterpretation.fiveQubit 5 place factors,
        signedMatrix 5 g * ρ = ρ ∧ ρ * signedMatrix 5 g = ρ) :
    (∀ b, targetInstrument CodeInterpretation.fiveQubit 5 place {} emitted.1.program ρ b =
      sourceInstrument CodeInterpretation.fiveQubit 5 place {} sourceFactors ρ b) ∧
    ∃ p d, read emitted.1.program = some p ∧
      (p.merged.mty, CodeInterpretation.fiveQubit.name, p.target.length) ∈
        Parsed.GeneralCode.target.mergedDecls ∧
      interpret CodeInterpretation.fiveQubit 5 place (groundTarget {} p.target) = some d ∧
        Evidence 5 d ρ :=
  checked_program _ _ _ _ _ _ _ _ actual_checked hstate

def emptyParent : FormalRV.QEC.StabilizerCode := ⟨1, []⟩
def xTarget : PauliString := ⟨.plus, [.X]⟩

private theorem empty_span : MergedDeclarationRank.span emptyParent = ⊥ := by
  simp [MergedDeclarationRank.span, emptyParent]
  rfl

private theorem empty_rank : Module.finrank (ZMod 2) (MergedDeclarationRank.span emptyParent) =
    0 := by rw [empty_span]; exact finrank_bot _ _

theorem identity_adds_one (connection bare : Bool) :
    Module.finrank (ZMod 2) (MergedDeclarationRank.span
      (mergedOutcome emptyParent (PauliString.identity 1) connection bare)) = 1 := by
  rw [MergedDeclarationRank.declared_rank _ _ (by simp [emptyParent]) (by decide)]
  have hi : CodeRankPlaced.pauliVector 1 (PauliString.identity 1) = 0 := by decide
  simp only [empty_rank, empty_span, Submodule.mem_bot, Nat.zero_add]
  exact if_pos hi

theorem independent_adds_two (connection bare : Bool) :
    Module.finrank (ZMod 2) (MergedDeclarationRank.span
      (mergedOutcome emptyParent xTarget connection bare)) = 2 := by
  rw [MergedDeclarationRank.declared_rank _ _ (by simp [emptyParent]) (by decide)]
  have hi : CodeRankPlaced.pauliVector 1 xTarget ≠ 0 := by decide
  simp only [empty_rank, empty_span, Submodule.mem_bot, Nat.zero_add]
  exact if_neg hi

#verify_clean actual_prefix
#verify_clean actual_checked
#verify_clean actual_rank_sign_execution
#verify_clean identity_adds_one
#verify_clean independent_adds_two

end FormalRV.CompilerArtifactTests.MergedDeclarationControls
