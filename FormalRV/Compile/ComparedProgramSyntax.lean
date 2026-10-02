import FormalRV.Compile.BodySyntaxComparison
import FormalRV.Compile.ScopedProgramFraming

/-! Connect accepted scoped lowering to actual exported body syntax. The finite comparison
constructs target decodings, while lowering supplies the source replay and histories. -/
namespace FormalRV.Compile.ComparedProgramSyntax

open FormalRV.QParamQEC.Syntax
open TranslationValidation (Environment)
open DynamicPreparationMatch (spine)

structure Certificate
    (d : ScopedProgramLowering.Lowered cfg scope offset above depth gadgets decls serial
      before source output) (actual : List Prog) where
  localBody : ScopedProgramFraming.check d = true
  comparison : BodySyntaxComparison.Compared (ScopedProgramFraming.relative d) actual

def generate
    (d : ScopedProgramLowering.Lowered cfg scope offset above depth gadgets decls serial
      before source output) (fuel : Nat) (actual : List Prog) : Option (Certificate d actual) := do
  if checked : ScopedProgramFraming.check d = true then
    let comparison ← BodySyntaxComparison.generate fuel (ScopedProgramFraming.relative d) actual
    return ⟨checked, comparison⟩
  else none

variable {cfg : LocalLowering.Config}
    {d : ScopedProgramLowering.Lowered cfg scope offset above depth gadgets decls serial
      before source output}

noncomputable def Certificate.construct
    (c : Certificate d actual)
    (names : ∀ serial : Nat, cfg.dataFamily ++ "Merged" ++ toString serial ≠ "LogicalAncilla")
    (env : Environment) (targets : List Gadget) (fuel : Nat) :
    CallRangeFraming.Certificate cfg.code decls targets c.comparison.budget fuel env offset
      actual (d.tree env) := by
  let framed := ScopedProgramFraming.construct d c.localBody names env targets fuel
  let compared := c.comparison.construct cfg.code decls targets fuel
    (CallAtomicCorrespondence.context env offset)
  have same := TargetReplayEquivalence.decoding_unique framed.decoding compared.firstDecoding
  refine ⟨compared.second, compared.secondDecoding, ?_⟩
  have related := framed.compatible
  rw [same] at related
  exact NestedReplayEquivalence.trans related compared.compatible

theorem Certificate.replay
    (c : Certificate d actual)
    (names : ∀ serial : Nat, cfg.dataFamily ++ "Merged" ++ toString serial ≠ "LogicalAncilla")
    (env : Environment) (targets : List Gadget) (fuel : Nat)
    (matched : SparseReplay.Derivation cfg.code decls inputs sourceTree
      (spine (d.tree env)) after) :
    SparseReplay.Derivation cfg.code decls inputs sourceTree
      (spine (c.construct names env targets fuel).tree) after :=
  TargetReplayTransport.replay matched (c.construct names env targets fuel).compatible

#verify_clean generate
#verify_clean Certificate.construct
#verify_clean Certificate.replay

end FormalRV.Compile.ComparedProgramSyntax
