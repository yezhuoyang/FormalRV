import FormalRV.Compile.Lowering.Walk.Local.LocalLoweringScope

/-!
# Structural certificate from local lowering

This module feeds constructed local lowering into the existing structural certificate: `FileReceipt.replay`,
`FileReceipt.expanded` and `FileReceipt.structural_complete`, which succeeds without a supplied header, replay
or scope check. The remaining premises concern the declared code and its physical interpretation;
source/target matching, replay histories, emitted decoding and global resource checks are constructed.
-/

namespace FormalRV.Compile.LocalLowering

open TranslationValidation
open FormalRV.QParamQEC.Syntax
open AddressedPauliMatrix (Placement)

theorem action_spine (cfg : Config) (env : Environment) (result : Result) :
    DynamicPreparationMatch.spine
      (GuardedTargetExecution.sequence (result.actions cfg env)) = result.actions cfg env := by
  rcases result with ⟨after, items⟩
  induction items <;>
    simp_all [Result.actions, GuardedTargetExecution.sequence, DynamicPreparationMatch.spine]

noncomputable def FileReceipt.replay
    (receipt : FileReceipt cfg env source width result fuel) :
    DynamicReplay.Plan cfg.code (result.declarations cfg)
      [DynamicFileStructure.initialCursor env]
      (SourceExecution.expand source.gadgets fuel (CheckedExecution.sourceContext env)
        (source.progBody.getD .nop))
      (DynamicPreparationMatch.spine
        (GuardedTargetExecution.sequence (result.actions cfg env))) receipt.sourceProof.after :=
  by simpa only [action_spine] using! receipt.sourceProof.derivation.plan

theorem FileReceipt.expanded (receipt : FileReceipt cfg env source width result fuel)
    (family : cfg.ancillaFamily = "LogicalAncilla") :
    GuardedTargetExecution.expand (result.file cfg source width).gadgets (result.items.length + 1)
      fuel (CheckedExecution.targetContext env) (result.file cfg source width).body.spine =
        .ok (GuardedTargetExecution.sequence (result.actions cfg env)) := by
  simpa only [Result.file, targetContext, family, CheckedExecution.targetContext] using!
    receipt.targetProof.expands

/-- Structural certification succeeds without a supplied header, replay or scope check. -/
theorem FileReceipt.structural_complete
    (receipt : FileReceipt cfg env source width result fuel) (input : InputHeader cfg source env)
    (body : source.progBody = some program) (size : source.progQubits = some sourceWidth)
    (indexed : sourceWidth.eval env.vars env.arrays = env.eval width)
    (physicalWidth : Nat) (place : Placement) (inventory : List GroundFactor) (loopBudget : Nat)
    (code : CodeInterpretation.checkCode cfg.code = true)
    (sign : CodeRankCertificate.SignedConsistent cfg.code)
    (rank : Module.finrank (ZMod 2) (CodeRankCertificate.stabilizerSpan cfg.code) + cfg.code.k =
      cfg.code.n)
    (layout : AddressedPauliMatrix.layoutValid physicalWidth cfg.code.n place inventory = true)
    (actions : (GuardedTargetExecution.atoms
      (GuardedTargetExecution.sequence (result.actions cfg env))).all
        (DynamicFileStructure.checkAction cfg.code physicalWidth place inventory) = true) :
    (DynamicFileStructure.certify source (result.file cfg source width) env
      physicalWidth place inventory loopBudget fuel (result.items.length + 1)).isOk = true := by
  have header := generated_header cfg source env width result input body size indexed
  apply DynamicFileStructure.certify_complete source (result.file cfg source width) env
    physicalWidth place inventory loopBudget fuel (result.items.length + 1)
    (by rw [header]; rfl) rfl code sign rank
    (show source.progBody = some (source.progBody.getD .nop) by simp [body])
    (receipt.expanded input.ancillaFamily) receipt.replay receipt.scope layout actions

#verify_clean action_spine
#verify_clean FileReceipt.replay
#verify_clean FileReceipt.expanded
#verify_clean FileReceipt.structural_complete

end FormalRV.Compile.LocalLowering
