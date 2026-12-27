import FormalRV.Compile.Lowering.Walk.Hierarchical.HierarchicalFile

/-!
# Structural certificates from hierarchical lowering

This module constructs whole-file structural certificates from accepted hierarchical lowering:
`FileReceipt.replay`, `FileReceipt.expanded` and `FileReceipt.structural_complete`. Code, sign and rank, and
physical placement remain explicit local interpretation premises.
-/

namespace FormalRV.Compile.HierarchicalLowering

open TranslationValidation
open FormalRV.QParamQEC.Syntax
open AddressedPauliMatrix (Placement)
open LocalLowering (InputHeader)

noncomputable def FileReceipt.replay
    (receipt : FileReceipt cfg env source width result fuel) :
    DynamicReplay.Plan cfg.code (result.summary.declarations cfg)
      [DynamicFileStructure.initialCursor env]
      (SourceExecution.expand source.gadgets fuel (CheckedExecution.sourceContext env)
        (source.progBody.getD .nop))
      (DynamicPreparationMatch.spine (result.output.tree cfg env)) receipt.sourceProof.after :=
  receipt.sourceProof.sourceProof.plan

theorem FileReceipt.expanded (_receipt : FileReceipt cfg env source width result fuel)
    (family : cfg.ancillaFamily = "LogicalAncilla") :
    GuardedTargetExecution.expand (result.file cfg source width).gadgets result.output.budget
      fuel (CheckedExecution.targetContext env) (result.file cfg source width).body.spine =
        .ok (result.output.tree cfg env) := by
  simpa only [Result.file, LocalLowering.Result.file, LocalLowering.targetContext, family,
    CheckedExecution.targetContext] using! result.output.expands cfg env [] fuel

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
    (actions : (GuardedTargetExecution.atoms (result.output.tree cfg env)).all
      (DynamicFileStructure.checkAction cfg.code physicalWidth place inventory) = true) :
    (DynamicFileStructure.certify source (result.file cfg source width) env
      physicalWidth place inventory loopBudget fuel result.output.budget).isOk = true := by
  have header := generated_header cfg source env width result input body size indexed
  apply DynamicFileStructure.certify_complete source (result.file cfg source width) env
    physicalWidth place inventory loopBudget fuel result.output.budget
    (by rw [header]; rfl) rfl code sign rank
    (show source.progBody = some (source.progBody.getD .nop) by simp [body])
    (receipt.expanded input.ancillaFamily) receipt.replay receipt.scope layout actions

#verify_clean FileReceipt.replay
#verify_clean FileReceipt.expanded
#verify_clean FileReceipt.structural_complete

end FormalRV.Compile.HierarchicalLowering
