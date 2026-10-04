import FormalRV.Compile.RecursiveChoiceFile
import FormalRV.Compile.RecursiveChoiceBounds
import FormalRV.Compile.RecursiveChoiceData

/-! Whole-file scope and replay receipts constructed from accepted recursive lowering.
Both source arms are checked; the selected target bands have disjoint bounded windows. -/
namespace FormalRV.Compile.RecursiveChoice

open FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open LocalLowering (Config InputHeader OperandConditions)

theorem scope_checked (cfg : Config) (env : Environment) (source : SourceFile)
    (program : QParamPPMAST) (width : IdxExpr) (result : Result) (fuel : Nat)
    (input : InputHeader cfg source env)
    (body : source.progBody = some program) (size : source.progQubits = some declared)
    (indexed : declared.eval env.vars env.arrays = env.eval width)
    (accepted : lower cfg {} 0 program = .ok result)
    (entry : HierarchicalLowering.SparseInvariant cfg env (CheckedExecution.sourceContext env) {}
      (DynamicFileStructure.initialCursor env))
    (operands : ∀ item ∈ result.output.items, OperandConditions cfg env item.op)
    (fresh : ChoiceSpine.Fresh env)
    (data : DataWithin (env.eval width) (CheckedExecution.sourceContext env) program)
    (physical : env.usedAncilla = []) (records : env.usedRecord = [])
    (syndrome : env.usedSyndrome = []) :
    DynamicFileScope.check source (result.file cfg source width) env
      (SourceExecution.expand source.gadgets fuel (CheckedExecution.sourceContext env) program)
      (result.output.tree cfg env) = true := by
  let d := derive cfg {} 0 program result accepted
  have windows := d.windows env (CheckedExecution.sourceContext env)
    (result.summary.declarations cfg) (DynamicFileStructure.initialCursor env)
    input.logical input.distance (generated_conditions cfg env result operands) fresh entry
  have sourceChecked := d.source_data data (gadgets := source.gadgets) (fuel := fuel)
  have physicalChecked := windows.physical.checked le_rfl
  have recordsChecked := windows.records.checked
    (Nat.le_max_left (env.eval result.after.record) (env.eval result.after.syndrome))
  have syndromeChecked := windows.syndrome.checked
    (Nat.le_max_right (env.eval result.after.record) (env.eval result.after.syndrome))
  have logicalChecked := windows.logical.checked le_rfl
  unfold DynamicFileScope.check
  rw [generated_header cfg source env width result input body size indexed]
  simpa only [Result.file, LocalLowering.Result.file, LocalLowering.classical_capacity,
    physical, records, syndrome, List.nil_append, sourceChecked, Bool.true_and] using
      Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
          ⟨physicalChecked, recordsChecked⟩, syndromeChecked⟩, logicalChecked⟩

structure FileReceipt (cfg : Config) (env : Environment) (source : SourceFile)
    (width : IdxExpr) (result : Result) (fuel : Nat) where
  after : List GuardedPreparationCursor.Cursor
  replay : SparseReplay.Derivation cfg.code (result.summary.declarations cfg)
    [DynamicFileStructure.initialCursor env]
    (SourceExecution.expand source.gadgets fuel (CheckedExecution.sourceContext env)
      (source.progBody.getD .nop))
    (DynamicPreparationMatch.spine (result.output.tree cfg env)) after
  invariant : ∀ c ∈ after, HierarchicalLowering.SparseInvariant cfg env
    (CheckedExecution.sourceContext env) result.after c
  histories : ContextHistory.Branches env {} result.after
    [DynamicFileStructure.initialCursor env] after
  scope : DynamicFileScope.check source (result.file cfg source width) env
    (SourceExecution.expand source.gadgets fuel (CheckedExecution.sourceContext env)
      (source.progBody.getD .nop)) (result.output.tree cfg env) = true

noncomputable def file_correct (cfg : Config) (env : Environment) (source : SourceFile)
    (program : QParamPPMAST) (width : IdxExpr) (result : Result) (fuel : Nat)
    (input : InputHeader cfg source env)
    (body : source.progBody = some program) (size : source.progQubits = some declared)
    (index : SourceIndex.lower declared = some width)
    (accepted : lower cfg {} 0 program = .ok result)
    (entry : HierarchicalLowering.SparseInvariant cfg env (CheckedExecution.sourceContext env) {}
      (DynamicFileStructure.initialCursor env))
    (operands : ∀ item ∈ result.output.items, OperandConditions cfg env item.op)
    (fresh : ChoiceSpine.Fresh env)
    (data : DataWithin (env.eval width) (CheckedExecution.sourceContext env) program)
    (physical : env.usedAncilla = []) (records : env.usedRecord = [])
    (syndrome : env.usedSyndrome = []) : FileReceipt cfg env source width result fuel := by
  have evidence := correct_generated cfg {} 0 program result accepted env
    (CheckedExecution.sourceContext env) source.gadgets fuel
    [DynamicFileStructure.initialCursor env]
    input.logical input.distance operands fresh (by simp)
    (by intro c member; rcases List.mem_singleton.mp member with rfl; exact entry)
  let after := Classical.choose evidence
  have receipt := Classical.choose_spec evidence
  refine ⟨after, ?_, receipt.2.1, receipt.2.2, ?_⟩
  · simpa only [body, Option.getD_some] using receipt.1
  · simpa only [body, Option.getD_some] using scope_checked cfg env source program width result fuel
      input body size (entry.exact.index declared width index) accepted entry operands fresh data
      physical records syndrome

theorem FileReceipt.expanded (_receipt : FileReceipt cfg env source width result fuel)
    (family : cfg.ancillaFamily = "LogicalAncilla") :
    GuardedTargetExecution.expand (result.file cfg source width).gadgets result.output.budget fuel
      (CheckedExecution.targetContext env) (result.file cfg source width).body.spine =
        .ok (result.output.tree cfg env) := by
  simpa only [Result.file, LocalLowering.Result.file, LocalLowering.targetContext, family,
    CheckedExecution.targetContext] using (result.output.decoding cfg env [] fuel).expands

#verify_clean scope_checked
#verify_clean file_correct
#verify_clean FileReceipt.expanded

end FormalRV.Compile.RecursiveChoice
