import FormalRV.Compile.Lowering.Walk.Hierarchical.HierarchicalCorrect

/-!
# Generated QEC file of hierarchical lowering

This module generates headers, declarations and whole-file scope for arbitrary sequence and guard nesting:
`Result.file` builds the file, `generated_header` and `scope_checked` prove its header and scope, and
`file_correct` returns a `FileReceipt`. It extends local file construction without assuming successful output
scope validation.
-/

namespace FormalRV.Compile.HierarchicalLowering

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation
open LocalLowering (Config State Invariant InputHeader DataWithin OperandConditions)

def Result.file (cfg : Config) (source : SourceFile) (width : IdxExpr) (result : Result) : File :=
  { result.summary.file cfg source width with body := result.output.program cfg }

theorem generated_header (cfg : Config) (source : SourceFile) (env : Environment)
    (width : IdxExpr) (result : Result) (input : InputHeader cfg source env)
    (body : source.progBody = some program) (size : source.progQubits = some sourceWidth)
    (indexed : sourceWidth.eval env.vars env.arrays = env.eval width) :
    ValidationTraversal.validateHeader source (result.file cfg source width) env =
      .ok ⟨cfg.code, program, env.eval width, env.eval result.after.bindings.next⟩ :=
  LocalLowering.generated_header cfg source env width result.summary input body size indexed

theorem Lowered.source_data (d : Lowered cfg state program result)
    (bounded : DataWithin width ctx program) :
    DynamicFileScope.sourceBounds width (SourceExecution.expand gadgets fuel ctx program) =
      true := by
  induction d generalizing ctx with
  | «local» accepted => exact LocalLowering.source_data _ _ _ _ accepted bounded
  | embed indexed inside insideIH =>
      simpa only [SourceComposition.expansion] using! insideIH bounded.embedded
  | seq left right firstIH secondIH =>
      have first := firstIH (fun f member ↦ bounded f (List.mem_append_left _ member))
      have second := secondIH (fun f member ↦ bounded f (List.mem_append_right _ member))
      simpa only [SourceComposition.expansion] using! Bool.and_eq_true_iff.mpr ⟨first, second⟩
  | guard indexed selected inside insideIH =>
      simpa only [SourceComposition.expansion] using! insideIH bounded

theorem scope_checked (cfg : Config) (env : Environment) (source : SourceFile)
    (state : State) (program : QParamPPMAST) (width : IdxExpr) (result : Result)
    (input : InputHeader cfg source env)
    (body : source.progBody = some program) (size : source.progQubits = some sourceWidth)
    (indexed : sourceWidth.eval env.vars env.arrays = env.eval width)
    (accepted : lower cfg state program = .ok result)
    (data : DataWithin (env.eval width) (CheckedExecution.sourceContext env) program)
    (physical : env.usedAncilla = []) (records : env.usedRecord = [])
    (syndrome : env.usedSyndrome = []) (fuel : Nat) :
    DynamicFileScope.check source (result.file cfg source width) env
      (SourceExecution.expand source.gadgets fuel (CheckedExecution.sourceContext env) program)
      (result.output.tree cfg env) = true := by
  have windows := (safety accepted env).windows
  have dataChecked := (derive cfg state program result accepted).source_data data
    (gadgets := source.gadgets) (fuel := fuel)
  have physicalChecked : DynamicFileScope.checkBands (env.eval result.after.physical)
      (result.summary.bands cfg env).physical = true := windows.physical.checked le_rfl
  have recordsChecked := windows.records.checked (Nat.le_max_left
    (env.eval result.after.record) (env.eval result.after.syndrome))
  have syndromeChecked := windows.syndrome.checked (Nat.le_max_right
    (env.eval result.after.record) (env.eval result.after.syndrome))
  have logicalChecked : DynamicFileScope.checkBands (env.eval result.after.bindings.next)
      (result.summary.bands cfg env).logical = true := windows.logical.checked le_rfl
  unfold DynamicFileScope.check
  rw [generated_header cfg source env width result input body size indexed]
  have collected : DynamicFileScope.collect (GuardedTargetExecution.atoms
      (result.output.tree cfg env)) = result.summary.bands cfg env := result.output.bands cfg env
  have after : result.summary.after = result.after := rfl
  simp only [Result.file, LocalLowering.Result.file, collected,
    physical, records, syndrome, List.nil_append, LocalLowering.classical_capacity,
    after, dataChecked, physicalChecked, recordsChecked, syndromeChecked,
    logicalChecked, Bool.true_and]

structure FileReceipt (cfg : Config) (env : Environment) (source : SourceFile)
    (width : IdxExpr) (result : Result) (fuel : Nat) where
  sourceProof : Receipt cfg env (CheckedExecution.sourceContext env)
    (result.summary.declarations cfg) source.gadgets fuel (source.progBody.getD .nop)
    [DynamicFileStructure.initialCursor env] result
  scope : DynamicFileScope.check source (result.file cfg source width) env
    (SourceExecution.expand source.gadgets fuel (CheckedExecution.sourceContext env)
      (source.progBody.getD .nop)) (result.output.tree cfg env) = true

noncomputable def file_correct (cfg : Config) (env : Environment) (source : SourceFile)
    (program : QParamPPMAST) (width : IdxExpr) (result : Result) (fuel : Nat)
    (input : InputHeader cfg source env)
    (body : source.progBody = some program) (size : source.progQubits = some sourceWidth)
    (index : SourceIndex.lower sourceWidth = some width)
    (accepted : lower cfg {} program = .ok result)
    (entry : Invariant cfg env (CheckedExecution.sourceContext env) {}
      (DynamicFileStructure.initialCursor env))
    (operands : ∀ item ∈ result.output.items, OperandConditions cfg env item.op)
    (data : DataWithin (env.eval width) (CheckedExecution.sourceContext env) program)
    (physical : env.usedAncilla = []) (records : env.usedRecord = [])
    (syndrome : env.usedSyndrome = []) : FileReceipt cfg env source width result fuel := by
  refine ⟨?_, ?_⟩
  · have receipt := correct cfg env (CheckedExecution.sourceContext env)
      (result.summary.declarations cfg) source.gadgets fuel {} program
      [DynamicFileStructure.initialCursor env] result input.logical input.distance accepted
      (LocalLowering.generated_conditions cfg env result.summary operands)
      (by intro c member; rcases List.mem_singleton.mp member with rfl; exact entry)
    simpa only [body, Option.getD_some] using! receipt
  · simpa only [body, Option.getD_some] using!
      scope_checked cfg env source {} program width result input body size
        (entry.index sourceWidth width index) accepted data physical records syndrome fuel

#verify_clean generated_header
#verify_clean Lowered.source_data
#verify_clean scope_checked
#verify_clean file_correct

end FormalRV.Compile.HierarchicalLowering
