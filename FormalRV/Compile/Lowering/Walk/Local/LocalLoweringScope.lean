import FormalRV.Compile.Lowering.Walk.Local.LocalLoweringFile
import FormalRV.Compile.Lowering.Walk.Local.LocalLoweringData
import FormalRV.Compile.FileCertificate.DynamicFileStructure

/-!
# Whole-file structural receipt of the local fragment

This module constructs the local fragment's whole-file structural receipt (`FileReceipt`, built by
`file_correct`). Header agreement, source data bounds and all four allocation checks are proved from input
conditions and lowering (`generated_conditions`, `scope_checked`); no successful whole-file scope check is an
assumption.
-/

namespace FormalRV.Compile.LocalLowering

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation

def OperandConditions (cfg : Config) (env : Environment) : Op → Prop
  | .measure target _ _ => target ≠ [] ∧
      (groundTarget env target).Pairwise factorsCommute ∧
      ∀ f ∈ target, env.eval f.logical < cfg.code.k
  | .rotation spec => LocalConditions cfg env [] (.rotation spec)
  | _ => True

theorem generated_conditions (cfg : Config) (env : Environment) (result : Result)
    (operands : ∀ item ∈ result.items, OperandConditions cfg env item.op) :
    result.Conditions cfg env (result.declarations cfg) := by
  intro item member
  have valid := operands item member
  cases measured : item.op with
  | prepare species source | frame target | conditional band target => trivial
  | rotation spec => simpa only [measured, OperandConditions, LocalConditions] using! valid
  | measure target reg source =>
      simp only [measured, OperandConditions] at valid
      exact ⟨valid.1, declaration_generated cfg result item target member measured, valid.2⟩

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
      (GuardedTargetExecution.sequence (result.actions cfg env)) = true := by
  have windows := resource_windows cfg env state program result accepted
  have dataChecked := source_data cfg state program result accepted data
    (gadgets := source.gadgets) (fuel := fuel)
  have physicalChecked : DynamicFileScope.checkBands (env.eval result.after.physical)
      (result.bands cfg env).physical = true := windows.physical.checked le_rfl
  have recordsChecked := windows.records.checked (Nat.le_max_left
    (env.eval result.after.record) (env.eval result.after.syndrome))
  have syndromeChecked := windows.syndrome.checked (Nat.le_max_right
    (env.eval result.after.record) (env.eval result.after.syndrome))
  have logicalChecked : DynamicFileScope.checkBands (env.eval result.after.bindings.next)
      (result.bands cfg env).logical = true := windows.logical.checked le_rfl
  unfold DynamicFileScope.check
  rw [generated_header cfg source env width result input body size indexed]
  simp only [Result.file, emitted_bands, physical, records, syndrome, List.nil_append,
    classical_capacity, bases, dataChecked, physicalChecked, recordsChecked, syndromeChecked,
    logicalChecked, Bool.true_and]

structure FileReceipt (cfg : Config) (env : Environment) (source : SourceFile)
    (width : IdxExpr) (result : Result) (fuel : Nat) where
  sourceProof : Receipt cfg env (CheckedExecution.sourceContext env) (result.declarations cfg)
    source.gadgets fuel (source.progBody.getD .nop)
    [DynamicFileStructure.initialCursor env] result
  targetProof : TargetComposition.Derivation [] (result.items.length + 1) fuel
    (targetContext cfg env) (result.file cfg source width).body.spine
    (GuardedTargetExecution.sequence (result.actions cfg env))
  scope : DynamicFileScope.check source (result.file cfg source width) env
    (SourceExecution.expand source.gadgets fuel (CheckedExecution.sourceContext env)
      (source.progBody.getD .nop)) (GuardedTargetExecution.sequence (result.actions cfg env)) = true

/-- Complete structural construction for a standalone file in the accepted local fragment. -/
noncomputable def file_correct (cfg : Config) (env : Environment) (source : SourceFile)
    (program : QParamPPMAST) (width : IdxExpr) (result : Result) (fuel : Nat)
    (input : InputHeader cfg source env)
    (body : source.progBody = some program) (size : source.progQubits = some sourceWidth)
    (index : SourceIndex.lower sourceWidth = some width)
    (accepted : lower cfg {} program = .ok result)
    (entry : Invariant cfg env (CheckedExecution.sourceContext env) {}
      (DynamicFileStructure.initialCursor env))
    (operands : ∀ item ∈ result.items, OperandConditions cfg env item.op)
    (data : DataWithin (env.eval width) (CheckedExecution.sourceContext env) program)
    (physical : env.usedAncilla = []) (records : env.usedRecord = [])
    (syndrome : env.usedSyndrome = []) : FileReceipt cfg env source width result fuel := by
  have widthMatches := entry.index sourceWidth width index
  have valid := compilation cfg env (CheckedExecution.sourceContext env) (result.declarations cfg)
    source.gadgets [] fuel {} program [DynamicFileStructure.initialCursor env] result
    input.logical input.distance accepted (generated_conditions cfg env result operands)
    (by intro c hc; rcases List.mem_singleton.mp hc with rfl; exact entry)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [body, Option.getD_some] using! valid.1
  · simpa only [Result.file, program_spine] using! valid.2
  · simpa only [body, Option.getD_some] using!
      scope_checked cfg env source {} program width result input body size widthMatches
        accepted data physical records syndrome fuel

#verify_clean generated_conditions
#verify_clean scope_checked
#verify_clean file_correct

end FormalRV.Compile.LocalLowering
