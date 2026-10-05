import FormalRV.Examples.CompilerExport.AllFixtures
import FormalRV.Compile.Execution.CheckedExecution

/-!
Concrete quantum compilation certificates for unchanged OCaml-exported files. The virtual-qubit
indexing and global parent-code inventory are computed from the actual target code and width.
These certificates combine full syntax/resource validation with independently expanded source
and target executions and checked signed Pauli supports. No matrix operator law is assumed.
-/

namespace FormalRV.CompilerExportTests.QuantumCompilationControls

open FormalRV.QParamQEC.Syntax (SourceFile File CodeBlock)
open FormalRV.QParamPPM
open FormalRV.Compile
open TranslationValidation (Environment GroundFactor)
open AddressedPauliMatrix (Placement Density)

def contiguous (code : CodeBlock) : Placement := fun address index ↦ address.2 * code.n + index

def inventory (family : String) (blocks : Nat) : List GroundFactor :=
  (List.range blocks).map fun block ↦ (family, block, 0, .z)

/-- Derive the finite global space from the exported code declaration and target data width. -/
def checkFixture (source : SourceFile) (target : File) (env : Environment := {}) : Bool :=
  match target.codes, target.progQ with
  | [code], some blocks =>
      let count := env.eval blocks
      CheckedExecution.check source target env (code.n * count) (contiguous code)
        (inventory env.dataFamily count) 1000 8 128
  | _, _ => false

def loopEnvironment : Environment := { vars := [("n", 2)] }
def nestedEnvironment : Environment := { vars := [("n", 2), ("m", 2)] }

theorem retained_loop_call_checked :
    checkFixture ParametricLoopCall.source ParametricLoopCall.target loopEnvironment = true :=
  by decide

theorem nested_loop_call_checked :
    checkFixture NestedLoopCall.source NestedLoopCall.target nestedEnvironment = true := by decide

theorem descending_loop_checked :
    checkFixture DescendingLoop.source DescendingLoop.target loopEnvironment = true := by decide

theorem empty_descending_loop_checked :
    checkFixture DescendingLoop.source DescendingLoop.target { vars := [("n", 0)] } = true := by decide

theorem wrong_descending_execution_refused :
    [checkFixture AscendingDescendingLoop.source AscendingDescendingLoop.target loopEnvironment,
     checkFixture DoubledDescendingLoop.source DoubledDescendingLoop.target loopEnvironment].all
      (! ·) = true := by decide

theorem descending_singleton_budget_required :
    ValidationTraversal.checkFile DescendingLoop.source DescendingLoop.target loopEnvironment 3 =
      false := by decide

theorem both_parameter_values_checked :
    [checkFixture ParameterBranch.source ParameterBranch.target { vars := [("n", 0)] },
     checkFixture ParameterBranch.source ParameterBranch.target { vars := [("n", 2)] }].all
      id = true := by decide

theorem constant_parameter_branches_checked :
    [checkFixture ConstantTrueBranch.source ConstantTrueBranch.target loopEnvironment,
     checkFixture ConstantFalseBranch.source ConstantFalseBranch.target loopEnvironment].all
      id = true := by decide

theorem wrong_parameter_execution_refused :
    [checkFixture DoubledParameterGuard.source DoubledParameterGuard.target loopEnvironment,
     checkFixture BothParameterArms.source BothParameterArms.target loopEnvironment,
     checkFixture WrongParameterArm.source WrongParameterArm.target loopEnvironment].all
      (! ·) = true := by decide

theorem parameter_branch_budget_required :
    ValidationTraversal.checkFile ParameterBranch.source ParameterBranch.target loopEnvironment 0 =
      false := by decide

theorem repeated_calls_checked :
    checkFixture TwoCalls.source TwoCalls.target = true := by decide

theorem source_overwrite_checked :
    checkFixture TwoAdaptiveUnits.source TwoAdaptiveUnits.target = true := by decide

theorem source_registers_checked :
    checkFixture SourceRegisters.source SourceRegisters.target = true := by decide

theorem steane_multiblock_checked :
    checkFixture SteaneTwoBlockY.source SteaneTwoBlockY.target = true := by decide

theorem lp2_multiblock_checked :
    checkFixture LP2ThreeLogicalProduct.source LP2ThreeLogicalProduct.target = true := by decide

theorem wrong_selector_and_reused_records_refused :
    [checkFixture WrongLastPair.source WrongLastPair.target,
     checkFixture WrongSecondSelector.source WrongSecondSelector.target,
     checkFixture ReusedCallBases.source ReusedCallBases.target,
     checkFixture ReusedNestedCallBases.source ReusedNestedCallBases.target nestedEnvironment].all
      (! ·) = true := by decide

theorem wrong_addressed_operators_refused :
    [checkFixture WrongAddressedBlock.source WrongAddressedBlock.target,
     checkFixture WrongAddressLogical.source WrongAddressLogical.target,
     checkFixture WrongAddressFamily.source WrongAddressFamily.target].all (! ·) = true := by decide

theorem wrong_call_or_loop_refused :
    [checkFixture WrongCallActual.source WrongCallActual.target loopEnvironment,
     checkFixture WrongCallDataBase.source WrongCallDataBase.target loopEnvironment,
     checkFixture LostNestedLoop.source LostNestedLoop.target nestedEnvironment].all (! ·) =
      true := by decide

private def capturedSource : SourceFile := {
  ParametricLoopCall.source with
  gadgets := ParametricLoopCall.source.gadgets.map fun gadget ↦
    { gadget with body := .meas (.var "rv_database") (.lit 0) } }

theorem hidden_scalar_capture_refused :
    checkFixture capturedSource ParametricLoopCall.target loopEnvironment = false := by decide

def nestedCode : CodeBlock := NestedLoopCall.target.codes[0]'(by decide)

def nestedBlocks : Nat :=
  nestedEnvironment.eval (NestedLoopCall.target.progQ.getD (.lit 0))

def nestedWidth : Nat := nestedCode.n * nestedBlocks

def nestedInventory : List GroundFactor := inventory nestedEnvironment.dataFamily nestedBlocks

theorem nested_receipt_available :
    CheckedExecution.check NestedLoopCall.source NestedLoopCall.target nestedEnvironment
      nestedWidth (contiguous nestedCode) nestedInventory 1000 8 128 = true := by decide

/-- The receipt is obtained from the executable public checker, not supplied as a premise. -/
noncomputable def nestedReceipt :
    CheckedExecution.Certificate NestedLoopCall.source NestedLoopCall.target nestedEnvironment
      nestedWidth (contiguous nestedCode) nestedInventory 1000 8 128 :=
  Classical.choice (CheckedExecution.check_sound _ _ _ _ _ _ _ _ _ nested_receipt_available)

theorem nested_receipt_code : nestedReceipt.code = nestedCode := by
  have h := congrArg List.head? nestedReceipt.codeDeclared
  have actual : NestedLoopCall.target.codes.head? = some nestedCode := by decide
  rw [actual] at h
  exact (Option.some.inj h).symm

theorem nested_receipt_source_body :
    nestedReceipt.body = NestedLoopCall.source.progBody.getD .nop :=
  (congrArg (fun body : Option QParamPPMAST ↦ body.getD .nop) nestedReceipt.sourceBody).symm

/-- Every public branch and source C/M record agrees for the actual nested-loop/call files.
The only quantum state assumption is membership in the declared global parent codespaces. -/
theorem nested_calls_quantum_and_records_correct
    (initial : CReg → Nat → Bool)
    (delivery : MagicSpecies → String → TargetExecution.Pair →
      TargetExecution.Step (Density nestedWidth))
    (state : TargetExecution.State (Density nestedWidth))
    (hstate : AddressedExecution.GlobalSpace nestedCode nestedWidth (contiguous nestedCode)
      nestedInventory state.quantum) :
    ∃ after outputs,
      TargetExecution.denote
        (TargetExecution.densityLeaf (AddressedExecution.model nestedWidth (contiguous nestedCode))
          nestedCode delivery)
        NestedLoopCall.target.gadgets 128 8 (CheckedExecution.targetContext nestedEnvironment)
        NestedLoopCall.target.body state = .ok outputs ∧
      Instrument.eval
        (ExecutionLaws.sourceLeaf (AddressedExecution.model nestedWidth (contiguous nestedCode))
          nestedCode (CheckedExecution.addressing nestedEnvironment))
        NestedLoopCall.source.gadgets 8 (CheckedExecution.sourceContext nestedEnvironment)
        (NestedLoopCall.source.progBody.getD .nop) (ExecutionSimulation.observe {} initial state) =
          .ok (outputs.map (ExecutionSimulation.observe after initial)) ∧
      ExecutionSimulation.Valid (AddressedExecution.GlobalSpace nestedCode nestedWidth
        (contiguous nestedCode) nestedInventory) outputs := by
  have hs : AddressedExecution.GlobalSpace nestedReceipt.code nestedWidth (contiguous nestedCode)
      nestedInventory state.quantum := by
    rw [nested_receipt_code]
    exact hstate
  simpa only [nested_receipt_code, nested_receipt_source_body] using
    nestedReceipt.correct initial delivery state hs

#verify_clean retained_loop_call_checked
#verify_clean nested_loop_call_checked
#verify_clean descending_loop_checked
#verify_clean empty_descending_loop_checked
#verify_clean wrong_descending_execution_refused
#verify_clean descending_singleton_budget_required
#verify_clean both_parameter_values_checked
#verify_clean constant_parameter_branches_checked
#verify_clean wrong_parameter_execution_refused
#verify_clean parameter_branch_budget_required
#verify_clean repeated_calls_checked
#verify_clean source_overwrite_checked
#verify_clean source_registers_checked
#verify_clean steane_multiblock_checked
#verify_clean lp2_multiblock_checked
#verify_clean wrong_selector_and_reused_records_refused
#verify_clean wrong_addressed_operators_refused
#verify_clean wrong_call_or_loop_refused
#verify_clean hidden_scalar_capture_refused
#verify_clean nested_receipt_available
#verify_clean nested_receipt_code
#verify_clean nested_receipt_source_body
#verify_clean nested_calls_quantum_and_records_correct

end FormalRV.CompilerExportTests.QuantumCompilationControls
