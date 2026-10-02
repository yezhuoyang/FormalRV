import FormalRV.Examples.GE2021PreparationShared.RelocatedOperations

/-! Cache source fields inspected by the interval proof. The larger recursion
allowance is confined to checking small fields against parsed projections;
no loop, schedule, lifetime run or service checker is evaluated here. -/
namespace FormalRV.Examples.GE2021PreparationShared.OwnershipSourceInputs
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize
set_option autoImplicit false
set_option Elab.async false

sys_trace statements := some [AllocationLoop.raw, PreparationLoop.decoder]

def allocation := statements[0]
def decoder := statements[1]

set_option maxRecDepth 100000 in
theorem allocation_eq : AllocationLoop.raw = allocation := by rfl

set_option maxRecDepth 100000 in
theorem decoder_eq : PreparationLoop.decoder = decoder := by rfl

theorem allocation_closed (i : Nat) :
    opClosed [("rv_prepare_batch", i)] allocation = true := by rfl

theorem decoder_closed (i : Nat) :
    opClosed [("rv_maint_decode", i)] decoder = true := by rfl

set_option maxRecDepth 100000 in
theorem batch_structure : PreparationLoop.batch =
    .seq (.forRange "rv_maint_round" (.lit 0) PreparationLoop.rounds ⟨.lit 353800, .ns⟩
      PreparationLoop.callSite) (.op PreparationLoop.decoder) := by rfl

set_option maxRecDepth 100000 in
theorem loop_structure : PreparationLoop.loop =
    .forRange "rv_maint_decode" (.lit 0) (.lit 9) ⟨.lit 1073400, .ns⟩
      PreparationLoop.batch := by rfl

set_option maxRecDepth 100000 in
theorem extraction_found : RelocationInput.program.gadgets.find?
    (fun gadget ↦ gadget.name == "surfaceRoundLogicalAncilla") = some Input.ancilla := by rfl

set_option maxRecDepth 100000 in
theorem allocation_start (globals : Bindings) (abase sbase i : Nat) :
    i*400 + (RelocationInput.operation allocation).startAt.toNs
      (envOf ((("rv_prepare_batch", i) :: RelocatedSource.bindings abase sbase) ++ globals)) =
      i*400 := by rfl

set_option maxRecDepth 100000 in
theorem allocation_end (globals : Bindings) (abase sbase i : Nat) :
    SourceCompletion.opEnd Input.timing globals
      (("rv_prepare_batch", i) :: RelocatedSource.bindings abase sbase) (i*400)
      (RelocationInput.operation allocation) = i*400+400 := by rfl

#verify_clean allocation_eq
#verify_clean decoder_eq
#verify_clean allocation_closed
#verify_clean decoder_closed
#verify_clean batch_structure
#verify_clean loop_structure
#verify_clean extraction_found
#verify_clean allocation_start
#verify_clean allocation_end
end FormalRV.Examples.GE2021PreparationShared.OwnershipSourceInputs
