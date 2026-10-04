import FormalRV.QParamSpecSys.CallExecution.CallMixedExecution
import FormalRV.QParamSpecSys.Services.CallServiceContract
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

namespace FormalRV.Examples.CallMemory.Constructed
open FormalRV.System.SysProg QParamSpecSys CallMixedExecution
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

sys_certify_scheduled_resources from "FormalRV/Examples/CallMemory/borrowed_private.sysprog"

def leftSource := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "mixed" [.lit 0, .lit 0] ⟨.lit 0, .ns⟩).get (by decide +kernel)
def rightSource := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "mixed" [.lit 1, .lit 1] ⟨.lit 1000, .ns⟩).get (by decide +kernel)
def leftStorage := (CallLifetimeContract.certify timing program.env specFields "mixed" 0 2000
  leftSource.ops).get (by decide +kernel)
def rightStorage := (CallLifetimeContract.certify timing program.env specFields "mixed" 1000 3000
  rightSource.ops).get (by decide +kernel)
def leftMemory := (QParamSpecSys.CallMemory.certify timing program.env
  (leftSource.ops.map QParamSpecSys.CallMemory.Action.primitive)
  (SourceServices.localInputs program.env leftSource.ops)).get (by decide +kernel)
def rightMemory := (QParamSpecSys.CallMemory.certify timing program.env
  (rightSource.ops.map QParamSpecSys.CallMemory.Action.primitive)
  (SourceServices.localInputs program.env rightSource.ops)).get (by decide +kernel)
def left : Contract timing program.env :=
  ⟨specFields, "mixed", 0, 2000, leftSource.ops,
    leftSource.ops.map QParamSpecSys.CallMemory.Action.primitive, leftStorage, leftMemory,
    by decide +kernel⟩
def right : Contract timing program.env :=
  ⟨specFields, "mixed", 1000, 3000, rightSource.ops,
    rightSource.ops.map QParamSpecSys.CallMemory.Action.primitive, rightStorage, rightMemory,
    by decide +kernel⟩
def lg := left.ops[0]'(by decide +kernel)
def la := left.ops[1]'(by decide +kernel)
def lr := left.ops[2]'(by decide +kernel)
def rg := right.ops[0]'(by decide +kernel)
def ra := right.ops[1]'(by decide +kernel)
def rr := right.ops[2]'(by decide +kernel)
def l0 := Cursor.initial 0 left
def l1 := l0.advance lg [la, lr] (by decide +kernel)
def l2 := l1.advance la [lr] (by decide +kernel)
def l3 := l2.advance lr [] (by decide +kernel)
def r0 := Cursor.initial 1 right
def r1 := r0.advance rg [ra, rr] (by decide +kernel)
def r2 := r1.advance ra [rr] (by decide +kernel)
def r3 := r2.advance rr [] (by decide +kernel)
def inputs := VerifiedResources.dataInputs 2
def initial := QParamSpecSys.CallMemory.initial inputs
def onlyLeft := (QParamSpecSys.CallMemory.step timing program.env initial
  (.enter 0 left.summary)).get (by decide +kernel)
def both := (QParamSpecSys.CallMemory.step timing program.env onlyLeft
  (.enter 1 right.summary)).get (by decide +kernel)
def onlyRight := (QParamSpecSys.CallMemory.step timing program.env both
  (.leave 0 left.summary)).get (by decide +kernel)
def returned := (QParamSpecSys.CallMemory.step timing program.env onlyRight
  (.leave 1 right.summary)).get (by decide +kernel)

theorem exact_source : ops = [lg, la, lr, rg, ra, rr] ∧
    source_services.block.actions = [.call left.summary, .call right.summary] := by decide +kernel

/-- The second callee progresses while the first frame remains active. Each reserves its complete
footprint, including its private slot during internal idle gaps. -/
theorem admitted_plan : Plan timing program.env 4 [] initial 0 [lg, la, lr, rg, ra, rr]
    [] returned 2000 := by
  apply Plan.enter 0 left (middle := onlyLeft) (by decide +kernel) (by decide +kernel)
  apply Plan.internal (front := []) (rest := []) l0 lg [la, lr]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply Plan.internal (front := []) (rest := []) l1 la [lr]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply Plan.enter 1 right (middle := both) (by decide +kernel) (by decide +kernel)
  apply Plan.internal (front := []) (rest := [r0]) l2 lr []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply Plan.internal (front := [l3]) (rest := []) r0 rg [ra, rr]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply Plan.internal (front := [l3]) (rest := []) r1 ra [rr]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply Plan.leave (front := []) (rest := [r2]) l3 (middle := onlyRight)
    (by decide +kernel) (by decide +kernel)
  apply Plan.internal (front := []) (rest := []) r2 rr []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Plan.leave (front := []) (rest := []) r3 (middle := returned)
    (by decide +kernel) (by decide +kernel) Plan.nil

theorem constructed_physical_execution :
    ∃ output, Lifetimes.run timing program.env ops (Lifetimes.initial inputs) = some output ∧
      output.peak ≤ 4 ∧ (output.live.map Lifetimes.Lease.key).Perm inputs ∧ returned.frames = [] := by
  obtain ⟨output, ran, peak, ownership, frames⟩ := admitted_plan.from_initial (by decide +kernel)
  have finalKeys : returned.outside.live.map Lifetimes.Lease.key = inputs := by decide +kernel
  refine ⟨output, exact_source.1 ▸ ran, ?_, finalKeys ▸ ownership, frames⟩
  simpa [inputs, VerifiedResources.dataInputs] using peak

#verify_clean exact_source
#verify_clean admitted_plan
#verify_clean constructed_physical_execution
end FormalRV.Examples.CallMemory.Constructed
