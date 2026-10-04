import FormalRV.QParamSpecSys.CallExecution.CallMixedExecution
import FormalRV.QParamSpecSys.Services.CallServiceContract
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

namespace FormalRV.Examples.CallerExecution.Constructed
open FormalRV.System.SysProg QParamSpecSys CallMixedExecution
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

sys_certify_scheduled_resources from "FormalRV/Examples/CallerExecution/active_private.sysprog"

def sourceCall := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "work" [.lit 0, .lit 0] ⟨.lit 0, .ns⟩).get (by decide +kernel)
def storage := (CallLifetimeContract.certify timing program.env specFields "work" 0 4000
  sourceCall.ops).get (by decide +kernel)
def memory := (QParamSpecSys.CallMemory.certify timing program.env
  (sourceCall.ops.map QParamSpecSys.CallMemory.Action.primitive)
  (SourceServices.localInputs program.env sourceCall.ops)).get (by decide +kernel)
def work : Contract timing program.env :=
  ⟨specFields, "work", 0, 4000, sourceCall.ops,
    sourceCall.ops.map QParamSpecSys.CallMemory.Action.primitive, storage, memory,
    by decide +kernel⟩

def localOps := CallLifetimeContract.ordered program.env work.ops
def gate := localOps[0]'(by decide +kernel)
def allocation := localOps[1]'(by decide +kernel)
def release := localOps[2]'(by decide +kernel)
def callerOps := source_services.block.actions.filterMap fun action ↦ match action with
  | .primitive op => some op | _ => none
def caller0 := callerOps[0]'(by decide +kernel)
def caller1 := callerOps[1]'(by decide +kernel)
def caller2 := callerOps[2]'(by decide +kernel)
def caller3 := callerOps[3]'(by decide +kernel)
def caller4 := callerOps[4]'(by decide +kernel)
def cursor0 := Cursor.initial 0 work
def cursor1 := cursor0.advance gate [allocation, release] (by decide +kernel)
def cursor2 := cursor1.advance allocation [release] (by decide +kernel)
def cursor3 := cursor2.advance release [] (by decide +kernel)
def inputs := VerifiedResources.dataInputs 2
def initial := QParamSpecSys.CallMemory.initial inputs
def active := (QParamSpecSys.CallMemory.step timing program.env initial
  (.enter 0 work.summary)).get (by decide +kernel)
def state1 := (QParamSpecSys.CallMemory.step timing program.env active
  (.primitive caller0)).get (by decide +kernel)
def state2 := (QParamSpecSys.CallMemory.step timing program.env state1
  (.primitive caller1)).get (by decide +kernel)
def state3 := (QParamSpecSys.CallMemory.step timing program.env state2
  (.primitive caller2)).get (by decide +kernel)
def state4 := (QParamSpecSys.CallMemory.step timing program.env state3
  (.primitive caller3)).get (by decide +kernel)
def returned := (QParamSpecSys.CallMemory.step timing program.env state4
  (.leave 0 work.summary)).get (by decide +kernel)
def finalReserved := (QParamSpecSys.CallMemory.step timing program.env returned
  (.primitive caller4)).get (by decide +kernel)
def trace := [gate, allocation, caller0, caller1, caller2, caller3, release, caller4]

theorem exact_source : ops = trace ∧ source_services.block.actions =
    [.call work.summary, .primitive caller0, .primitive caller1, .primitive caller2,
      .primitive caller3, .primitive caller4] := by decide +kernel

/-- The callee keeps its private qubit while unrelated caller allocations and gates execute. -/
theorem admitted_plan : Plan timing program.env 4 [] initial 0 trace [] finalReserved 4000 := by
  apply Plan.enter 0 work (middle := active) (by decide +kernel) (by decide +kernel)
  apply Plan.internal (front := []) (rest := []) cursor0 gate [allocation, release]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply Plan.internal (front := []) (rest := []) cursor1 allocation [release]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply Plan.caller (middle := state1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply Plan.caller (middle := state2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply Plan.caller (middle := state3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply Plan.caller (middle := state4) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply Plan.internal (front := []) (rest := []) cursor2 release []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply Plan.leave (front := []) (rest := []) cursor3 (middle := returned)
    (by decide +kernel) (by decide +kernel)
  exact Plan.caller (middle := finalReserved) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) Plan.nil

theorem constructed_physical_execution :
    ∃ output, Lifetimes.run timing program.env ops (Lifetimes.initial inputs) = some output ∧
      output.peak ≤ 4 ∧ (output.live.map Lifetimes.Lease.key).Perm inputs ∧
      finalReserved.frames = [] := by
  obtain ⟨output, ran, peak, ownership, frames⟩ := admitted_plan.from_initial (by decide +kernel)
  have finalKeys : finalReserved.outside.live.map Lifetimes.Lease.key = inputs := by decide +kernel
  refine ⟨output, exact_source.1 ▸ ran, ?_, finalKeys ▸ ownership, frames⟩
  simpa [inputs, VerifiedResources.dataInputs] using peak

#verify_clean exact_source
#verify_clean admitted_plan
#verify_clean constructed_physical_execution
end FormalRV.Examples.CallerExecution.Constructed
