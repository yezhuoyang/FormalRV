import FormalRV.QParamSpecSys.CallExecution.CallMixedExecution
import FormalRV.QParamSpecSys.Services.CallServiceContract
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

/-! The nested boundary regression now constructs physical execution from callee contracts.
No intermediate physical ledger or successful whole-program lifetime run is supplied to the proof.
-/
namespace FormalRV.Examples.MixedSystemCalls.ConstructedExecution
open FormalRV.System.SysProg QParamSpecSys CallMixedExecution
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

sys_certify_scheduled_resources from "FormalRV/Examples/MixedSystemCalls/boundary_release.sysprog"

def sourceCall := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "outer" [] ⟨.lit 0, .ns⟩).get (by decide +kernel)

/-- The nested inner call retains its own opaque reservation in the outer contract. -/
def children := (SourceServices.compile timing program.gadgets program.witness specFields
  (VerifiedResources.factoryDemand factories) 64 [] ["outer"] 0 sourceCall.gadget.body).get
    (by decide +kernel)

def storage := (CallLifetimeContract.certify timing program.env specFields "outer" 0 1000
  sourceCall.ops).get (by decide +kernel)

def memory := (QParamSpecSys.CallMemory.certify timing program.env children.actions
  (SourceServices.localInputs program.env sourceCall.ops)).get (by decide +kernel)

def outer : Contract timing program.env :=
  ⟨specFields, "outer", 0, 1000, sourceCall.ops, children.actions, storage, memory,
    by decide +kernel⟩

def localOps := CallLifetimeContract.ordered program.env outer.ops
def allocation := localOps[0]'(by decide +kernel)
def gate := localOps[1]'(by decide +kernel)
def release := localOps[2]'(by decide +kernel)
def caller := ops[3]'(by decide +kernel)
def cursor0 := Cursor.initial 0 outer
def cursor1 := cursor0.advance allocation [gate, release] (by decide +kernel)
def cursor2 := cursor1.advance gate [release] (by decide +kernel)
def cursor3 := cursor2.advance release [] (by decide +kernel)

def inputs := VerifiedResources.dataInputs 1
def initial := QParamSpecSys.CallMemory.initial inputs
def active := (QParamSpecSys.CallMemory.step timing program.env initial
  (.enter 0 outer.summary)).get (by decide +kernel)
def returned := (QParamSpecSys.CallMemory.step timing program.env active
  (.leave 0 outer.summary)).get (by decide +kernel)
def finalReserved := (QParamSpecSys.CallMemory.step timing program.env returned
  (.primitive caller)).get (by decide +kernel)

theorem source_and_nested_contract :
    outer.ops = children.groups.flatMap GadgetServices.CertifiedGroup.ops ∧
      children.actions.length = 1 ∧
      (children.actions.all fun action ↦ match action with
        | .call _ => true | _ => false) = true ∧
      source_services.block.actions = [.call outer.summary, .primitive caller] ∧
      ops = [allocation, gate, release, caller] := by decide +kernel

/-- Only opaque admission, capacity, local order, and clock comparisons are checked numerically. -/
theorem admitted_plan :
    Plan timing program.env 2 [] initial 0 [allocation, gate, release, caller]
      [] finalReserved 1000 := by
  apply Plan.enter 0 outer (middle := active) (by decide +kernel) (by decide +kernel)
  apply Plan.internal (front := []) (rest := []) cursor0 allocation [gate, release]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply Plan.internal (front := []) (rest := []) cursor1 gate [release]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply Plan.internal (front := []) (rest := []) cursor2 release []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply Plan.leave (front := []) (rest := []) cursor3 (middle := returned)
    (by decide +kernel) (by decide +kernel)
  exact Plan.caller (middle := finalReserved) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) Plan.nil

/-- The general induction supplies the successful whole-program run and the two-qubit bound. -/
theorem constructed_physical_execution :
    ∃ output, Lifetimes.run timing program.env ops (Lifetimes.initial inputs) = some output ∧
      output.peak ≤ 2 ∧
      (output.live.map Lifetimes.Lease.key).Perm inputs ∧ finalReserved.frames = [] := by
  obtain ⟨output, ran, peak, ownership, frames⟩ :=
    admitted_plan.from_initial (by decide +kernel)
  have exactOps : ops = [allocation, gate, release, caller] := by decide +kernel
  have finalKeys : finalReserved.outside.live.map Lifetimes.Lease.key = inputs := by decide +kernel
  refine ⟨output, exactOps ▸ ran, ?_, finalKeys ▸ ownership, frames⟩
  simpa [inputs, VerifiedResources.dataInputs] using peak

#verify_clean source_and_nested_contract
#verify_clean admitted_plan
#verify_clean constructed_physical_execution
end FormalRV.Examples.MixedSystemCalls.ConstructedExecution
