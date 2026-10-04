import FormalRV.QParamSpecSys.CallExecution.CallPlanAssembly
import FormalRV.QParamSpecSys.Execution.MixedProtocolExecution
import FormalRV.QParamSpecSys.Composition.ExecutionComposition
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

namespace FormalRV.Examples.MixedSystemCalls.ClassicalReturn
open FormalRV.System.SysProg QParamSpecSys MixedProtocolExecution
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000
sys_certify_scheduled_resources from "FormalRV/Examples/MixedSystemCalls/classical_return.sysprog"

def measureOp := ops[0]'(by decide +kernel)
def decodeOp := ops[1]'(by decide +kernel)
def frameOp := ops[2]'(by decide +kernel)
def callee := (certifyLocal timing program.env [measureOp, decodeOp] (Protocol.initial [])).get
  (by decide +kernel)
def measured := callee.advance measureOp [decodeOp] (by decide +kernel)
def returned := measured.advance decodeOp [] (by decide +kernel)
def caller := (certifyLocal timing program.env [frameOp] returned.state).get (by decide +kernel)
def final := caller.advance frameOp [] (by decide +kernel)

theorem transfer : Transfer [returned] [caller] := ⟨by decide +kernel, by decide +kernel⟩

theorem plan : Plan timing program.env [callee] 0 [measureOp, decodeOp, frameOp] [final] 3000 := by
  apply Plan.internal (front := []) (rest := []) callee measureOp [decodeOp]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply Plan.internal (front := []) (rest := []) measured decodeOp []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply Plan.boundary transfer
  exact Plan.internal (front := []) (rest := []) caller frameOp []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) Plan.nil

theorem constructed_protocol : ∃ output,
    Protocol.run timing program.env ops (Protocol.initial []) = some output ∧
      Protocol.complete output = true := by
  obtain ⟨output, ran, records, _, _⟩ := plan.execute
    (global := Protocol.initial []) (by decide +kernel) (by decide +kernel) rfl
  have order : ops = [measureOp, decodeOp, frameOp] := by decide +kernel
  have completed : Protocol.complete (aggregate [final]) = true := by decide +kernel
  exact ⟨output, by simpa only [order] using ran,
    (complete_of_records_perm records).trans completed⟩

theorem returned_readiness :
    returned.state.records.map (fun r ↦ r.decodedAt) = [some 3000] := by decide +kernel

theorem cannot_drop_record : ¬ Transfer [returned] [] := by
  intro transfer
  have count := transfer.records.length_eq
  have different : (aggregate [returned]).records.length ≠ (aggregate ([] : List (Cursor timing
      program.env)) ).records.length := by decide +kernel
  exact different count

#verify_clean transfer
#verify_clean plan
#verify_clean constructed_protocol
#verify_clean returned_readiness
#verify_clean cannot_drop_record
end FormalRV.Examples.MixedSystemCalls.ClassicalReturn
