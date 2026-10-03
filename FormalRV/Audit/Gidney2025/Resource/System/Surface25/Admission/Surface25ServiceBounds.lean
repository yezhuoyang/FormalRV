import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Ownership.Surface25Memory
import FormalRV.QParamSpecSys.ServiceSweepAssembly

/-! Primitive service capacity for the actual distance-25 engineering component. This reuses the
saved source trace and memory theorem. The sweep proves the original machine checker on all six
service axes; complete opaque source-call admission and the paper theorem remain separate. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25ServiceBounds
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open Surface25Completion
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

sys_contract_fields machineFields "machine" from
  "FormalRV/Audit/Resource/PaperInputs/components/Gidney2025Surface25Fast/one.sysprog"

def supply : MachineContract.Supply := ⟨1000000, 6, 64, 8, 128, 16, 16⟩
def factories := [0, 1].filterMap (AuthoredResourceSpec.readFactory fields)

theorem supply_declared : MachineContract.supplyOf machineFields = .ok supply := by decide +kernel

def claimData (axis : MachineContract.Axis) := ServiceSweep.windows
  (MachineContract.weight timing program.env axis
    (extra := VerifiedResources.factoryDemand factories))
  (MachineContract.traceWindows timing program.env Surface25Trace.ops)

sys_service_claims gatesClaims := claimData .gates
theorem gates_exact : gatesClaims = claimData .gates := by rfl
theorem gates_bound : ServiceSweep.check 64 gatesClaims = true := by decide +kernel
#verify_clean gates_exact
#verify_clean gates_bound

sys_service_claims factoriesClaims := claimData .factories
theorem factories_exact : factoriesClaims = claimData .factories := by rfl
theorem factories_bound : ServiceSweep.check 6 factoriesClaims = true := by decide +kernel
#verify_clean factories_exact
#verify_clean factories_bound

sys_service_claims decodersClaims := claimData .decoders
theorem decoders_exact : decodersClaims = claimData .decoders := by rfl
theorem decoders_bound : ServiceSweep.check 8 decodersClaims = true := by decide +kernel
#verify_clean decoders_exact
#verify_clean decoders_bound

sys_service_claims classicalClaims := claimData .classical
theorem classical_exact : classicalClaims = claimData .classical := by rfl
theorem classical_bound : ServiceSweep.check 128 classicalClaims = true := by decide +kernel
#verify_clean classical_exact
#verify_clean classical_bound

sys_service_claims routingClaims := claimData .routing
theorem routing_exact : routingClaims = claimData .routing := by rfl
theorem routing_bound : ServiceSweep.check 16 routingClaims = true := by decide +kernel
#verify_clean routing_exact
#verify_clean routing_bound

sys_service_claims ancillaClaims := claimData .ancilla
theorem ancilla_exact : ancillaClaims = claimData .ancilla := by rfl
theorem ancilla_bound : ServiceSweep.check 16 ancillaClaims = true := by decide +kernel
#verify_clean ancilla_exact
#verify_clean ancilla_bound

theorem swept : ServiceSweepAdmission.machine timing program.env supply 1133 Surface25Trace.ops
    (VerifiedResources.factoryDemand factories) = true := by
  simp only [ServiceSweepAdmission.machine, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨by decide +kernel, by decide +kernel⟩, ?_⟩
  intro axis _
  cases axis with
  | gates =>
      change ServiceSweep.check 64 (claimData .gates) = true
      rw [← gates_exact]
      exact gates_bound
  | factories =>
      change ServiceSweep.check 6 (claimData .factories) = true
      rw [← factories_exact]
      exact factories_bound
  | decoders =>
      change ServiceSweep.check 8 (claimData .decoders) = true
      rw [← decoders_exact]
      exact decoders_bound
  | classical =>
      change ServiceSweep.check 128 (claimData .classical) = true
      rw [← classical_exact]
      exact classical_bound
  | routing =>
      change ServiceSweep.check 16 (claimData .routing) = true
      rw [← routing_exact]
      exact routing_bound
  | ancilla =>
      change ServiceSweep.check 16 (claimData .ancilla) = true
      rw [← ancilla_exact]
      exact ancilla_bound


theorem canonical :
    MachineContract.check timing program.env supply Surface25Memory.memory.final.peak
      Surface25Trace.ops (VerifiedResources.factoryDemand factories) = true := by
  rw [Surface25Memory.exact_peak, ← ServiceSweepAdmission.machine_eq]
  exact swept

/-- Every service demand is bounded at every nanosecond by the supply parsed from this file. -/
theorem every_service (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing program.env axis
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env Surface25Trace.ops) time ≤
        MachineContract.capacity supply axis :=
  MachineContract.check_service_bound timing program.env supply _ _ canonical axis time

#verify_clean supply_declared
#verify_clean swept
#verify_clean canonical
#verify_clean every_service
end FormalRV.Audit.SystemPaperInputs.Surface25ServiceBounds
