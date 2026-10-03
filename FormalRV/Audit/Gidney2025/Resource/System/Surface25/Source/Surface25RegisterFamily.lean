import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Certificates.Surface25ResourceCertificate
import FormalRV.QParamSpecSys.RegisterOffset
import FormalRV.QParamSpecSys.IdentityServices
import FormalRV.QParamSpecSys.ClockServices

/-! Reuse the saved 5209-operation component at every register offset and start epoch.
The caller must supply the explicitly relocated incoming state. This local family does not
assert a source expansion, disjoint caller reservations or a complete paper certificate. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25RegisterFamily
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open Surface25Completion Surface25ServiceBounds
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

def original : ExecutionComposition.Certificate timing program.env Surface25Trace.ops
    (Lifetimes.initial (VerifiedResources.dataInputs 625)) (Protocol.initial []) 1133 where
  memoryAfter := Surface25Memory.memory.final.outside
  protocolAfter := Surface25Protocol.execution.final
  lifetime := Surface25LocalMemory.full_lifetime
  protocol := Surface25Protocol.execution.run
  peakBound := Nat.le_of_eq Surface25ResourceCertificate.physical_peak

def relocated (quantum : Reg → Nat) (classical : CReg → Nat) :=
  Surface25Trace.ops.map (RegisterOffset.operation program.env quantum classical)

def localExecution (quantum : Reg → Nat) (classical : CReg → Nat) :=
  IdentityTransport.execution (RegisterOffset.frameRenaming quantum classical)
    (RegisterOffset.images program.env quantum classical Surface25Trace.ops) original

def scheduledExecution (quantum : Reg → Nat) (classical : CReg → Nat) (epoch : Nat) :=
  ClockTranslation.execution epoch (localExecution quantum classical)

theorem local_peak (quantum : Reg → Nat) (classical : CReg → Nat) (epoch : Nat) :
    (scheduledExecution quantum classical epoch).memoryAfter.peak = 1133 :=
  Surface25ResourceCertificate.physical_peak

theorem local_complete (quantum : Reg → Nat) (classical : CReg → Nat) (epoch : Nat) :
    Protocol.complete (scheduledExecution quantum classical epoch).protocolAfter = true := by
  change Protocol.complete (ClockTranslation.protocol epoch
    (IdentityTransport.protocol (RegisterOffset.frameRenaming quantum classical)
      Surface25Protocol.execution.final)) = true
  rw [ClockTranslation.protocol_complete, IdentityTransport.protocol_complete]
  exact Surface25Protocol.finished

theorem local_ssa (quantum : Reg → Nat) (classical : CReg → Nat) (epoch : Nat) :
    WholeTraceSSA.check program.env
      ((relocated quantum classical).map (ClockTranslation.operation program.env epoch)) = true :=
  WholeTraceSSA.retimed_checked _
    (RegisterOffset.ssa quantum classical Surface25PhysicalChecks.ssa)

theorem service_load (quantum : Reg → Nat) (classical : CReg → Nat)
    (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing program.env axis
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env (relocated quantum classical)) time ≤
        MachineContract.capacity supply axis := by
  unfold relocated
  rw [IdentityTransport.service_load (RegisterOffset.frameRenaming quantum classical)
    timing factories (RegisterOffset.images program.env quantum classical Surface25Trace.ops) axis time]
  exact Surface25ResourceCertificate.all_machine_services axis time

theorem scheduled_service_load (quantum : Reg → Nat) (classical : CReg → Nat)
    (epoch : Nat) (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing program.env axis
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env
        ((relocated quantum classical).map (ClockTranslation.operation program.env epoch)))
      (time + epoch) ≤ MachineContract.capacity supply axis := by
  rw [ClockTranslation.load_shift]
  exact service_load quantum classical axis time

theorem all_service_times (quantum : Reg → Nat) (classical : CReg → Nat)
    (epoch : Nat) (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing program.env axis
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env
        ((relocated quantum classical).map (ClockTranslation.operation program.env epoch)))
      time ≤ MachineContract.capacity supply axis := by
  have bounds := Surface25ServiceBounds.canonical
  simp only [MachineContract.check, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at bounds
  refine (Laws.loadAt_le_peakSpec _ _ time).trans ?_
  rw [ClockTranslation.peak_shift]
  unfold relocated
  rw [IdentityTransport.service_peak (RegisterOffset.frameRenaming quantum classical)
    timing factories (RegisterOffset.images program.env quantum classical Surface25Trace.ops) axis]
  exact bounds.2 axis axis.mem_all

#verify_clean original
#verify_clean localExecution
#verify_clean scheduledExecution
#verify_clean local_peak
#verify_clean local_complete
#verify_clean local_ssa
#verify_clean service_load
#verify_clean scheduled_service_load
#verify_clean all_service_times
end FormalRV.Audit.SystemPaperInputs.Surface25RegisterFamily
