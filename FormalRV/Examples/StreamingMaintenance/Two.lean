import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Commands.DeclaredLowerBounds
import FormalRV.Compile.Extraction.MaintenancePrimitives
import FormalRV.Examples.CompiledMaintenance.Source

/-! Full admission of one fresh streamed maintenance file on its actual declared machine.
The circuit checker reads the exact non-decoder projection; all remaining operations are
explicit decoder services. The lower bound quantifies over every admitted retiming with
the same physical instructions, rather than treating the emitted schedule as optimal. -/
namespace FormalRV.Examples.StreamingMaintenance.Two
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.Compile
open FormalRV.Examples.CompiledMaintenance (sourceCode)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

sys_certify_scheduled_resources from
  "FormalRV/Examples/StreamingMaintenance/rv_maint_decode.sysprog"

theorem observation : TextResourceAudit.ScheduledMatches certificate 5 44500 := by decide +kernel

theorem written_lower : DeclaredLowerBounds.readLower specFields = some ⟨4, 8500⟩ := by
  decide +kernel

theorem work : ProgramResourceBounds.work timing program.env factories .gates ops = 8500 := by
  decide +kernel

theorem lower {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 4 body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops) :
    4 ≤ candidate.ledger.peak ∧
      8500 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have floor := ProgramResourceBounds.every_schedule_work_floor ops candidate same .gates
    (TextResourceAudit.completionNs timing program.env candidate.ops)
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  rw [work] at floor
  have gateCapacity : MachineContract.capacity supply .gates = 1 := by decide +kernel
  rw [gateCapacity, Nat.one_mul] at floor
  exact ⟨ProgramResourceBounds.data_qubit_floor candidate, floor⟩

theorem all_services (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing program.env axis
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env ops) time ≤
        MachineContract.capacity supply axis :=
  VerifiedResources.services_fit region axis time

def decoders := ops.filter fun op ↦ match op.kind with
  | .decodeSyndrome _ => true | _ => false

def circuit := ops.filter fun op ↦ match op.kind with
  | .decodeSyndrome _ => false | _ => true

theorem decoded_exactly_once :
    decoders.flatMap (fun op ↦ Protocol.recordKeys program.env op.reads) =
      (List.range 10).map (fun i ↦ (.syndrome, i)) := by decide +kernel

theorem measured_response :
    (ops.filter (fun op ↦ match op.kind with | .measure _ => true | _ => false)).all
      (fun measured ↦ decoders.any (fun decoder ↦
        (Protocol.recordKeys program.env measured.writes).all
          (Protocol.recordKeys program.env decoder.reads).contains &&
        decide (measured.startAt.toNs program.env + timing.measureNs ≤
          decoder.startAt.toNs program.env) &&
        decide (decoder.startAt.toNs program.env + timing.decoderLatencyNs -
          (measured.startAt.toNs program.env + timing.measureNs) ≤ 17400))) = true := by
  decide +kernel

theorem checked : MaintenanceQuantum.check sourceCode 4 0 5 program.env circuit = true := by
  decide +kernel

def checks := (SystemSurgery.decodeChecks program.env 10 circuit).get (by decide +kernel)

theorem parsed : SystemSurgery.decodeChecks program.env 10 circuit = some checks := by
  decide +kernel

theorem readable : checks.all (MaintenancePrimitives.readable 4) = true := by decide +kernel

theorem preserves (outcomes : List Bool) (arity : outcomes.length = 10)
    (state : SystemSurgeryQuantum.Density 4)
    (inCode : MaintenanceQuantum.InCode sourceCode 4 0 state) :
    MaintenancePrimitives.run 4 10 program.env circuit outcomes state =
      some (if outcomes.any id then 0 else state) :=
  MaintenancePrimitives.checked_preserves sourceCode 4 0 5 program.env circuit
    checked checks parsed readable outcomes arity state inCode

#verify_clean observation
#verify_clean written_lower
#verify_clean work
#verify_clean lower
#verify_clean all_services
#verify_clean decoded_exactly_once
#verify_clean measured_response
#verify_clean checked
#verify_clean parsed
#verify_clean readable
#verify_clean preserves
end FormalRV.Examples.StreamingMaintenance.Two
