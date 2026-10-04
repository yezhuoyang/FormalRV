import FormalRV.Examples.IdleMaintenance.AtomicDecode
import FormalRV.QParamSpecSys.Certificate.ProgramResourceBounds

namespace FormalRV.Examples.IdleMaintenance.AtomicDecodeOptimal
open FormalRV.QParamSpecSys FormalRV.System.SysProg

set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

sys_certify_scheduled_resources from
  "FormalRV/Examples/IdleMaintenance/atomic_decode_scheduled.sysprog"

theorem upper : TextResourceAudit.ScheduledMatches certificate 4 4000 := by decide +kernel

theorem same_instructions : ProgramResourceBounds.SameInstructions AtomicDecode.raw ops := by
  exact List.Perm.refl _

theorem source_work :
    ProgramResourceBounds.work timing program.env factories .classical AtomicDecode.raw = 8000 := by
  decide +kernel

/-- The actual optimized listing has the same complete quantum/record execution for every
input density, including coherent and unnormalized inputs. Leaf timing is resource-only. -/
theorem quantum_execution_same
    (calls : SystemInstrument.Calls (Matrix (Fin 16) (Fin 16) ℂ))
    (state : FormalRV.QParamPPM.Instrument.State (Matrix (Fin 16) (Fin 16) ℂ)) :
    SystemInstrument.run (FormalRV.Compile.SystemPhysicalInstrument.leaf AtomicDecode.arena)
        calls program.env 0 (Materialize.asProgram ops) state =
      SystemInstrument.run (FormalRV.Compile.SystemPhysicalInstrument.leaf AtomicDecode.arena)
        calls program.env 0 (Materialize.asProgram AtomicDecode.raw) state := by rfl

/-- Every independently admitted ordering and retiming of these source occurrences takes
at least 4000 ns. No emitted timestamps or loop periods occur in the work calculation. -/
theorem lower {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 4 body)
    (same : ProgramResourceBounds.SameInstructions AtomicDecode.raw candidate.ops) (finish : Nat)
    (ends : ∀ window ∈ MachineContract.traceWindows timing program.env candidate.ops,
      window.2.1 ≤ finish) : 4000 ≤ finish := by
  have floor := ProgramResourceBounds.every_schedule_work_floor AtomicDecode.raw
    candidate same .classical finish ends
  rw [source_work] at floor
  have capacity : MachineContract.capacity supply .classical = 2 := by decide +kernel
  rw [capacity] at floor
  omega

theorem qubit_lower {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 4 body) :
    4 ≤ candidate.ledger.peak := ProgramResourceBounds.data_qubit_floor candidate

#verify_clean upper
#verify_clean same_instructions
#verify_clean source_work
#verify_clean quantum_execution_same
#verify_clean lower
#verify_clean qubit_lower

end FormalRV.Examples.IdleMaintenance.AtomicDecodeOptimal
