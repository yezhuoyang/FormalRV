import FormalRV.Examples.GE2021PreparationShared.RelocatedResources

/-! Cheap contract applications at different address/clock scales and capacities.
No control below expands or interprets preparation. These are local gadget facts;
they do not assert that its enclosing two-call program or full GE2021 is proved. -/
namespace FormalRV.Examples.GE2021PreparationShared.RelocatedReuse
open FormalRV.System.SysProg QParamSpecSys
open EncoderInput (env)
open RelocatedOperations (atEpoch)
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option Elab.async false

theorem first_call : TextResourceAudit.completionNs Input.timing env (atEpoch 17 13 7) ≤ 11396327 :=
  RelocatedResources.upper 17 13 7

theorem second_call : TextResourceAudit.completionNs Input.timing env
    (atEpoch 30000 40000 11396367) ≤ 22792687 :=
  RelocatedResources.upper 30000 40000 11396367

/-- Address and epoch size do not increase the number of local proof obligations. -/
theorem large_coordinates : TextResourceAudit.completionNs Input.timing env
    (atEpoch 1000000000000 1000000000000000 1000000000000000000) ≤ 1000000000011396320 :=
  RelocatedResources.upper 1000000000000 1000000000000000 1000000000000000000

/-- A separate sensitivity control, not a change to the audited paper machine. -/
def compactSupply : MachineContract.Supply :=
  { Input.supply with qubits := 1358, factories := 0 }

theorem compact_machine (abase sbase epoch : Nat) :
    MachineContract.check Input.timing env compactSupply
      (RelocatedResources.ledger abase sbase epoch).peak (atEpoch abase sbase epoch)
      (VerifiedResources.factoryDemand []) = true :=
  RelocatedResources.machine_admission abase sbase epoch compactSupply (by decide)
    (by intro axis; cases axis <;> decide)

def fasterRouting : MachineContract.Supply := { compactSupply with routedQubitsPerUs := 24 }

theorem faster_machine (abase sbase epoch : Nat) :
    MachineContract.check Input.timing env fasterRouting
      (RelocatedResources.ledger abase sbase epoch).peak (atEpoch abase sbase epoch)
      (VerifiedResources.factoryDemand []) = true :=
  RelocatedResources.machine_admission abase sbase epoch fasterRouting (by decide)
    (by intro axis; cases axis <;> decide)

/-- This necessary floor changes with actual routing capacity. The previously
constructed schedule remains an upper witness; it is not claimed optimal. -/
theorem faster_floor (abase sbase epoch : Nat) {candidate : List SysOp} {qubits : Nat}
    (same : ProgramResourceBounds.SameInstructions (atEpoch abase sbase epoch) candidate)
    (begins : ∀ op ∈ candidate, epoch ≤ op.startAt.toNs env)
    (admitted : MachineContract.check Input.timing env fasterRouting qubits candidate
      (VerifiedResources.factoryDemand []) = true) :
    epoch+4871750 ≤ TextResourceAudit.completionNs Input.timing env candidate := by
  have floor := RelocatedResources.routing_capacity_floor abase sbase epoch same begins admitted
  change 116922000 ≤ 24 * (_-epoch) at floor
  omega

#verify_clean first_call
#verify_clean second_call
#verify_clean large_coordinates
#verify_clean compact_machine
#verify_clean faster_machine
#verify_clean faster_floor
end FormalRV.Examples.GE2021PreparationShared.RelocatedReuse
