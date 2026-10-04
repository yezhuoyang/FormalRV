import FormalRV.Examples.ScalableLifetimeSelection.Inputs
import FormalRV.Examples.ScalableLifetimeSelection.ResidentInput
import FormalRV.QParamSpecSys.LowerBounds.ReleaseQubitFloor
import FormalRV.QParamSpecSys.Commands.DeclaredLowerBounds

/-! The authored lower bounds apply to every independently admitted retiming/reordering.
The complete certificates in Inputs and ResidentInput supply feasible upper witnesses.
These conservative floors use mandatory allocation width and preparation duration, not the
recorded schedule's timestamps or the size of its upper reservation.
-/
namespace FormalRV.Examples.ScalableLifetimeSelection.Bounds
open FormalRV.System.SysProg FormalRV.QParamSpecSys Inputs
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000
set_option Elab.async false

private theorem mandatory {timing : SysParams} {env : String → Nat}
    {supply : MachineContract.Supply} {factories : List VerifiedResources.FactoryFootprint}
    {data : Nat} {body : SysProg} {ops : List SysOp}
    (candidate : VerifiedResources.Certificate timing env supply factories data body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops)
    (allocation release : SysOp) (space time : Nat)
    (allocMember : allocation ∈ ops) (releaseMember : release ∈ ops)
    (width : (Lifetimes.releasedKeys env release).length = space)
    (duration : opHoldNsAt timing env allocation.kind = time) :
    space ≤ candidate.ledger.peak ∧
      time ≤ TextResourceAudit.completionNs timing env candidate.ops := by
  have qubits := ReleaseQubitFloor.every_schedule_floor candidate same release releaseMember
  have elapsed := ProgramResourceBounds.every_schedule_operation_floor (timing := timing)
    (env := env) same (TextResourceAudit.completionNs timing env candidate.ops)
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _)) allocation allocMember
  exact ⟨width ▸ qubits, duration ▸ elapsed⟩

theorem fast {body : SysProg}
    (candidate : VerifiedResources.Certificate Fast.timing Fast.program.env Fast.supply
      Fast.factories 0 body)
    (same : ProgramResourceBounds.SameInstructions Fast.ops candidate.ops) :
    3 ≤ candidate.ledger.peak ∧
      400 ≤ TextResourceAudit.completionNs Fast.timing Fast.program.env candidate.ops := by
  exact mandatory candidate same (Fast.ops[0]'(by decide +kernel))
    (Fast.ops[4]'(by decide +kernel)) 3 400 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem slow {body : SysProg}
    (candidate : VerifiedResources.Certificate Slow.timing Slow.program.env Slow.supply
      Slow.factories 0 body)
    (same : ProgramResourceBounds.SameInstructions Slow.ops candidate.ops) :
    3 ≤ candidate.ledger.peak ∧
      1250 ≤ TextResourceAudit.completionNs Slow.timing Slow.program.env candidate.ops := by
  exact mandatory candidate same (Slow.ops[0]'(by decide +kernel))
    (Slow.ops[4]'(by decide +kernel)) 3 1250 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem borrowed {body : SysProg}
    (candidate : VerifiedResources.Certificate Borrowed.timing Borrowed.program.env Borrowed.supply
      Borrowed.factories 2 body)
    (same : ProgramResourceBounds.SameInstructions Borrowed.ops candidate.ops) :
    3 ≤ candidate.ledger.peak ∧
      900 ≤ TextResourceAudit.completionNs Borrowed.timing Borrowed.program.env candidate.ops := by
  exact mandatory candidate same (Borrowed.ops[0]'(by decide +kernel))
    (Borrowed.ops[3]'(by decide +kernel)) 3 900 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem resident {body : SysProg}
    (candidate : VerifiedResources.Certificate ResidentInput.timing ResidentInput.program.env
      ResidentInput.supply ResidentInput.factories 0 body)
    (same : ProgramResourceBounds.SameInstructions ResidentInput.ops candidate.ops) :
    100 ≤ candidate.ledger.peak ∧ 400 ≤ TextResourceAudit.completionNs
      ResidentInput.timing ResidentInput.program.env candidate.ops := by
  exact mandatory candidate same (ResidentInput.ops[0]'(by decide +kernel))
    (ResidentInput.ops[193]'(by decide +kernel)) 100 400 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem authored :
    DeclaredLowerBounds.readLower Fast.specFields = some ⟨3, 400⟩ ∧
    DeclaredLowerBounds.readLower Slow.specFields = some ⟨3, 1250⟩ ∧
    DeclaredLowerBounds.readLower Borrowed.specFields = some ⟨3, 900⟩ ∧
    DeclaredLowerBounds.readLower ResidentInput.specFields = some ⟨100, 400⟩ := by decide +kernel

#verify_clean fast
#verify_clean slow
#verify_clean borrowed
#verify_clean resident
#verify_clean authored
end FormalRV.Examples.ScalableLifetimeSelection.Bounds
