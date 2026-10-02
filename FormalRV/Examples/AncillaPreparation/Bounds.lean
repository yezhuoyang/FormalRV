import FormalRV.Examples.AncillaPreparation.Artifacts

/-! Lower bounds for every independently admitted reordering/retiming of the actual outputs.
Space comes from the source's collective return footprint; time comes from ancilla service work.
The separate artifact certificates witness the authored upper bounds on these same machines. -/
namespace FormalRV.Examples.AncillaPreparation
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

namespace Bandwidth5
def returnOp : SysOp := ops[26]'(by decide +kernel)
theorem lower {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 0 body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops) :
    17 ≤ candidate.ledger.peak ∧
      3400 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have space := ReleaseQubitFloor.every_schedule_floor candidate same returnOp
    (by decide +kernel : returnOp ∈ ops)
  have width : (Lifetimes.releasedKeys program.env returnOp).length = 17 := by decide +kernel
  have area := ProgramResourceBounds.every_schedule_work_floor ops candidate same .ancilla _
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  have amount : ProgramResourceBounds.work timing program.env factories .ancilla ops = 17200 :=
    by decide +kernel
  change _ ≤ 5 * TextResourceAudit.completionNs timing program.env candidate.ops at area
  rw [amount] at area
  exact ⟨width ▸ space, by omega⟩
theorem authored_lower : DeclaredLowerBounds.readLower specFields = some ⟨17, 3400⟩ :=
  by decide +kernel
#verify_clean lower
#verify_clean authored_lower
end Bandwidth5

namespace Bandwidth20
def returnOp : SysOp := ops[20]'(by decide +kernel)
theorem lower {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 0 body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops) :
    17 ≤ candidate.ledger.peak ∧
      850 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have space := ReleaseQubitFloor.every_schedule_floor candidate same returnOp
    (by decide +kernel : returnOp ∈ ops)
  have width : (Lifetimes.releasedKeys program.env returnOp).length = 17 := by decide +kernel
  have area := ProgramResourceBounds.every_schedule_work_floor ops candidate same .ancilla _
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  have amount : ProgramResourceBounds.work timing program.env factories .ancilla ops = 17200 :=
    by decide +kernel
  change _ ≤ 20 * TextResourceAudit.completionNs timing program.env candidate.ops at area
  rw [amount] at area
  exact ⟨width ▸ space, by omega⟩
theorem authored_lower : DeclaredLowerBounds.readLower specFields = some ⟨17, 850⟩ :=
  by decide +kernel
#verify_clean lower
#verify_clean authored_lower
end Bandwidth20

namespace Bandwidth40
def returnOp : SysOp := ops[19]'(by decide +kernel)
theorem lower {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 0 body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops) :
    17 ≤ candidate.ledger.peak ∧
      425 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have space := ReleaseQubitFloor.every_schedule_floor candidate same returnOp
    (by decide +kernel : returnOp ∈ ops)
  have width : (Lifetimes.releasedKeys program.env returnOp).length = 17 := by decide +kernel
  have area := ProgramResourceBounds.every_schedule_work_floor ops candidate same .ancilla _
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  have amount : ProgramResourceBounds.work timing program.env factories .ancilla ops = 17200 :=
    by decide +kernel
  change _ ≤ 40 * TextResourceAudit.completionNs timing program.env candidate.ops at area
  rw [amount] at area
  exact ⟨width ▸ space, by omega⟩
theorem authored_lower : DeclaredLowerBounds.readLower specFields = some ⟨17, 425⟩ :=
  by decide +kernel
#verify_clean lower
#verify_clean authored_lower
end Bandwidth40

namespace GE2021Block
def returnOp : SysOp := ops[92]'(by decide +kernel)
theorem lower {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 0 body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops) :
    729 ≤ candidate.ledger.peak ∧
      36450 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have space := ReleaseQubitFloor.every_schedule_floor candidate same returnOp
    (by decide +kernel : returnOp ∈ ops)
  have width : (Lifetimes.releasedKeys program.env returnOp).length = 729 := by decide +kernel
  have area := ProgramResourceBounds.every_schedule_work_floor ops candidate same .ancilla _
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  have amount : ProgramResourceBounds.work timing program.env factories .ancilla ops = 729200 :=
    by decide +kernel
  change _ ≤ 20 * TextResourceAudit.completionNs timing program.env candidate.ops at area
  rw [amount] at area
  exact ⟨width ▸ space, by omega⟩
theorem authored_lower : DeclaredLowerBounds.readLower specFields = some ⟨729, 36450⟩ :=
  by decide +kernel
#verify_clean lower
#verify_clean authored_lower
end GE2021Block
end FormalRV.Examples.AncillaPreparation
