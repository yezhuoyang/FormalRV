import FormalRV.Compile.System.Physical.FrameTraversal
import FormalRV.QParamSpecSys.Certificate.ProgramResourceBounds

/-! Frame relocation preserves the mandatory service work used by schedule-independent lower
bounds. Candidates must independently satisfy the machine certificate; the emitted timestamps
are not assumed to constrain all alternative schedules. -/

namespace FormalRV.Compile.FrameTraversal
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option maxRecDepth 10000

theorem work (q : Reg → Nat) (c : CReg → Nat) (timing : SysParams) (env : String → Nat)
    (factories : List VerifiedResources.FactoryFootprint) (axis : MachineContract.Axis)
    (ops : List SysOp) :
    ProgramResourceBounds.work timing env factories axis
        (ops.map (PublicFrame.operation (fixed q c))) =
      ProgramResourceBounds.work timing env factories axis ops := by
  unfold ProgramResourceBounds.work
  simp only [List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro op member
  rw [(PublicFrame.image (fixed q c) env op).weight timing factories axis]
  rfl

/-- The old mandatory work bounds every legal schedule of the relocated instructions. -/
theorem every_schedule_work_floor (q : Reg → Nat) (c : CReg → Nat)
    {timing : SysParams} {env : String → Nat} {supply : MachineContract.Supply}
    {factories : List VerifiedResources.FactoryFootprint} {dataWidth : Nat}
    {program : SysProg} (ops : List SysOp)
    (candidate : VerifiedResources.Certificate timing env supply factories dataWidth program)
    (same : ProgramResourceBounds.SameInstructions
      (ops.map (PublicFrame.operation (fixed q c))) candidate.ops)
    (axis : MachineContract.Axis) (finish : Nat)
    (ends : ∀ op ∈ candidate.ops, op.startAt.toNs env + opHoldNsAt timing env op.kind ≤ finish) :
    ProgramResourceBounds.work timing env factories axis ops ≤
      MachineContract.capacity supply axis * finish := by
  have windows : ∀ window ∈ MachineContract.traceWindows timing env candidate.ops,
      window.2.1 ≤ finish := by
    intro window member
    unfold MachineContract.traceWindows at member
    obtain ⟨op, inside, rfl⟩ := List.mem_map.mp member
    exact ends op inside
  have bound := ProgramResourceBounds.every_schedule_work_floor _ candidate same axis finish windows
  rwa [work] at bound

#verify_clean work
#verify_clean every_schedule_work_floor

end FormalRV.Compile.FrameTraversal
