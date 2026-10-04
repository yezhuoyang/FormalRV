import FormalRV.QParamSpecSys.LowerBounds.ServiceWorkReuse
import FormalRV.QParamSpecSys.Services.ClockServices

/-! Service-work lower bounds inside an arbitrary call interval. Time before entry
cannot pay for the callee's work. The candidate may be independently retimed and
reordered; only actual machine admission and containment in the interval are used. -/
namespace FormalRV.QParamSpecSys.ServiceWorkInterval
open FormalRV.System.SysProg MachineContract ProgramResourceBounds
set_option autoImplicit false

def rewind (env : String → Nat) (start : Nat) (op : SysOp) : SysOp :=
  {op with startAt := ⟨.lit (op.startAt.toNs env - start), .ns⟩}

theorem same (env : String → Nat) (start : Nat) (ops : List SysOp) :
    SameInstructions ops (ops.map (rewind env start)) := by
  unfold SameInstructions
  simp only [List.map_map, Function.comp_def, rewind, withoutStart]
  exact List.Perm.refl _

theorem restore (env : String → Nat) (start : Nat) (ops : List SysOp)
    (begins : ∀ op ∈ ops, start ≤ op.startAt.toNs env) :
    (ops.map (rewind env start)).map (ClockTranslation.operation env start) =
      ops.map (ClockTranslation.operation env 0) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro op member
  change {op with startAt := ⟨.lit (op.startAt.toNs env - start + start), .ns⟩} =
    {op with startAt := ⟨.lit (op.startAt.toNs env + 0), .ns⟩}
  rw [Nat.sub_add_cancel (begins op member), Nat.add_zero]

theorem load (timing : SysParams) (env : String → Nat)
    (factories : List VerifiedResources.FactoryFootprint) (axis : Axis)
    (start : Nat) (ops : List SysOp)
    (begins : ∀ op ∈ ops, start ≤ op.startAt.toNs env) (time : Nat) :
    Laws.loadAt (weight timing env axis (extra := VerifiedResources.factoryDemand factories))
      (traceWindows timing env (ops.map (rewind env start))) time =
    Laws.loadAt (weight timing env axis (extra := VerifiedResources.factoryDemand factories))
      (traceWindows timing env ops) (time + start) := by
  have shifted := ClockTranslation.load_shift timing env start factories axis
    (ops.map (rewind env start)) time
  rw [restore env start ops begins] at shifted
  have normalized := ClockTranslation.load_shift timing env 0 factories axis ops (time + start)
  simpa only [Nat.add_zero] using shifted.symm.trans normalized

/-- An admitted machine supplies at most capacity × elapsed time on each axis. -/
theorem machine {timing : SysParams} {env : String → Nat}
    {supply : Supply} {peak : Nat} {factories : List VerifiedResources.FactoryFootprint}
    {ops : List SysOp}
    (accepted : MachineContract.check timing env supply peak ops
      (VerifiedResources.factoryDemand factories) = true)
    (axis : Axis) (start finish : Nat)
    (begins : ∀ op ∈ ops, start ≤ op.startAt.toNs env)
    (ends : ∀ op ∈ ops, op.startAt.toNs env + opHoldNsAt timing env op.kind ≤ finish) :
    work timing env factories axis ops ≤ capacity supply axis * (finish - start) := by
  rw [← work_invariant timing env factories axis (same env start ops)]
  rw [work_eq_integral timing env factories axis _ (finish - start) (by
    intro actual member
    obtain ⟨op, present, rfl⟩ := List.mem_map.mp member
    have first := begins op present
    have last := ends op present
    change op.startAt.toNs env - start + opHoldNsAt timing env op.kind ≤ finish - start
    omega)]
  calc
    _ ≤ ∑ _time ∈ Finset.range (finish - start), capacity supply axis := by
      apply Finset.sum_le_sum
      intro time _
      rw [load timing env factories axis start ops begins]
      exact MachineContract.check_service_bound timing env supply peak ops accepted axis _
    _ = _ := by simp [Nat.mul_comm]

theorem every_schedule {timing : SysParams} {env : String → Nat}
    {supply : Supply} {peak : Nat} {factories : List VerifiedResources.FactoryFootprint}
    {original candidate : List SysOp}
    (instructions : SameInstructions original candidate)
    (accepted : MachineContract.check timing env supply peak candidate
      (VerifiedResources.factoryDemand factories) = true)
    (axis : Axis) (start : Nat)
    (begins : ∀ op ∈ candidate, start ≤ op.startAt.toNs env) :
    work timing env factories axis original ≤ capacity supply axis *
      (TextResourceAudit.completionNs timing env candidate - start) := by
  rw [← work_invariant timing env factories axis instructions]
  exact machine accepted axis start _ begins
    (fun _ member ↦ SourceScheduleBounds.completion_member timing env member)

#verify_clean same
#verify_clean restore
#verify_clean load
#verify_clean machine
#verify_clean every_schedule
end FormalRV.QParamSpecSys.ServiceWorkInterval
