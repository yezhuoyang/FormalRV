import FormalRV.QParamSpecSys.SourceAssembly.MixedPlanClock

/-! Moving a source region's epoch moves every completion event, including empty-call returns.
These are bounds for the concrete translated schedule, not lower bounds for arbitrary retimings.
-/
namespace FormalRV.QParamSpecSys.SourceClockCompletion
open FormalRV.System.SysProg Materialize SourceCompletion
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem unshift {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
    {epoch finish : Nat} {program : SysProg}
    (event : Event timing gadgets globals locals epoch program finish) (delta : Nat) :
    ∀ offset, epoch = offset + delta →
      ∃ original, Event timing gadgets globals locals offset program original ∧
        finish = original + delta := by
  induction event with
  | @op locals epoch op =>
    intro offset same
    subst epoch
    refine ⟨opEnd timing globals locals offset op, .op, ?_⟩
    simp [opEnd, instantiateOp, Time.toNs, nexpr_eval,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  | left event ih =>
    intro offset same
    obtain ⟨original, source, equal⟩ := ih offset same
    exact ⟨original, .left source, equal⟩
  | right event ih =>
    intro offset same
    obtain ⟨original, source, equal⟩ := ih offset same
    exact ⟨original, .right source, equal⟩
  | @loop locals epoch binder lo hi period body j finish member event ih =>
    intro offset same
    subst epoch
    obtain ⟨original, source, equal⟩ := ih
      (offset + j * period.toNs (envOf (locals ++ globals))) (by omega)
    exact ⟨original, .loop member source, equal⟩
  | @callReturn locals epoch name args time gadget found =>
    intro offset same
    subst epoch
    refine ⟨start globals locals offset time + span globals locals gadget args,
      .callReturn found, ?_⟩
    simp only [start, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  | @callBody locals epoch name args time gadget finish found event ih =>
    intro offset same
    subst epoch
    obtain ⟨original, source, equal⟩ := ih (start globals locals offset time)
      (by simp only [start, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm])
    exact ⟨original, .callBody found source, equal⟩

/-- A concrete source deadline transports without executing the completion checker again. -/
theorem deadline {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
    {offset bound : Nat} {program : SysProg}
    (proved : ∀ finish, Event timing gadgets globals locals offset program finish → finish ≤ bound)
    (delta : Nat) {finish : Nat}
    (event : Event timing gadgets globals locals (offset + delta) program finish) :
    finish ≤ bound + delta := by
  obtain ⟨original, source, rfl⟩ := unshift event delta offset rfl
  exact Nat.add_le_add_right (proved original source) delta

#verify_clean unshift
#verify_clean deadline
end FormalRV.QParamSpecSys.SourceClockCompletion
