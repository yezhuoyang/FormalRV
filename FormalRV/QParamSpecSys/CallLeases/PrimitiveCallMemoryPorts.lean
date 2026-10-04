import FormalRV.QParamSpecSys.CallLeases.CallMemoryPortTransport
import FormalRV.QParamSpecSys.CallMemory.PrimitiveCallMemoryHistory

/-! Saved primitive phases compose with opaque-memory rules. Chronological ordering is
derived from successful lifetime execution, and both actual caller peak histories survive.
The proof never reruns a saved phase or initializes the caller allocation. -/
namespace FormalRV.QParamSpecSys.PrimitiveCallMemoryPorts
open FormalRV.System.SysProg Lifetimes CallMemoryPortTransport
set_option autoImplicit false

theorem starts {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {before after : Ledger} (ran : Lifetimes.run timing env ops before = some after) :
    ∀ op ∈ ops, before.lastStart ≤ op.startAt.toNs env := by
  induction ops generalizing before with
  | nil => simp
  | cons head rest ih =>
      obtain ⟨middle, step, tail⟩ := Option.bind_eq_some_iff.mp ran
      have valid := Lifetimes.step_valid step
      simp only [validStep, Bool.and_eq_true, decide_eq_true_eq] at valid
      have first := valid.1.1.1.1.2
      intro op member
      rcases List.mem_cons.mp member with rfl | inside
      · exact first
      · have later := ih tail op inside
        rw [Lifetimes.step_eq_advance step] at later
        exact first.trans later

/-- Success implies precisely the stable chronology used by canonical primitive events. -/
theorem ordered {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {before after : Ledger} (ran : Lifetimes.run timing env ops before = some after) :
    ops.Pairwise (fun a b ↦ a.startAt.toNs env ≤ b.startAt.toNs env) := by
  induction ops generalizing before with
  | nil => exact .nil
  | cons head rest ih =>
      obtain ⟨middle, first, tail⟩ := Option.bind_eq_some_iff.mp ran
      refine List.pairwise_cons.mpr ⟨?_, ih tail⟩
      intro op member
      have later := starts tail op member
      rw [Lifetimes.step_eq_advance first] at later
      exact later

theorem events {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {before after : Ledger} (ran : Lifetimes.run timing env ops before = some after) :
    CallMemory.events env (ops.map CallMemory.Action.primitive) =
      ops.map CallMemory.Event.primitive := by
  rw [PrimitiveCallMemory.events_primitives, CallLifetimeContract.ordered, StableSort.byTime_eq,
    (ordered ran).insertionSort_eq]

/-- This is the only consistency premise needed when lifting a physical lifetime phase. -/
def Coherent (state : CallMemory.State) : Prop :=
  state.outside.live.length ≤ state.outside.peak ∧ state.outside.peak ≤ state.peak

theorem initial (inputs : List Key) : Coherent (CallMemory.initial inputs) :=
  ⟨Lifetimes.initial_live_le_peak inputs, Nat.le_refl _⟩

theorem step_coherent {timing : SysParams} {env : String → Nat}
    {before after : CallMemory.State} {event : CallMemory.Event}
    (incoming : Coherent before) (ran : CallMemory.step timing env before event = some after) :
    Coherent after := by
  obtain ⟨pair, accepted, result⟩ := Option.bind_eq_some_iff.mp ran
  have bounds : pair.1.live.length ≤ pair.1.peak ∧
      pair.1.peak ≤ max before.peak pair.1.live.length := by
    cases event with
    | primitive op =>
        simp only [CallMemory.transition] at accepted
        split at accepted
        · contradiction
        · obtain ⟨ledger, step, output⟩ := Option.bind_eq_some_iff.mp accepted
          cases Option.some.inj output
          refine ⟨Lifetimes.step_live_le_peak step, ?_⟩
          rw [Lifetimes.step_eq_advance step]
          exact max_le_max_right _ incoming.2
    | enter id summary =>
        simp only [CallMemory.transition] at accepted
        split at accepted
        · cases Option.some.inj accepted
          simpa only [List.length_map] using
            And.intro incoming.1 (incoming.2.trans (Nat.le_max_left _ _))
        · contradiction
    | leave id summary =>
        simp only [CallMemory.transition] at accepted
        split at accepted
        · cases Option.some.inj accepted
          exact ⟨Nat.le_max_right _ _, max_le_max_right _ incoming.2⟩
        · contradiction
  cases Option.some.inj result
  exact ⟨bounds.1, bounds.2.trans (max_le_max_left _ (Nat.le_add_right _ _))⟩

theorem run_coherent {timing : SysParams} {env : String → Nat}
    {before after : CallMemory.State} {trace : List CallMemory.Event}
    (incoming : Coherent before) (ran : CallMemory.run timing env trace before = some after) :
    Coherent after := by
  induction trace generalizing before with
  | nil => cases Option.some.inj ran; exact incoming
  | cons event rest ih =>
      obtain ⟨middle, first, tail⟩ := Option.bind_eq_some_iff.mp ran
      exact ih (step_coherent incoming first) tail

theorem execute {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {inputs outputs : List Key} {entry finish bound : Nat}
    {before : CallMemory.State} {final : Ledger}
    (incoming : Boundary inputs entry bound before) (healthy : Coherent before)
    (saved : Lifetimes.run timing env ops before.outside = some final)
    (ports : (final.live.map Lease.key).Perm outputs)
    (ready : ∀ lease ∈ final.live, lease.busyUntil ≤ finish)
    (clock : final.lastStart ≤ finish) (room : final.peak ≤ bound) :
    ∃ after, CallMemory.run timing env (CallMemory.events env
      (ops.map CallMemory.Action.primitive)) before = some after ∧
      Boundary outputs finish bound after ∧ Coherent after := by
  let after : CallMemory.State := ⟨final, [], max before.peak final.peak⟩
  have ran : CallMemory.run timing env (CallMemory.events env
      (ops.map CallMemory.Action.primitive)) before = some after := by
    rw [events saved]
    exact PrimitiveCallMemoryHistory.run incoming.closed.frames healthy.2 saved
  exact ⟨after, ran, ⟨⟨rfl, rfl, ready, clock, room,
    max_le incoming.closed.peak room⟩, ports⟩, run_coherent healthy ran⟩

#verify_clean starts
#verify_clean ordered
#verify_clean events
#verify_clean initial
#verify_clean step_coherent
#verify_clean run_coherent
#verify_clean execute
end FormalRV.QParamSpecSys.PrimitiveCallMemoryPorts
