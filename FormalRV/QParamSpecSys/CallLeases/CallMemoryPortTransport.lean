import FormalRV.QParamSpecSys.CallMemory.CallMemoryRules
import FormalRV.QParamSpecSys.CallLeases.LifetimePermutedInputs

/-! Reuse a canonical opaque-memory proof at the caller's actual lease order. This changes
only the proof interface: execution keeps the caller's identities, readiness, frames and
both historical peaks. It applies to mixed primitive/call traces as well as closed loops. -/
namespace FormalRV.QParamSpecSys.CallMemoryPortTransport
open FormalRV.System.SysProg Lifetimes CallMemory CallMemoryClosedFamily
set_option autoImplicit false

structure Equivalent (actual reference : CallMemory.State) : Prop where
  outside : LifetimeLeaseRefinement.Equivalent actual.outside reference.outside
  frames : actual.frames = reference.frames
  peak : actual.peak = reference.peak

theorem Equivalent.symm {actual reference : CallMemory.State}
    (same : Equivalent actual reference) : Equivalent reference actual :=
  ⟨⟨same.outside.live.symm, same.outside.peak.symm, same.outside.clock.symm⟩,
    same.frames.symm, same.peak.symm⟩

theorem transition {timing : SysParams} {env : String → Nat}
    {actual reference : CallMemory.State} {event : Event} {ledger : Ledger}
    {frames : List (Nat × Summary)} (same : Equivalent actual reference)
    (accepted : CallMemory.transition timing env reference event = some (ledger, frames)) :
    ∃ moved, CallMemory.transition timing env actual event = some (moved, frames) ∧
      LifetimeLeaseRefinement.Equivalent moved ledger := by
  have available (time : Nat) : Lifetimes.available actual.outside time =
      Lifetimes.available reference.outside time := by
    funext key
    exact same.outside.live.any_eq
  cases event with
  | primitive op =>
      simp only [CallMemory.transition, unprotected, same.frames] at accepted ⊢
      split at accepted
      · contradiction
      · rename_i permitted
        rw [if_neg permitted]
        obtain ⟨middle, ran, result⟩ := Option.bind_eq_some_iff.mp accepted
        cases Option.some.inj result
        have valid := same.outside.valid (Lifetimes.step_valid ran)
        refine ⟨Lifetimes.advance timing env actual.outside op, ?_, ?_⟩
        · simp [Lifetimes.step, valid]
        · rw [Lifetimes.step_eq_advance ran]
          exact same.outside.advance timing env op
  | enter id summary =>
      simp only [CallMemory.transition] at accepted ⊢
      rw [same.outside.clock, same.frames, available]
      simp only [same.outside.live.any_eq, unprotected, same.frames] at accepted ⊢
      split at accepted
      · rename_i legal
        rw [if_pos legal]
        cases Option.some.inj accepted
        exact ⟨_, rfl, same.outside.live.map _, same.outside.peak, rfl⟩
      · contradiction
  | leave id summary =>
      simp only [CallMemory.transition] at accepted ⊢
      rw [same.outside.clock, same.frames, available]
      simp only [same.outside.live.any_eq] at accepted ⊢
      split at accepted
      · rename_i legal
        rw [if_pos legal]
        cases Option.some.inj accepted
        have order := same.outside.live.append_right
          (summary.outputs.map (fun lease ↦ {lease with busyUntil := summary.finish}))
        exact ⟨_, rfl, order, by rw [same.outside.peak, order.length_eq], rfl⟩
      · contradiction

theorem step {timing : SysParams} {env : String → Nat}
    {actual reference final : CallMemory.State} {event : Event}
    (same : Equivalent actual reference)
    (accepted : CallMemory.step timing env reference event = some final) :
    ∃ result, CallMemory.step timing env actual event = some result ∧ Equivalent result final := by
  obtain ⟨pair, ran, result⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨moved, executed, related⟩ := transition same ran
  cases Option.some.inj result
  refine ⟨⟨moved, pair.2, max actual.peak (demand ⟨moved, pair.2, actual.peak⟩)⟩,
    ?_, related, rfl, ?_⟩
  · simp only [CallMemory.step, executed]
    rfl
  · simp only [demand, same.peak, related.live.length_eq]

theorem run {timing : SysParams} {env : String → Nat}
    {actual reference final : CallMemory.State} {events : List Event}
    (same : Equivalent actual reference)
    (accepted : CallMemory.run timing env events reference = some final) :
    ∃ result, CallMemory.run timing env events actual = some result ∧ Equivalent result final := by
  induction events generalizing actual reference with
  | nil => cases Option.some.inj accepted; exact ⟨actual, rfl, same⟩
  | cons event rest ih =>
      obtain ⟨middle, first, tail⟩ := Option.bind_eq_some_iff.mp accepted
      obtain ⟨moved, executed, related⟩ := step same first
      obtain ⟨result, ran, equal⟩ := ih related tail
      exact ⟨result, by simp only [CallMemory.run, executed, Option.bind_some, ran], equal⟩

/-- The assertion accepts any physical list order of exactly the named ports. -/
structure Boundary (ports : List Key) (time bound : Nat) (state : CallMemory.State) : Prop where
  closed : Closed (state.outside.live.map Lease.key) time bound state
  ports : (state.outside.live.map Lease.key).Perm ports

theorem Boundary.of_closed {ports : List Key} {time bound : Nat} {state : CallMemory.State}
    (saved : Closed ports time bound state) : Boundary ports time bound state := by
  refine ⟨?_, ?_⟩
  · simpa only [saved.keys] using saved
  · rw [saved.keys]

theorem Boundary.reorder {a b : List Key} {time bound : Nat} {state : CallMemory.State}
    (saved : Boundary a time bound state) (order : a.Perm b) : Boundary b time bound state :=
  ⟨saved.closed, saved.ports.trans order⟩

theorem Boundary.later {ports : List Key} {entry finish bound : Nat} {state : CallMemory.State}
    (saved : Boundary ports entry bound state) (later : entry ≤ finish) :
    Boundary ports finish bound state :=
  ⟨⟨saved.closed.frames, rfl, fun lease member ↦ (saved.closed.ready lease member).trans later,
    saved.closed.clock.trans later, saved.closed.localPeak, saved.closed.peak⟩, saved.ports⟩

theorem Boundary.transport {ports : List Key} {time bound : Nat}
    {actual reference : CallMemory.State} (same : Equivalent actual reference)
    (saved : Boundary ports time bound reference) : Boundary ports time bound actual := by
  refine ⟨⟨same.frames.trans saved.closed.frames, rfl, ?_,
    same.outside.clock.le.trans saved.closed.clock,
    same.outside.peak.le.trans saved.closed.localPeak,
    same.peak.le.trans saved.closed.peak⟩, (same.outside.live.map Lease.key).trans saved.ports⟩
  intro lease member
  exact saved.closed.ready lease (same.outside.live.mem_iff.mp member)

/-- Reordering a proof's input view does not reorder or initialize the executable caller. -/
theorem align {ports : List Key} {time bound : Nat} {actual : CallMemory.State}
    (saved : Boundary ports time bound actual) :
    ∃ reference, Equivalent actual reference ∧ Closed ports time bound reference := by
  have lifted : ∃ leases : List Lease, ports = leases.map Lease.key ∧ leases.Perm actual.outside.live := by
    exact (congrFun (congrFun (List.eq_map_comp_perm Lease.key) ports)
      actual.outside.live).mpr saved.ports.symm
  obtain ⟨leases, keys, order⟩ := lifted
  refine ⟨⟨⟨leases, actual.outside.peak, actual.outside.lastStart⟩, actual.frames, actual.peak⟩,
    ⟨⟨order.symm, rfl, rfl⟩, rfl, rfl⟩,
    saved.closed.frames, keys.symm, ?_, saved.closed.clock,
    saved.closed.localPeak, saved.closed.peak⟩
  intro lease member
  exact saved.closed.ready lease (order.mem_iff.mp member)

/-- Any saved local rule now accepts the caller's actual ordering, including mixed loops
with allocations and releases. No execution trace is evaluated by this proof. -/
theorem triple {timing : SysParams} {env : String → Nat} {events : List Event}
    {inputs outputs : List Key} {entry finish bound : Nat}
    (saved : CallMemoryRules.Triple timing env events
      (Closed inputs entry bound) (Closed outputs finish bound)) :
    CallMemoryRules.Triple timing env events
      (Boundary inputs entry bound) (Boundary outputs finish bound) := by
  intro actual incoming
  obtain ⟨reference, same, before⟩ := align incoming
  obtain ⟨final, accepted, ready⟩ := saved reference before
  obtain ⟨result, ran, related⟩ := run same accepted
  exact ⟨result, ran, Boundary.transport related (Boundary.of_closed ready)⟩

#verify_clean Equivalent.symm
#verify_clean transition
#verify_clean step
#verify_clean run
#verify_clean Boundary.of_closed
#verify_clean Boundary.reorder
#verify_clean Boundary.later
#verify_clean Boundary.transport
#verify_clean align
#verify_clean triple
end FormalRV.QParamSpecSys.CallMemoryPortTransport
