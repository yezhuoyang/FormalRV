import FormalRV.QParamSpecSys.CallExecution.CallBoundaryCoherence

/-!
# Caller instructions from the reservation ledger to physical leases

This module transfers admitted caller instructions from the reservation ledger to the actual physical
leases. `available_more_ready`, `step_more_ready` and `advance_more_ready` show that the physical
ledger is at least as ready, `untouched_filter` and `private_untouched` keep untouched leases, and
`step_preserves` and `run_preserves` carry the snapshot through a step and a run.
-/
namespace FormalRV.QParamSpecSys.CallCallerSnapshot
open FormalRV.System.SysProg Lifetimes CallMemoryReturn CallMemoryRefinement
open CallMemorySeparation CallBorrowedView CallBoundaryCoherence
set_option autoImplicit false

theorem available_more_ready {actual reference : Ledger}
    (keys : (actual.live.map Lease.key).Perm (reference.live.map Lease.key))
    (unique : (reference.live.map Lease.key).Nodup)
    (ready : ∀ lease ∈ actual.live, ∃ expected ∈ reference.live,
      expected.key = lease.key ∧ lease.busyUntil ≤ expected.busyUntil)
    {time : Nat} {key : Key} (availableRef : available reference time key = true) :
    available actual time key = true := by
  obtain ⟨expected, member, checked⟩ := List.any_eq_true.mp availableRef
  have facts : expected.key = key ∧ expected.busyUntil ≤ time := by simpa using! checked
  obtain ⟨lease, live, equal⟩ := List.mem_map.mp
    (keys.mem_iff.mpr (List.mem_map.mpr ⟨expected, member, rfl⟩))
  obtain ⟨shadow, shadowMember, shadowKey, earlier⟩ := ready lease live
  have same := List.inj_on_of_nodup_map unique shadowMember member (shadowKey.trans equal)
  subst shadow
  exact List.any_eq_true.mpr ⟨lease, live, by simp [equal.trans facts.1, earlier.trans facts.2]⟩

/-- More-ready actual leases admit the same instruction, without resetting global history. -/
theorem step_more_ready {timing : SysParams} {env : String → Nat}
    {actual reference referenceNext : Ledger} {op : SysOp}
    (keys : (actual.live.map Lease.key).Perm (reference.live.map Lease.key))
    (unique : (reference.live.map Lease.key).Nodup)
    (ready : ∀ lease ∈ actual.live, ∃ expected ∈ reference.live,
      expected.key = lease.key ∧ lease.busyUntil ≤ expected.busyUntil)
    (accepted : step timing env reference op = some referenceNext)
    (clock : actual.lastStart ≤ op.startAt.toNs env) :
    step timing env actual op = some (advance timing env actual op) := by
  have valid := step_valid accepted
  simp only [validStep, Bool.and_eq_true] at valid
  have actualValid : validStep timing env actual op = true := by
    simp only [validStep, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨valid.1.1.1.1.1, decide_eq_true clock⟩, valid.1.1.1.2⟩, ?_⟩, ?_⟩, valid.2⟩
    · apply List.all_eq_true.mpr
      intro key opened
      have absent := List.all_eq_true.mp valid.1.1.2 key opened
      suffices actual.live.any (fun lease ↦ lease.key == key) = false by simp [this]
      apply Bool.eq_false_iff.mpr
      intro found
      obtain ⟨lease, member, equal⟩ := List.any_eq_true.mp found
      have live := keys.mem_iff.mp (List.mem_map.mpr ⟨lease, member, by simpa using! equal⟩)
      obtain ⟨shadow, shadowMember, shadowKey⟩ := List.mem_map.mp live
      have foundRef : reference.live.any (fun lease ↦ lease.key == key) = true :=
        List.any_eq_true.mpr ⟨shadow, shadowMember, by simp [shadowKey]⟩
      simp [foundRef] at absent
    · apply List.all_eq_true.mpr
      intro key member
      exact available_more_ready keys unique ready (List.all_eq_true.mp valid.1.2 key member)
  simp [step, actualValid]

theorem advance_more_ready {timing : SysParams} {env : String → Nat}
    {actual reference : Ledger} (op : SysOp)
    (keys : (actual.live.map Lease.key).Perm (reference.live.map Lease.key))
    (ready : ∀ lease ∈ actual.live, ∃ expected ∈ reference.live,
      expected.key = lease.key ∧ lease.busyUntil ≤ expected.busyUntil) :
    ((advance timing env actual op).live.map Lease.key).Perm
      ((advance timing env reference op).live.map Lease.key) ∧
    (∀ lease ∈ (advance timing env actual op).live,
      ∃ expected ∈ (advance timing env reference op).live,
        expected.key = lease.key ∧ lease.busyUntil ≤ expected.busyUntil) := by
  refine ⟨?_, ?_⟩
  · rw [advance_live_keys, advance_live_keys]
    exact (keys.filter _).append_right _
  · intro lease member
    rcases List.mem_append.mp member with kept | opened
    · obtain ⟨old, oldMember, equal⟩ := List.mem_map.mp kept
      obtain ⟨live, notReleased⟩ := List.mem_filter.mp oldMember
      obtain ⟨shadow, shadowMember, key, earlier⟩ := ready old live
      let updated := CallInternalSnapshot.refresh timing env op shadow
      refine ⟨updated, List.mem_append_left _ (List.mem_map.mpr
        ⟨shadow, List.mem_filter.mpr ⟨shadowMember, by simpa [key] using! notReleased⟩, rfl⟩),
        ?_, ?_⟩
      · subst lease
        simp [updated, CallInternalSnapshot.refresh, apply_ite, key]
      · subst lease
        simp only [updated, CallInternalSnapshot.refresh, key]
        split <;> simp_all
    · exact ⟨lease, List.mem_append_right _ opened, rfl, Nat.le_refl _⟩

/-- A caller step cannot change even the actual borrowed filter of an active gadget. -/
theorem untouched_filter {timing : SysParams} {env : String → Nat}
    (state : Ledger) (op : SysOp) (borrowed : List Key)
    (disjoint : List.Disjoint borrowed (LifetimeFrame.touched env op)) :
    (advance timing env state op).live.filter (fun lease ↦ borrowed.contains lease.key) =
      state.live.filter (fun lease ↦ borrowed.contains lease.key) := by
  have openedEmpty : ((LifetimeFrame.opened env op).map (fun key ↦
      (⟨key, op.startAt.toNs env + opHoldNsAt timing env op.kind⟩ : Lease))).filter
      (fun lease ↦ borrowed.contains lease.key) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro lease member matched
    obtain ⟨key, opened, equal⟩ := List.mem_map.mp member
    subst lease
    exact disjoint (List.contains_iff_mem.mp matched)
      (List.mem_append_left _ (List.mem_append_left _ opened))
  change (((state.live.filter (fun lease ↦ !(releasedKeys env op).contains lease.key)).map
    (CallInternalSnapshot.refresh timing env op)) ++ _).filter _ = _
  unfold LifetimeFrame.opened at openedEmpty
  rw [List.filter_append, openedEmpty, List.append_nil,
    CallInternalSnapshot.filter_refresh]
  have kept : (state.live.filter (fun lease ↦ !(releasedKeys env op).contains lease.key)).filter
      (fun lease ↦ borrowed.contains lease.key) =
      state.live.filter (fun lease ↦ borrowed.contains lease.key) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro lease member
    by_cases used : lease.key ∈ borrowed
    · have absent : lease.key ∉ releasedKeys env op := by
        intro released
        exact disjoint used (List.mem_append_right _ released)
      simp [used, absent]
    · simp [used]
  rw [kept]
  apply CallInternalSnapshot.refresh_unchanged
  intro lease member used
  exact disjoint (List.contains_iff_mem.mp (List.mem_filter.mp member).2)
    (List.mem_append_left _ (List.mem_append_right _ used))

/-- All private physical leases are excluded by canonical caller admission. -/
theorem private_untouched {timing : SysParams} {env : String → Nat}
    {before after : CallMemory.State} {physical : Ledger} {op : SysOp}
    (snapshot : ReadySnapshot before physical)
    (covered : ∀ callee ∈ snapshot.locals, CoversPrivate callee)
    (accepted : CallMemory.step timing env before (.primitive op) = some after) :
    ∀ key ∈ LifetimeFrame.touched env op, key ∉ (owned snapshot.locals).map Lease.key := by
  have disjoint := unprotected_disjoint (primitive_unprotected accepted).1
  intro key touched member
  obtain ⟨lease, member, equal⟩ := List.mem_map.mp member
  obtain ⟨callee, member, owned⟩ := List.mem_flatMap.mp member
  have frame : callee.frame ∈ before.frames := by
    rw [snapshot.frames]
    exact List.mem_map.mpr ⟨callee, member, rfl⟩
  exact disjoint callee.frame frame touched
    (List.mem_append_right _ (covered callee member (List.mem_map.mpr ⟨lease, owned, equal⟩)))

/-- Construct caller execution and its coherent successor, preserving the physical peak history. -/
theorem step_preserves {timing : SysParams} {env : String → Nat}
    {before after : CallMemory.State} {physical : Ledger} {op : SysOp}
    (snapshot : ReadySnapshot before physical) (coherent : Coherent snapshot)
    (separated : Separated before) (locked : CallBorrowedLocks.Locked before)
    (accepted : CallMemory.step timing env before (.primitive op) = some after)
    (clock : physical.lastStart ≤ op.startAt.toNs env) :
    ∃ result : ReadySnapshot after (advance timing env physical op),
      step timing env physical op = some (advance timing env physical op) ∧
      result.locals = snapshot.locals ∧ Coherent result ∧
      Separated after ∧ CallBorrowedLocks.Locked after ∧
      (advance timing env physical op).peak ≤ max physical.peak (CallMemory.demand after) := by
  obtain ⟨untouched, localRun, frames⟩ := primitive_unprotected accepted
  let actual : Ledger := ⟨snapshot.outside, snapshot.outside.length, physical.lastStart⟩
  have actualRun := step_more_ready (actual := actual) snapshot.outsideKeys
    separated.outsideUnique snapshot.outsideReady localRun clock
  have placed := LifetimeInterleaving.step_in_partition actualRun
    (private_untouched snapshot (fun callee member ↦ (coherent callee member).2) accepted)
    (snapshot.ownership.trans List.perm_append_comm) clock
  have nextReady := advance_more_ready (timing := timing) (env := env) op (actual := actual)
    snapshot.outsideKeys snapshot.outsideReady
  rw [← step_eq_advance localRun] at nextReady
  let result : ReadySnapshot after (advance timing env physical op) :=
    ⟨snapshot.locals, frames.trans snapshot.frames, (advance timing env actual op).live,
      nextReady.1, nextReady.2, placed.2.trans List.perm_append_comm⟩
  refine ⟨result, placed.1, rfl, ?_, step_separated separated accepted,
    CallBorrowedLocks.step_locked locked accepted, ?_⟩
  · intro callee member
    obtain ⟨agreement, covered⟩ := coherent callee member
    refine ⟨?_, covered⟩
    have frame : callee.frame ∈ before.frames := by
      rw [snapshot.frames]
      exact List.mem_map.mpr ⟨callee, member, rfl⟩
    have disjoint : List.Disjoint callee.summary.borrowed (LifetimeFrame.touched env op) := by
      intro key borrowed touched
      exact unprotected_disjoint untouched callee.frame frame touched
        (List.mem_append_left _ borrowed)
    change ((advance timing env actual op).live.filter
      (fun lease ↦ callee.summary.borrowed.contains lease.key)).Perm _
    rw [untouched_filter actual op callee.summary.borrowed disjoint]
    exact agreement
  · exact max_le_max_left physical.peak result.toSnapshot.live_bound

/-- An arbitrary admitted caller segment needs no intermediate physical snapshot witnesses. -/
theorem run_preserves {timing : SysParams} {env : String → Nat}
    {before after : CallMemory.State} {physical : Ledger} {ops : List SysOp}
    (snapshot : ReadySnapshot before physical) (coherent : Coherent snapshot)
    (separated : Separated before) (locked : CallBorrowedLocks.Locked before)
    (accepted : CallMemory.run timing env (ops.map CallMemory.Event.primitive) before = some after)
    (clock : LifetimeInterleaving.chronological env ops physical.lastStart) :
    ∃ finalState : Ledger, ∃ result : ReadySnapshot after finalState,
      run timing env ops physical = some finalState ∧ result.locals = snapshot.locals ∧
      Coherent result ∧ Separated after ∧ CallBorrowedLocks.Locked after ∧
      finalState.peak ≤ max physical.peak after.peak := by
  induction ops generalizing before physical with
  | nil =>
    cases Option.some.inj accepted
    exact ⟨physical, snapshot, rfl, rfl, coherent, separated, locked, Nat.le_max_left _ _⟩
  | cons op ops ih =>
    obtain ⟨next, first, tail⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨middle, ran, locals, coherentNext, separatedNext, lockedNext, boundNext⟩ :=
      step_preserves snapshot coherent separated locked first clock.1
    obtain ⟨finalState, result, ranTail, localsTail, coherentFinal, separatedFinal,
      lockedFinal, boundFinal⟩ := ih middle coherentNext separatedNext lockedNext tail clock.2
    refine ⟨finalState, result, ?_, localsTail.trans locals, coherentFinal, separatedFinal,
      lockedFinal, ?_⟩
    · simp only [run, ran, Option.bind_some]
      exact ranTail
    · have demandBound := (CallMemory.step_demand_bound first).trans
        (CallMemory.run_peak_mono tail)
      exact boundFinal.trans (max_le (boundNext.trans (max_le_max_left _ demandBound))
        (Nat.le_max_right _ _))

#verify_clean run_preserves
#verify_clean private_untouched
#verify_clean step_preserves
#verify_clean available_more_ready
#verify_clean step_more_ready
#verify_clean advance_more_ready
#verify_clean untouched_filter
end FormalRV.QParamSpecSys.CallCallerSnapshot
