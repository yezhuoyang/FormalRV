import FormalRV.QParamSpecSys.CallLeases.CallMemorySeparation

/-!
# Callee partitions from the shared borrowed view

This module recovers an actual callee partition from the shared borrowed view and the private frames.
`Agrees`, `CoversPrivate` and `foreign` describe a callee's view; `physical_partition` and
`foreign_separate` split the physical ledger, `internal_step`, `run_live_origin`,
`private_prefix_covered`, `rebase_covered` and `local_prefix_covered` follow it through the callee, and
`entry_view_exact` and `entry_view` give the view at entry.
-/
namespace FormalRV.QParamSpecSys.CallBorrowedView
open FormalRV.System.SysProg Lifetimes CallLifetimeContract CallMemoryRefinement
open CallMemoryReturn CallMemorySeparation
set_option autoImplicit false

/-- The shared borrowed view records actual leases, including actual readiness times. -/
def Agrees (outside : List Lease) (callee : LocalSnapshot) : Prop :=
  (outside.filter (fun lease ↦ callee.summary.borrowed.contains lease.key)).Perm
    (callee.localState.live.filter (fun lease ↦ callee.summary.borrowed.contains lease.key))

def CoversPrivate (callee : LocalSnapshot) : Prop :=
  (privateLeases callee).map Lease.key ⊆ callee.summary.privateKeys

def foreign (outside : List Lease) (callee : LocalSnapshot) (others : List LocalSnapshot) :
    List Lease :=
  outside.filter (fun lease ↦ !callee.summary.borrowed.contains lease.key) ++ owned others

/-- Reconstruct a partition of the physical ledger; borrowed identities are counted once. -/
theorem physical_partition {reserved : CallMemory.State} {physical : Ledger}
    (snapshot : ReadySnapshot reserved physical) {front rest : List LocalSnapshot}
    {callee : LocalSnapshot} (decomposition : snapshot.locals = front ++ callee :: rest)
    (agreement : Agrees snapshot.outside callee) :
    physical.live.Perm
      (foreign snapshot.outside callee (front ++ rest) ++ callee.localState.live) := by
  have outsideSplit := (List.filter_append_perm
    (fun lease : Lease ↦ callee.summary.borrowed.contains lease.key) snapshot.outside).symm
  have localSplit := List.filter_append_perm
    (fun lease : Lease ↦ callee.summary.borrowed.contains lease.key) callee.localState.live
  have base := snapshot.ownership
  rw [decomposition] at base
  have split := base.trans (outsideSplit.append_right (owned (front ++ callee :: rest)))
  have reorder :
      ((snapshot.outside.filter (fun lease ↦ callee.summary.borrowed.contains lease.key) ++
        snapshot.outside.filter (fun lease ↦ !callee.summary.borrowed.contains lease.key)) ++
        owned (front ++ callee :: rest)).Perm
      (foreign snapshot.outside callee (front ++ rest) ++
        (snapshot.outside.filter (fun lease ↦ callee.summary.borrowed.contains lease.key) ++
          privateLeases callee)) := by
    apply List.perm_iff_count.mpr
    intro lease
    simp only [foreign, owned, List.flatMap_append, List.flatMap_cons, List.count_append]
    omega
  apply (split.trans reorder).trans
  exact ((agreement.append_right (privateLeases callee)).trans localSplit).append_left _

theorem foreign_separate {reserved : CallMemory.State} {physical : Ledger}
    (snapshot : ReadySnapshot reserved physical) (separated : Separated reserved)
    {front rest : List LocalSnapshot} {callee : LocalSnapshot}
    (decomposition : snapshot.locals = front ++ callee :: rest)
    (covered : ∀ localState ∈ snapshot.locals, CoversPrivate localState) :
    List.Disjoint callee.summary.footprint
      ((foreign snapshot.outside callee (front ++ rest)).map Lease.key) := by
  have calleeMember : callee ∈ snapshot.locals := by simp [decomposition]
  have frameMember : callee.frame ∈ reserved.frames := by
    rw [snapshot.frames]
    exact List.mem_map.mpr ⟨callee, calleeMember, rfl⟩
  have localUnique : ((front ++ callee :: rest).map LocalSnapshot.id).Nodup := by
    simpa only [snapshot.frames, decomposition, List.map_map, LocalSnapshot.frame,
      Function.comp_def] using! separated.ids
  intro key inCallee inForeign
  obtain ⟨lease, leaseMember, equal⟩ := List.mem_map.mp inForeign
  rcases List.mem_append.mp leaseMember with outside | inside
  · obtain ⟨member, notBorrowed⟩ := List.mem_filter.mp outside
    rcases List.mem_append.mp inCallee with borrowed | priv
    · simp [equal, borrowed] at notBorrowed
    · exact separated.privateOutside callee.frame frameMember priv
        (snapshot.outsideKeys.mem_iff.mp (List.mem_map.mpr ⟨lease, member, equal⟩))
  · obtain ⟨other, member, live⟩ := List.mem_flatMap.mp inside
    have otherMember : other ∈ snapshot.locals := by
      rw [decomposition]
      rcases List.mem_append.mp member with left | right
      · exact List.mem_append_left _ left
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ right)
    have otherFrame : other.frame ∈ reserved.frames := by
      rw [snapshot.frames]
      exact List.mem_map.mpr ⟨other, otherMember, rfl⟩
    have different := CallMemoryReturn.other_ids localUnique other member
    exact separated.footprints other.frame otherFrame callee.frame frameMember different
      (List.mem_append_right _ (covered other otherMember (List.mem_map.mpr ⟨lease, live, equal⟩)))
      inCallee

/-- Construct a real global internal step from local execution and admitted opaque separation. -/
theorem internal_step {timing : SysParams} {env : String → Nat}
    {reserved : CallMemory.State} {physical : Ledger}
    (snapshot : ReadySnapshot reserved physical) (separated : Separated reserved)
    {front rest : List LocalSnapshot} {callee : LocalSnapshot}
    (decomposition : snapshot.locals = front ++ callee :: rest)
    (agreement : Agrees snapshot.outside callee)
    (covered : ∀ localState ∈ snapshot.locals, CoversPrivate localState)
    {op : SysOp} {next : Ledger}
    (localRun : Lifetimes.step timing env callee.localState op = some next)
    (inside : LifetimeFrame.touched env op ⊆ callee.summary.footprint)
    (clock : physical.lastStart ≤ op.startAt.toNs env) :
    Lifetimes.step timing env physical op = some (Lifetimes.advance timing env physical op) ∧
      (Lifetimes.advance timing env physical op).live.Perm
        (foreign snapshot.outside callee (front ++ rest) ++ next.live) := by
  apply LifetimeInterleaving.step_in_partition localRun
    (same := physical_partition snapshot decomposition agreement) (clock := clock)
  intro key touched
  exact foreign_separate snapshot separated decomposition covered (inside touched)

/-- A live identity originates in the incoming ledger or an explicit allocation in this trace. -/
theorem run_live_origin {timing : SysParams} {env : String → Nat}
    {before after : Ledger} {ops : List SysOp}
    (ran : Lifetimes.run timing env ops before = some after) :
    after.live.map Lease.key ⊆
      before.live.map Lease.key ++ ops.flatMap (LifetimeFrame.opened env) := by
  induction ops generalizing before with
  | nil => cases Option.some.inj ran; simp
  | cons op ops ih =>
    obtain ⟨next, first, tail⟩ := Option.bind_eq_some_iff.mp ran
    intro key member
    rcases List.mem_append.mp (ih tail member) with incoming | later
    · rw [Lifetimes.step_eq_advance first, advance_live_keys] at incoming
      rcases List.mem_append.mp incoming with old | opened
      · exact List.mem_append_left _ (List.mem_filter.mp old).1
      · exact List.mem_append_right _ (List.mem_append_left _ opened)
    · exact List.mem_append_right _ (List.mem_append_right _ later)

theorem private_prefix_covered {timing : SysParams} {env : String → Nat}
    {ops front rest : List SysOp} {middle : Ledger}
    (partition : ordered env ops = front ++ rest)
    (ran : Lifetimes.run timing env front (initial (SourceServices.localInputs env ops)) =
      some middle) :
    (retained (SourceServices.localInputs env ops) middle).map Lease.key ⊆
      (ops.flatMap (LifetimeFrame.opened env)).eraseDups := by
  intro key member
  obtain ⟨lease, member, equal⟩ := List.mem_map.mp member
  obtain ⟨live, notInput⟩ := List.mem_filter.mp member
  have origin := run_live_origin ran (List.mem_map.mpr ⟨lease, live, equal⟩)
  rcases List.mem_append.mp origin with input | opened
  · have member : key ∈ SourceServices.localInputs env ops := by
      simpa [initial, List.map_map, Function.comp_def] using! input
    simp [equal, member] at notInput
  · obtain ⟨op, inFront, opened⟩ := List.mem_flatMap.mp opened
    have inOrdered : op ∈ ordered env ops := partition ▸ List.mem_append_left rest inFront
    have inOps := (ordered_perm env ops).mem_iff.mp inOrdered
    simpa using! List.mem_flatMap.mpr ⟨op, inOps, opened⟩

theorem rebase_covered (reference : LocalSnapshot) (actual : Ledger)
    (keys : (actual.live.map Lease.key).Perm (reference.localState.live.map Lease.key))
    (privateEq : retained reference.summary.borrowed actual =
      retained reference.summary.borrowed reference.localState)
    (covered : CoversPrivate reference) :
    CoversPrivate (CallLeaseRefinement.rebase reference actual keys privateEq) := by
  change (retained reference.summary.borrowed actual).map Lease.key ⊆ _
  rw [privateEq]
  exact covered

theorem local_prefix_covered {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat} {ops : List SysOp}
    {actions : List CallMemory.Action} (id : Nat)
    (storage : CallLifetimeContract.Certificate timing env fields name start finish ops)
    (memory : CallMemory.Certificate timing env actions (SourceServices.localInputs env ops))
    (physicalBound : storage.ledger.peak ≤ memory.final.peak)
    {front rest : List SysOp} {middle : Ledger}
    (partition : ordered env ops = front ++ rest)
    (ran : Lifetimes.run timing env front (initial (SourceServices.localInputs env ops)) =
      some middle) :
    CoversPrivate (of_local_prefix id storage memory physicalBound partition ran) :=
  private_prefix_covered partition ran

theorem selected_keys {outside : List Lease} {inputs : List Key}
    (unique : (outside.map Lease.key).Nodup) (inputUnique : inputs.Nodup)
    (present : inputs ⊆ outside.map Lease.key) :
    ((outside.filter (fun lease ↦ inputs.contains lease.key)).map Lease.key).Perm inputs := by
  have same : ((outside.map Lease.key).filter inputs.contains).Perm inputs := by
    apply (List.perm_ext_iff_of_nodup (unique.filter _) inputUnique).mpr
    intro key
    simp only [List.mem_filter, List.contains_iff_mem]
    exact ⟨And.right, fun member ↦ ⟨present member, member⟩⟩
  simpa only [List.filter_map] using! same

/-- Expose the canonical entry view together with its exact initial local qubit count. -/
theorem entry_view_exact {timing : SysParams} {env : String → Nat}
    {before after : CallMemory.State} {physical : Ledger} {id : Nat} {summary : CallMemory.Summary}
    (snapshot : ReadySnapshot before physical) (separated : Separated before)
    (accepted : CallMemory.step timing env before (.enter id summary) = some after) :
    ∃ callee : LocalSnapshot, callee.frame = (id, summary) ∧
      callee.localState.live =
        snapshot.outside.filter (fun lease ↦ summary.borrowed.contains lease.key) ∧
      callee.localState.lastStart = physical.lastStart ∧
      Agrees snapshot.outside callee ∧ CoversPrivate callee ∧
      privateLeases callee = [] ∧
      (∀ lease ∈ callee.localState.live, lease.busyUntil ≤ summary.start) ∧
      callee.localState.peak = summary.borrowed.length ∧
      callee.localState.live.length = summary.borrowed.length ∧
      (callee.localState.live.map Lease.key).Perm summary.borrowed := by
  have valid := (enter_conditions accepted).1
  simp only [CallMemory.Summary.valid, Bool.and_eq_true] at valid
  have inputUnique : summary.borrowed.Nodup := of_decide_eq_true valid.1.1.1.1.1.2
  have outsideUnique := snapshot.outsideKeys.nodup_iff.mpr separated.outsideUnique
  have present : summary.borrowed ⊆ snapshot.outside.map Lease.key := by
    intro key member
    obtain ⟨lease, live, ready⟩ := List.any_eq_true.mp
      (CallEntryReadiness.entry_borrowed_ready accepted key member)
    have equal : lease.key = key := by
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ready
      exact ready.1
    exact snapshot.outsideKeys.mem_iff.mpr (List.mem_map.mpr ⟨lease, live, equal⟩)
  let view := snapshot.outside.filter (fun lease ↦ summary.borrowed.contains lease.key)
  let actual : Ledger := ⟨view, summary.borrowed.length, physical.lastStart⟩
  have keys := selected_keys outsideUnique inputUnique present
  have empty : retained summary.borrowed actual = [] :=
    LifetimeLeaseRefinement.initial_private_from_keys keys
  let reference := CallEntryReadiness.initialSnapshot id summary inputUnique
  have referenceKeys : (reference.localState.live.map Lease.key) = summary.borrowed := by
    simp [reference, CallEntryReadiness.initialSnapshot, initial, List.map_map, Function.comp_def]
  have sameKeys : (actual.live.map Lease.key).Perm (reference.localState.live.map Lease.key) := by
    rw [referenceKeys]
    exact keys
  have privateEq : retained summary.borrowed actual =
      retained summary.borrowed reference.localState :=
    empty.trans (CallEntryReadiness.initial_private_empty summary.borrowed).symm
  let callee := CallLeaseRefinement.rebase reference actual sameKeys privateEq
  refine ⟨callee, rfl, rfl, rfl, ?_, ?_, empty, ?_, rfl, ?_, keys⟩
  · change view.Perm (view.filter (fun lease ↦ summary.borrowed.contains lease.key))
    simp [view, List.filter_filter]
  · change (retained summary.borrowed actual).map Lease.key ⊆ summary.privateKeys
    simp [empty]
  · intro lease member
    obtain ⟨outsideMember, borrowed⟩ := List.mem_filter.mp member
    obtain ⟨expected, expectedMember, key, ready⟩ := snapshot.outsideReady lease outsideMember
    have borrowedMember : expected.key ∈ summary.borrowed := by
      simpa [key] using! borrowed
    have expectedReady := CallEntryReadiness.available_member_ready separated.outsideUnique
      expectedMember (CallEntryReadiness.entry_borrowed_ready accepted expected.key borrowedMember)
    exact ready.trans expectedReady
  · simpa only [List.length_map] using! keys.length_eq

/-- Entry supplies the actual borrowed view; no zero-readiness or allocation-order assumption. -/
theorem entry_view {timing : SysParams} {env : String → Nat}
    {before after : CallMemory.State} {physical : Ledger} {id : Nat} {summary : CallMemory.Summary}
    (snapshot : ReadySnapshot before physical) (separated : Separated before)
    (accepted : CallMemory.step timing env before (.enter id summary) = some after) :
    ∃ callee : LocalSnapshot, callee.frame = (id, summary) ∧
      callee.localState.live =
        snapshot.outside.filter (fun lease ↦ summary.borrowed.contains lease.key) ∧
      callee.localState.lastStart = physical.lastStart ∧
      Agrees snapshot.outside callee ∧ CoversPrivate callee ∧
      privateLeases callee = [] ∧
      (∀ lease ∈ callee.localState.live, lease.busyUntil ≤ summary.start) := by
  obtain ⟨callee, frame, live, clock, agreement, covered, empty, ready, _, _⟩ :=
    entry_view_exact snapshot separated accepted
  exact ⟨callee, frame, live, clock, agreement, covered, empty, ready⟩

#verify_clean local_prefix_covered
#verify_clean selected_keys
#verify_clean entry_view
#verify_clean entry_view_exact
#verify_clean physical_partition
#verify_clean foreign_separate
#verify_clean internal_step
#verify_clean run_live_origin
#verify_clean private_prefix_covered
#verify_clean rebase_covered
end FormalRV.QParamSpecSys.CallBorrowedView
