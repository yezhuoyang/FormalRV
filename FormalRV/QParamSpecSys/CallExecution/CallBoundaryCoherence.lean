import FormalRV.QParamSpecSys.CallExecution.CallInternalSnapshot

/-!
# Coherence of active gadget views at call boundaries

This module proves that opaque entry and return preserve the actual views of every active gadget.
`Coherent` states the invariant, `enter_coherent` and `enter_preserves` cover entry, and
`returned_filter_empty` and `leave_coherent` cover return.
-/
namespace FormalRV.QParamSpecSys.CallBoundaryCoherence
open FormalRV.System.SysProg Lifetimes CallMemoryRefinement CallMemoryReturn
open CallBorrowedView CallMemorySeparation
set_option autoImplicit false

def Coherent {reserved : CallMemory.State} {physical : Ledger}
    (snapshot : ReadySnapshot reserved physical) : Prop :=
  ∀ callee ∈ snapshot.locals, Agrees snapshot.outside callee ∧ CoversPrivate callee

/-- Entry keeps every old actual view and adds one empty, agreeing private frame. -/
theorem enter_coherent {timing : SysParams} {env : String → Nat}
    {before after : CallMemory.State} {physical : Ledger}
    (snapshot : ReadySnapshot before physical) (coherent : Coherent snapshot)
    (callee : LocalSnapshot) (empty : privateLeases callee = [])
    (agreement : Agrees snapshot.outside callee)
    (unique : (before.outside.live.map Lease.key).Nodup)
    (accepted : CallMemory.step timing env before (.enter callee.id callee.summary) = some after) :
    Coherent (CallEntryReadiness.enter snapshot callee empty unique accepted) := by
  intro other member
  change other ∈ snapshot.locals ++ [callee] at member
  rcases List.mem_append.mp member with old | added
  · exact coherent other old
  · have equal : other = callee := by simpa using! added
    subst other
    refine ⟨agreement, ?_⟩
    change (privateLeases callee).map Lease.key ⊆ callee.summary.privateKeys
    simp [empty]

/-- Construct the new actual borrowed view from accepted entry, retaining all older views. -/
theorem enter_preserves {timing : SysParams} {env : String → Nat}
    {before after : CallMemory.State} {physical : Ledger} {id : Nat}
    {summary : CallMemory.Summary}
    (snapshot : ReadySnapshot before physical) (coherent : Coherent snapshot)
    (separated : Separated before) (locked : CallBorrowedLocks.Locked before)
    (accepted : CallMemory.step timing env before (.enter id summary) = some after) :
    ∃ callee : LocalSnapshot, ∃ result : ReadySnapshot after physical,
      callee.frame = (id, summary) ∧ result.locals = snapshot.locals ++ [callee] ∧
      result.outside = snapshot.outside ∧ Coherent result ∧
      callee.localState.live =
        snapshot.outside.filter (fun lease ↦ summary.borrowed.contains lease.key) ∧
      callee.localState.lastStart = physical.lastStart ∧ privateLeases callee = [] ∧
      (∀ lease ∈ callee.localState.live, lease.busyUntil ≤ summary.start) ∧
      Separated after ∧ CallBorrowedLocks.Locked after := by
  obtain ⟨callee, frame, live, clock, agreement, _, empty, ready⟩ :=
    entry_view snapshot separated accepted
  have localAccepted :
      CallMemory.step timing env before (.enter callee.id callee.summary) = some after := by
    have idEq := congrArg Prod.fst frame
    have summaryEq := congrArg Prod.snd frame
    change callee.id = id at idEq
    change callee.summary = summary at summaryEq
    rw [idEq, summaryEq]
    exact accepted
  let result := CallEntryReadiness.enter snapshot callee empty separated.outsideUnique localAccepted
  refine ⟨callee, result, frame, rfl, rfl, ?_, live, clock, empty, ready, ?_, ?_⟩
  · exact enter_coherent snapshot coherent callee empty agreement separated.outsideUnique
      localAccepted
  · exact step_separated separated accepted
  · exact CallBorrowedLocks.step_locked locked accepted

/-- A returning private output cannot change another active gadget's borrowed filter. -/
theorem returned_filter_empty {reserved : CallMemory.State} {physical : Ledger}
    (snapshot : ReadySnapshot reserved physical) (separated : Separated reserved)
    {front rest : List LocalSnapshot} {callee : LocalSnapshot}
    (decomposition : snapshot.locals = front ++ callee :: rest)
    {other : LocalSnapshot} (member : other ∈ front ++ rest) :
    callee.summary.outputs.filter (fun lease ↦ other.summary.borrowed.contains lease.key) = [] := by
  have calleeMember : callee ∈ snapshot.locals := by simp [decomposition]
  have otherMember : other ∈ snapshot.locals := by
    rw [decomposition]
    rcases List.mem_append.mp member with left | right
    · exact List.mem_append_left _ left
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ right)
  have calleeFrame : callee.frame ∈ reserved.frames := by
    rw [snapshot.frames]
    exact List.mem_map.mpr ⟨callee, calleeMember, rfl⟩
  have otherFrame : other.frame ∈ reserved.frames := by
    rw [snapshot.frames]
    exact List.mem_map.mpr ⟨other, otherMember, rfl⟩
  have unique : ((front ++ callee :: rest).map LocalSnapshot.id).Nodup := by
    simpa only [snapshot.frames, decomposition, List.map_map, LocalSnapshot.frame,
      Function.comp_def] using! separated.ids
  have different := other_ids unique other member
  have disjoint := separated.footprints other.frame otherFrame callee.frame calleeFrame different
  have outputs := (valid_output_keys (separated.valid callee.frame calleeFrame)).2
  apply List.filter_eq_nil_iff.mpr
  intro lease output borrowed
  exact disjoint (List.mem_append_left _ (List.contains_iff_mem.mp borrowed))
    (List.mem_append_right _ (outputs (List.mem_map.mpr ⟨lease, output, rfl⟩)))

/-- Return may remove any active frame; the remaining actual borrowed views remain coherent. -/
theorem leave_coherent {timing : SysParams} {env : String → Nat}
    {before after : CallMemory.State} {physical : Ledger}
    (snapshot : ReadySnapshot before physical) (coherent : Coherent snapshot)
    (separated : Separated before) {front rest : List LocalSnapshot} {callee : LocalSnapshot}
    (decomposition : snapshot.locals = front ++ callee :: rest) (finished : Finished callee)
    (accepted : CallMemory.step timing env before (.leave callee.id callee.summary) = some after) :
    Coherent (snapshot.leave decomposition separated.ids finished accepted) := by
  intro other member
  change other ∈ front ++ rest at member
  have old : other ∈ snapshot.locals := by
    rw [decomposition]
    rcases List.mem_append.mp member with left | right
    · exact List.mem_append_left _ left
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ right)
  obtain ⟨agreement, covered⟩ := coherent other old
  refine ⟨?_, covered⟩
  change ((snapshot.outside ++ callee.summary.outputs).filter
    (fun lease ↦ other.summary.borrowed.contains lease.key)).Perm _
  rw [List.filter_append, returned_filter_empty snapshot separated decomposition member,
    List.append_nil]
  exact agreement

#verify_clean enter_coherent
#verify_clean enter_preserves
#verify_clean returned_filter_empty
#verify_clean leave_coherent
end FormalRV.QParamSpecSys.CallBoundaryCoherence
