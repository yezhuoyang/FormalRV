import FormalRV.QParamSpecSys.CallExecution.CallBorrowedLocks

/-!
# Physical and caller snapshots through a callee instruction

This module preserves the physical and caller snapshot through a callee's internal instruction.
`refresh` and `update` rebuild a lease and a snapshot after one operation; `borrowed_not_opened`,
`borrowed_step`, `agrees_after`, `foreign_outside_unchanged`, `reassemble`, `other_agrees`,
`all_agree_after`, `step_covered` and `source_step_obligations` are the step lemmas, and `step_preserves`
is the main result.
-/
namespace FormalRV.QParamSpecSys.CallInternalSnapshot
open FormalRV.System.SysProg Lifetimes CallMemoryRefinement CallMemoryReturn
open CallMemorySeparation CallBorrowedView CallBorrowedLocks
set_option autoImplicit false

def refresh (timing : SysParams) (env : String → Nat) (op : SysOp) (lease : Lease) : Lease :=
  if (usedKeys env op).contains lease.key then
    {lease with busyUntil := op.startAt.toNs env + opHoldNsAt timing env op.kind} else lease

theorem refresh_key (timing : SysParams) (env : String → Nat) (op : SysOp) (lease : Lease) :
    (refresh timing env op lease).key = lease.key := by simp [refresh, apply_ite]

theorem filter_refresh (timing : SysParams) (env : String → Nat) (op : SysOp)
    (outside : List Lease) (test : Key → Bool) :
    (outside.map (refresh timing env op)).filter (fun lease ↦ test lease.key) =
      (outside.filter (fun lease ↦ test lease.key)).map (refresh timing env op) := by
  simp only [List.filter_map, Function.comp_def, refresh_key]

theorem refresh_unchanged {timing : SysParams} {env : String → Nat} {op : SysOp}
    {leases : List Lease} (untouched : ∀ lease ∈ leases, lease.key ∉ usedKeys env op) :
    leases.map (refresh timing env op) = leases := by
  induction leases with
  | nil => rfl
  | cons lease rest ih =>
    have absent := untouched lease (by simp)
    have tail := ih (fun other member ↦ untouched other (by simp [member]))
    simp [refresh, absent, tail]

theorem borrowed_not_opened {timing : SysParams} {env : String → Nat}
    {callee : LocalSnapshot} {op : SysOp} {next : Ledger}
    (ran : Lifetimes.step timing env callee.localState op = some next) :
    List.Disjoint callee.summary.borrowed (LifetimeFrame.opened env op) := by
  have valid := Lifetimes.step_valid ran
  simp only [validStep, Bool.and_eq_true] at valid
  intro key borrowed opened
  have absent := List.all_eq_true.mp valid.1.1.2 key opened
  obtain ⟨lease, member, equal⟩ := List.mem_map.mp (callee.borrowedPresent borrowed)
  have found : callee.localState.live.any (fun lease ↦ lease.key == key) = true :=
    List.any_eq_true.mpr ⟨lease, member, by simp [equal]⟩
  simp [found] at absent

theorem borrowed_step {timing : SysParams} {env : String → Nat}
    {callee : LocalSnapshot} {op : SysOp} {next : Ledger}
    (ran : Lifetimes.step timing env callee.localState op = some next)
    (noRelease : List.Disjoint callee.summary.borrowed (releasedKeys env op)) :
    next.live.filter (fun lease ↦ callee.summary.borrowed.contains lease.key) =
      (callee.localState.live.filter (fun lease ↦ callee.summary.borrowed.contains lease.key)).map
        (refresh timing env op) := by
  have noOpen := borrowed_not_opened ran
  have openedEmpty :
      (((LifetimeFrame.opened env op).map (fun key ↦
        (⟨key, op.startAt.toNs env + opHoldNsAt timing env op.kind⟩ : Lease))).filter
          (fun lease ↦ callee.summary.borrowed.contains lease.key)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro lease member
    obtain ⟨key, opened, equal⟩ := List.mem_map.mp member
    subst lease
    have absent : key ∉ callee.summary.borrowed := fun borrowed ↦ noOpen borrowed opened
    simp [absent]
  have kept :
      (callee.localState.live.filter (fun lease ↦ !(releasedKeys env op).contains lease.key)).filter
          (fun lease ↦ callee.summary.borrowed.contains lease.key) =
        callee.localState.live.filter (fun lease ↦ callee.summary.borrowed.contains lease.key) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro lease member
    by_cases borrowed : lease.key ∈ callee.summary.borrowed
    · have notReleased : lease.key ∉ releasedKeys env op := noRelease borrowed
      simp [borrowed, notReleased]
    · simp [borrowed]
  rw [Lifetimes.step_eq_advance ran]
  change (((callee.localState.live.filter
      (fun lease ↦ !(releasedKeys env op).contains lease.key)).map (refresh timing env op)) ++
        (LifetimeFrame.opened env op).map (fun key ↦
          (⟨key, op.startAt.toNs env + opHoldNsAt timing env op.kind⟩ : Lease))).filter
      (fun lease ↦ callee.summary.borrowed.contains lease.key) = _
  rw [List.filter_append, openedEmpty, List.append_nil, filter_refresh, kept]

theorem agrees_after {timing : SysParams} {env : String → Nat}
    {callee next : LocalSnapshot} {op : SysOp} {outside : List Lease}
    (same : next.summary = callee.summary) (agreement : Agrees outside callee)
    (ran : Lifetimes.step timing env callee.localState op = some next.localState)
    (noRelease : List.Disjoint callee.summary.borrowed (releasedKeys env op)) :
    Agrees (outside.map (refresh timing env op)) next := by
  unfold Agrees
  rw [same, borrowed_step ran noRelease, filter_refresh]
  exact agreement.map _

theorem outside_used_borrowed {reserved : CallMemory.State} {physical : Ledger}
    (snapshot : ReadySnapshot reserved physical) (separated : Separated reserved)
    {callee : LocalSnapshot} (member : callee ∈ snapshot.locals)
    {env : String → Nat} {op : SysOp}
    (inside : LifetimeFrame.touched env op ⊆ callee.summary.footprint)
    {lease : Lease} (outside : lease ∈ snapshot.outside) (used : lease.key ∈ usedKeys env op) :
    lease.key ∈ callee.summary.borrowed := by
  have foot := inside (List.mem_append_left _ (List.mem_append_right _ used))
  rcases List.mem_append.mp foot with borrowed | priv
  · exact borrowed
  · have frame : callee.frame ∈ reserved.frames := by
      rw [snapshot.frames]
      exact List.mem_map.mpr ⟨callee, member, rfl⟩
    exact False.elim (separated.privateOutside callee.frame frame priv
      (snapshot.outsideKeys.mem_iff.mp (List.mem_map.mpr ⟨lease, outside, rfl⟩)))

theorem foreign_outside_unchanged {timing : SysParams} {env : String → Nat}
    {reserved : CallMemory.State} {physical : Ledger}
    (snapshot : ReadySnapshot reserved physical) (separated : Separated reserved)
    {callee : LocalSnapshot} (calleeMember : callee ∈ snapshot.locals) {op : SysOp}
    (inside : LifetimeFrame.touched env op ⊆ callee.summary.footprint) :
    (snapshot.outside.map (refresh timing env op)).filter
        (fun lease ↦ !callee.summary.borrowed.contains lease.key) =
      snapshot.outside.filter (fun lease ↦ !callee.summary.borrowed.contains lease.key) := by
  rw [filter_refresh timing env op snapshot.outside
    (fun key ↦ !callee.summary.borrowed.contains key)]
  apply refresh_unchanged
  intro lease member used
  obtain ⟨outside, notBorrowed⟩ := List.mem_filter.mp member
  have borrowed := outside_used_borrowed snapshot separated calleeMember inside outside used
  simp [borrowed] at notBorrowed

/-- Reassemble exact physical ownership after replacing the callee's private complement. -/
theorem reassemble {physical : Ledger} {outside changed : List Lease}
    {front rest : List LocalSnapshot} {callee next : LocalSnapshot}
    (same : next.summary = callee.summary)
    (partition : physical.live.Perm
      (foreign outside callee (front ++ rest) ++ next.localState.live))
    (agreement : Agrees changed next)
    (unchanged : changed.filter (fun lease ↦ !callee.summary.borrowed.contains lease.key) =
      outside.filter (fun lease ↦ !callee.summary.borrowed.contains lease.key)) :
    physical.live.Perm (changed ++ owned (front ++ next :: rest)) := by
  apply List.perm_iff_count.mpr
  intro lease
  have partCount := List.perm_iff_count.mp partition lease
  have localCount := List.perm_iff_count.mp
    (List.filter_append_perm (fun lease : Lease ↦ next.summary.borrowed.contains lease.key)
      next.localState.live) lease
  have outsideCount := List.perm_iff_count.mp
    (List.filter_append_perm (fun lease : Lease ↦ next.summary.borrowed.contains lease.key)
      changed) lease
  have agreementCount := List.perm_iff_count.mp agreement lease
  simp only [foreign, owned, List.flatMap_append, List.flatMap_cons, List.count_append,
    privateLeases, CallLifetimeContract.retained, same, unchanged] at *
  omega

/-- Update actual borrowed readiness while keeping opaque reservations and foreign frames. -/
def update {timing : SysParams} {env : String → Nat}
    {reserved : CallMemory.State} {physical : Ledger}
    (snapshot : ReadySnapshot reserved physical) (separated : Separated reserved)
    (locked : Locked reserved) {front rest : List LocalSnapshot} {callee next : LocalSnapshot}
    (decomposition : snapshot.locals = front ++ callee :: rest)
    (same : next.frame = callee.frame) (agreement : Agrees snapshot.outside callee)
    (covered : ∀ localState ∈ snapshot.locals, CoversPrivate localState)
    {op : SysOp} (localRun : Lifetimes.step timing env callee.localState op = some next.localState)
    (inside : LifetimeFrame.touched env op ⊆ callee.summary.footprint)
    (noRelease : List.Disjoint callee.summary.borrowed (releasedKeys env op))
    (window : op.startAt.toNs env + opHoldNsAt timing env op.kind ≤ callee.summary.finish)
    (clock : physical.lastStart ≤ op.startAt.toNs env) :
    ReadySnapshot reserved (Lifetimes.advance timing env physical op) := by
  have summaryEq : next.summary = callee.summary := congrArg Prod.snd same
  have calleeMember : callee ∈ snapshot.locals := by simp [decomposition]
  have placed := internal_step snapshot separated decomposition agreement covered
    localRun inside clock
  refine ⟨front ++ next :: rest, ?_, snapshot.outside.map (refresh timing env op), ?_, ?_, ?_⟩
  · simp [snapshot.frames, decomposition, List.map_append, same]
  · simpa only [List.map_map, Function.comp_def, refresh_key] using! snapshot.outsideKeys
  · intro actual member
    obtain ⟨old, oldMember, equal⟩ := List.mem_map.mp member
    subst actual
    by_cases used : old.key ∈ usedKeys env op
    · have borrowed := outside_used_borrowed snapshot separated calleeMember inside oldMember used
      have frameMember : callee.frame ∈ reserved.frames := by
        rw [snapshot.frames]
        exact List.mem_map.mpr ⟨callee, calleeMember, rfl⟩
      obtain ⟨expected, expectedMember, key, lockedUntil⟩ :=
        locked callee.frame frameMember old.key borrowed
      refine ⟨expected, expectedMember, ?_, ?_⟩
      · simpa only [refresh_key] using! key
      · simpa [refresh, used, lockedUntil] using! window
    · simpa [refresh, used] using! snapshot.outsideReady old oldMember
  · exact reassemble summaryEq placed.2 (agrees_after summaryEq agreement localRun noRelease)
      (foreign_outside_unchanged snapshot separated calleeMember inside)

theorem other_agrees {timing : SysParams} {env : String → Nat}
    {op : SysOp} {outside : List Lease} {other : LocalSnapshot}
    (agreement : Agrees outside other)
    (untouched : List.Disjoint other.summary.borrowed (usedKeys env op)) :
    Agrees (outside.map (refresh timing env op)) other := by
  unfold Agrees
  rw [filter_refresh]
  have unchanged : (outside.filter (fun lease ↦ other.summary.borrowed.contains lease.key)).map
      (refresh timing env op) =
      outside.filter (fun lease ↦ other.summary.borrowed.contains lease.key) := by
    apply refresh_unchanged
    intro lease member
    exact untouched (List.contains_iff_mem.mp (List.mem_filter.mp member).2)
  rw [unchanged]
  exact agreement

/-- The new outside view agrees with every remaining call, not only the stepping callee. -/
theorem all_agree_after {timing : SysParams} {env : String → Nat}
    {reserved : CallMemory.State} {physical : Ledger}
    (snapshot : ReadySnapshot reserved physical) (separated : Separated reserved)
    {front rest : List LocalSnapshot} {callee next : LocalSnapshot}
    (decomposition : snapshot.locals = front ++ callee :: rest)
    (same : next.summary = callee.summary)
    (agreement : ∀ localState ∈ snapshot.locals, Agrees snapshot.outside localState)
    {op : SysOp} (localRun : Lifetimes.step timing env callee.localState op = some next.localState)
    (inside : LifetimeFrame.touched env op ⊆ callee.summary.footprint)
    (noRelease : List.Disjoint callee.summary.borrowed (releasedKeys env op)) :
    ∀ localState ∈ front ++ next :: rest,
      Agrees (snapshot.outside.map (refresh timing env op)) localState := by
  have calleeMember : callee ∈ snapshot.locals := by simp [decomposition]
  have localUnique : ((front ++ callee :: rest).map LocalSnapshot.id).Nodup := by
    simpa only [snapshot.frames, decomposition, List.map_map, LocalSnapshot.frame,
      Function.comp_def] using! separated.ids
  have frameMember : callee.frame ∈ reserved.frames := by
    rw [snapshot.frames]
    exact List.mem_map.mpr ⟨callee, calleeMember, rfl⟩
  intro localState member
  have alternatives : localState = next ∨ localState ∈ front ++ rest := by
    rcases List.mem_append.mp member with left | right
    · exact Or.inr (List.mem_append_left _ left)
    · rcases List.mem_cons.mp right with equal | member
      · exact Or.inl equal
      · exact Or.inr (List.mem_append_right _ member)
  rcases alternatives with equal | other
  · subst localState
    exact agrees_after same (agreement callee calleeMember) localRun noRelease
  · have oldMember : localState ∈ snapshot.locals := by
      rw [decomposition]
      rcases List.mem_append.mp other with left | right
      · exact List.mem_append_left _ left
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ right)
    apply other_agrees (agreement localState oldMember)
    have otherFrame : localState.frame ∈ reserved.frames := by
      rw [snapshot.frames]
      exact List.mem_map.mpr ⟨localState, oldMember, rfl⟩
    have different := CallMemoryReturn.other_ids localUnique localState other
    intro key borrowed used
    exact separated.footprints localState.frame otherFrame callee.frame frameMember different
      (List.mem_append_left _ borrowed)
      (inside (List.mem_append_left _ (List.mem_append_right _ used)))

theorem covered_after {front rest : List LocalSnapshot} {callee next : LocalSnapshot}
    (covered : ∀ localState ∈ front ++ callee :: rest, CoversPrivate localState)
    (nextCovered : CoversPrivate next) :
    ∀ localState ∈ front ++ next :: rest, CoversPrivate localState := by
  intro localState member
  rcases List.mem_append.mp member with left | right
  · exact covered localState (List.mem_append_left _ left)
  · rcases List.mem_cons.mp right with equal | member
    · exact equal ▸ nextCovered
    · exact covered localState (List.mem_append_right _ (List.mem_cons_of_mem _ member))

theorem step_covered {timing : SysParams} {env : String → Nat}
    {callee : LocalSnapshot} {next : Ledger} {op : SysOp}
    (covered : CoversPrivate callee)
    (opened : LifetimeFrame.opened env op ⊆ callee.summary.privateKeys)
    (ran : Lifetimes.step timing env callee.localState op = some next) :
    LifetimeFrame.touched env op ⊆ callee.summary.footprint := by
  intro key member
  have parts : key ∈ LifetimeFrame.opened env op ∨
      key ∈ usedKeys env op ++ releasedKeys env op := by
    simpa only [LifetimeFrame.touched, List.mem_append, or_assoc] using! member
  rcases parts with newKey | oldKey
  · exact List.mem_append_right _ (opened newKey)
  · obtain ⟨lease, live, equal, _⟩ := Lifetimes.step_owned_ready ran oldKey
    by_cases borrowed : key ∈ callee.summary.borrowed
    · exact List.mem_append_left _ borrowed
    · exact List.mem_append_right _ (covered (List.mem_map.mpr
        ⟨lease, List.mem_filter.mpr ⟨live, by simp [equal, borrowed]⟩, equal⟩))

/-- The callee certificate supplies allocation scope, input preservation, and the time window. -/
theorem source_step_obligations {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat} {ops : List SysOp}
    {actions : List CallMemory.Action}
    (storage : CallLifetimeContract.Certificate timing env fields name start finish ops)
    (memory : CallMemory.Certificate timing env actions (SourceServices.localInputs env ops))
    {op : SysOp} (member : op ∈ CallLifetimeContract.ordered env ops) :
    LifetimeFrame.opened env op ⊆ (SourceServices.memorySummary storage memory).privateKeys ∧
      List.Disjoint (SourceServices.memorySummary storage memory).borrowed (releasedKeys env op) ∧
      op.startAt.toNs env + opHoldNsAt timing env op.kind ≤
        (SourceServices.memorySummary storage memory).finish := by
  refine ⟨?_, ?_, ?_⟩
  · intro key opened
    have inOps := (CallLifetimeContract.ordered_perm env ops).mem_iff.mp member
    simpa [SourceServices.memorySummary] using! List.mem_flatMap.mpr ⟨op, inOps, opened⟩
  · intro key borrowed released
    exact storage.no_borrowed_release member released borrowed
  · exact (of_decide_eq_true (List.all_eq_true.mp storage.windows op member)).2

/-- Construct the next coherent bounded snapshot without a global-step or global-bound premise. -/
theorem step_preserves {timing : SysParams} {env : String → Nat}
    {reserved : CallMemory.State} {physical : Ledger}
    (snapshot : ReadySnapshot reserved physical) (separated : Separated reserved)
    (locked : Locked reserved) {front rest : List LocalSnapshot} {callee next : LocalSnapshot}
    (decomposition : snapshot.locals = front ++ callee :: rest)
    (same : next.frame = callee.frame)
    (agreements : ∀ localState ∈ snapshot.locals, Agrees snapshot.outside localState)
    (covered : ∀ localState ∈ snapshot.locals, CoversPrivate localState)
    (nextCovered : CoversPrivate next)
    {op : SysOp} (localRun : Lifetimes.step timing env callee.localState op = some next.localState)
    (inside : LifetimeFrame.touched env op ⊆ callee.summary.footprint)
    (noRelease : List.Disjoint callee.summary.borrowed (releasedKeys env op))
    (window : op.startAt.toNs env + opHoldNsAt timing env op.kind ≤ callee.summary.finish)
    (clock : physical.lastStart ≤ op.startAt.toNs env) :
    ∃ result : ReadySnapshot reserved (Lifetimes.advance timing env physical op),
      Lifetimes.step timing env physical op = some (Lifetimes.advance timing env physical op) ∧
      result.locals = front ++ next :: rest ∧
      result.outside = snapshot.outside.map (refresh timing env op) ∧
      (∀ localState ∈ result.locals, Agrees result.outside localState ∧ CoversPrivate localState) ∧
      (Lifetimes.advance timing env physical op).peak ≤
        max physical.peak (CallMemory.demand reserved) := by
  have calleeMember : callee ∈ snapshot.locals := by simp [decomposition]
  have agreement := agreements callee calleeMember
  let result := update snapshot separated locked decomposition same agreement covered localRun
    inside noRelease window clock
  refine ⟨result, (internal_step snapshot separated decomposition agreement covered
    localRun inside clock).1, rfl, rfl, ?_, ?_⟩
  · intro localState member
    exact ⟨all_agree_after snapshot separated decomposition (congrArg Prod.snd same) agreements
      localRun inside noRelease localState member,
      covered_after (decomposition ▸ covered) nextCovered localState member⟩
  · have bound := result.toSnapshot.live_bound
    change max physical.peak (Lifetimes.advance timing env physical op).live.length ≤ _
    exact max_le_max_left _ bound

#verify_clean step_covered
#verify_clean source_step_obligations
#verify_clean step_preserves
#verify_clean reassemble
#verify_clean update
#verify_clean other_agrees
#verify_clean all_agree_after
#verify_clean covered_after
#verify_clean refresh_key
#verify_clean filter_refresh
#verify_clean refresh_unchanged
#verify_clean borrowed_not_opened
#verify_clean borrowed_step
#verify_clean agrees_after
#verify_clean outside_used_borrowed
#verify_clean foreign_outside_unchanged
end FormalRV.QParamSpecSys.CallInternalSnapshot
