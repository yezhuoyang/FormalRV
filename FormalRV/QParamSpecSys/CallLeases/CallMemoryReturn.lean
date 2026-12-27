import FormalRV.QParamSpecSys.CallLeases.CallMemoryRefinement

/-!
# Return of physical output leases to the caller

This module proves that return transfers physical output leases into the caller without releasing or
duplicating them. A `ReadySnapshot` (with `ReadySnapshot.toSnapshot` and `ReadySnapshot.leave`) tracks
active calls and their `privateLeases`; `Finished`, `of_local_finish` and `of_contract_finish` describe
a finished callee. The main results are `run_ids_unique`, `returned_outputs_owned`, `return_demand_le`,
`return_peak_eq`, `returned_outputs_available` and `ReadySnapshot.outside_available`.
-/
namespace FormalRV.QParamSpecSys.CallMemoryReturn
open FormalRV.System.SysProg Lifetimes CallLifetimeContract SourceServices CallMemoryRefinement
set_option autoImplicit false

def privateLeases (localState : LocalSnapshot) : List Lease :=
  retained localState.summary.borrowed localState.localState

def owned (locals : List LocalSnapshot) : List Lease := locals.flatMap privateLeases

structure ReadySnapshot (reserved : CallMemory.State) (physical : Ledger) where
  locals : List LocalSnapshot
  frames : reserved.frames = locals.map LocalSnapshot.frame
  outside : List Lease
  outsideKeys : (outside.map Lease.key).Perm (reserved.outside.live.map Lease.key)
  outsideReady : ∀ actual ∈ outside, ∃ expected ∈ reserved.outside.live,
    expected.key = actual.key ∧ actual.busyUntil ≤ expected.busyUntil
  ownership : physical.live.Perm (outside ++ owned locals)

def ReadySnapshot.toSnapshot {reserved : CallMemory.State} {physical : Ledger}
    (snapshot : ReadySnapshot reserved physical) : Snapshot reserved physical := by
  refine ⟨snapshot.locals, snapshot.frames, ?_⟩
  have physicalKeys := snapshot.ownership.map Lease.key
  have same : (owned snapshot.locals).map Lease.key =
      snapshot.locals.flatMap LocalSnapshot.privateKeys := by
    simp only [owned, List.map_flatMap]
    rfl
  rw [List.map_append, same] at physicalKeys
  exact physicalKeys.trans (snapshot.outsideKeys.append_right _)

structure Finished (localState : LocalSnapshot) : Prop where
  outputs : privateLeases localState = localState.summary.outputs
  ready : ∀ output ∈ localState.summary.outputs,
    output.busyUntil ≤ localState.summary.finish

def of_local_finish {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat} {ops : List SysOp}
    {actions : List CallMemory.Action} (id : Nat)
    (storage : CallLifetimeContract.Certificate timing env fields name start finish ops)
    (memory : CallMemory.Certificate timing env actions (localInputs env ops))
    (physicalBound : storage.ledger.peak ≤ memory.final.peak) : LocalSnapshot :=
  of_local_prefix id storage memory physicalBound (rest := []) (by simp) storage.lifetime

theorem of_local_finish_finished {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat} {ops : List SysOp}
    {actions : List CallMemory.Action} (id : Nat)
    (storage : CallLifetimeContract.Certificate timing env fields name start finish ops)
    (memory : CallMemory.Certificate timing env actions (localInputs env ops))
    (physicalBound : storage.ledger.peak ≤ memory.final.peak) :
    Finished (of_local_finish id storage memory physicalBound) := by
  refine ⟨rfl, ?_⟩
  intro output member
  exact storage.returned_ready (List.mem_filter.mp member).1

/-- Consume the actual exported summary and the callee's canonical storage proof. -/
def of_contract_finish {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat} {ops : List SysOp}
    (id : Nat) (summary : CallMemory.Summary)
    (storage : CallLifetimeContract.Certificate timing env fields name start finish ops)
    (borrowedEq : summary.borrowed = localInputs env ops)
    (peakBound : storage.ledger.peak ≤ summary.borrowed.length + summary.privateSlots) :
    LocalSnapshot := by
  have inputUnique : summary.borrowed.Nodup := by
    rw [borrowedEq]
    exact of_decide_eq_true storage.inputsUnique
  have present : summary.borrowed ⊆ storage.ledger.live.map Lease.key := by
    rw [borrowedEq]
    intro key member
    exact List.mem_map.mpr (storage.borrowed_present member)
  refine ⟨id, summary, storage.ledger, ?_, peakBound, inputUnique,
    run_unique (initial_unique _ storage.inputsUnique) storage.lifetime, present⟩
  have size := (run_live_le_peak (initial_live_le_peak _) storage.lifetime).trans peakBound
  have privateBound := CallBorrowedPreservation.private_length_bound _ _ _ inputUnique present size
  simpa using! privateBound

theorem of_contract_finish_finished {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat} {ops : List SysOp}
    (id : Nat) (summary : CallMemory.Summary)
    (storage : CallLifetimeContract.Certificate timing env fields name start finish ops)
    (borrowedEq : summary.borrowed = localInputs env ops)
    (peakBound : storage.ledger.peak ≤ summary.borrowed.length + summary.privateSlots)
    (outputsEq : summary.outputs = retained (localInputs env ops) storage.ledger)
    (finishEq : summary.finish = finish) :
    Finished (of_contract_finish id summary storage borrowedEq peakBound) := by
  refine ⟨?_, ?_⟩
  · change retained summary.borrowed storage.ledger = summary.outputs
    rw [borrowedEq, outputsEq]
  · intro output member
    change output.busyUntil ≤ summary.finish
    rw [finishEq]
    change output ∈ summary.outputs at member
    rw [outputsEq] at member
    exact storage.returned_ready (List.mem_filter.mp member).1

theorem leave_shape {timing : SysParams} {env : String → Nat}
    {before after : CallMemory.State} {id : Nat} {summary : CallMemory.Summary}
    (accepted : CallMemory.step timing env before (.leave id summary) = some after) :
    after.outside.live = before.outside.live ++
      summary.outputs.map (fun lease ↦ {lease with busyUntil := summary.finish}) ∧
    after.frames = before.frames.filter (fun frame ↦ frame.1 != id) ∧
    after.peak = max before.peak (CallMemory.demand after) := by
  obtain ⟨pair, changed, result⟩ := Option.bind_eq_some_iff.mp accepted
  simp only [CallMemory.transition] at changed
  split at changed
  · cases Option.some.inj changed
    cases Option.some.inj result
    exact ⟨rfl, rfl, rfl⟩
  · contradiction

theorem step_ids_unique {timing : SysParams} {env : String → Nat}
    {before after : CallMemory.State} {event : CallMemory.Event}
    (incoming : (before.frames.map Prod.fst).Nodup)
    (accepted : CallMemory.step timing env before event = some after) :
    (after.frames.map Prod.fst).Nodup := by
  obtain ⟨pair, changed, result⟩ := Option.bind_eq_some_iff.mp accepted
  cases event with
  | primitive op =>
    simp only [CallMemory.transition] at changed
    split at changed
    · contradiction
    · obtain ⟨ledger, _, paired⟩ := Option.bind_eq_some_iff.mp changed
      cases Option.some.inj paired
      cases Option.some.inj result
      exact incoming
  | enter id summary =>
    simp only [CallMemory.transition] at changed
    split at changed
    · rename_i conditions
      have fresh : (!before.frames.any (fun frame ↦ frame.1 == id)) = true := by
        simp only [Bool.and_eq_true] at conditions
        exact conditions.1.1.1.2
      have absent : id ∉ before.frames.map Prod.fst := by
        intro member
        obtain ⟨frame, member, same⟩ := List.mem_map.mp member
        have found : before.frames.any (fun frame ↦ frame.1 == id) = true :=
          List.any_eq_true.mpr ⟨frame, member, by simp [same]⟩
        simp [found] at fresh
      cases Option.some.inj changed
      cases Option.some.inj result
      change ((before.frames ++ [(id, summary)]).map Prod.fst).Nodup
      simp only [List.map_append, List.map_cons, List.map_nil]
      apply List.nodup_append.mpr
      refine ⟨incoming, by simp, ?_⟩
      intro a member b singleton same
      have bid : b = id := by simpa using! singleton
      exact absent ((same.trans bid) ▸ member)
    · contradiction
  | leave id summary =>
    simp only [CallMemory.transition] at changed
    split at changed
    · cases Option.some.inj changed
      cases Option.some.inj result
      exact incoming.sublist (List.filter_sublist.map _)
    · contradiction

theorem run_ids_unique {timing : SysParams} {env : String → Nat}
    {before after : CallMemory.State} {events : List CallMemory.Event}
    (incoming : (before.frames.map Prod.fst).Nodup)
    (accepted : CallMemory.run timing env events before = some after) :
    (after.frames.map Prod.fst).Nodup := by
  induction events generalizing before with
  | nil => cases Option.some.inj accepted; exact incoming
  | cons event events ih =>
    obtain ⟨next, first, rest⟩ := Option.bind_eq_some_iff.mp accepted
    exact ih (step_ids_unique incoming first) rest

theorem initial_run_ids_unique {timing : SysParams} {env : String → Nat}
    {inputs : List Key} {after : CallMemory.State} {events : List CallMemory.Event}
    (accepted : CallMemory.run timing env events (CallMemory.initial inputs) = some after) :
    (after.frames.map Prod.fst).Nodup := run_ids_unique (by simp [CallMemory.initial]) accepted

theorem other_ids {front rest : List LocalSnapshot} {callee : LocalSnapshot}
    (unique : ((front ++ callee :: rest).map LocalSnapshot.id).Nodup) :
    ∀ localState ∈ front ++ rest, localState.id ≠ callee.id := by
  simp only [List.map_append, List.map_cons] at unique
  obtain ⟨_, rightUnique, disjoint⟩ := List.nodup_append.mp unique
  have absent := (List.nodup_cons.mp rightUnique).1
  intro localState member same
  rcases List.mem_append.mp member with inFront | inRest
  · exact disjoint localState.id (List.mem_map.mpr ⟨localState, inFront, rfl⟩)
      callee.id (by simp) same
  · exact absent (same ▸ List.mem_map.mpr ⟨localState, inRest, rfl⟩)

theorem filter_return {front rest : List LocalSnapshot} {callee : LocalSnapshot}
    (unique : ((front ++ callee :: rest).map LocalSnapshot.id).Nodup) :
    ((front ++ callee :: rest).map LocalSnapshot.frame).filter
        (fun frame ↦ frame.1 != callee.id) =
      (front ++ rest).map LocalSnapshot.frame := by
  have different := other_ids unique
  have leftKeep : front.filter (fun localState ↦ localState.id != callee.id) = front := by
    apply List.filter_eq_self.mpr
    intro localState member
    simpa using! different localState (List.mem_append_left rest member)
  have rightKeep : rest.filter (fun localState ↦ localState.id != callee.id) = rest := by
    apply List.filter_eq_self.mpr
    intro localState member
    simpa using! different localState (List.mem_append_right front member)
  have kept : (front ++ callee :: rest).filter
      (fun localState ↦ localState.id != callee.id) = front ++ rest := by
    simp [List.filter_append, leftKeep, rightKeep]
  simpa [List.filter_map, LocalSnapshot.frame, Function.comp_def] using!
    congrArg (List.map LocalSnapshot.frame) kept

/-- A completed return changes only the abstract owner of the exact output leases. -/
def ReadySnapshot.leave {timing : SysParams} {env : String → Nat}
    {before after : CallMemory.State} {physical : Ledger}
    (snapshot : ReadySnapshot before physical)
    {front rest : List LocalSnapshot} {callee : LocalSnapshot}
    (decomposition : snapshot.locals = front ++ callee :: rest)
    (unique : (before.frames.map Prod.fst).Nodup)
    (finished : Finished callee)
    (accepted : CallMemory.step timing env before (.leave callee.id callee.summary) = some after) :
    ReadySnapshot after physical := by
  have shape := leave_shape accepted
  have localUnique : ((front ++ callee :: rest).map LocalSnapshot.id).Nodup := by
    simpa only [snapshot.frames, decomposition, List.map_map, LocalSnapshot.frame,
      Function.comp_def] using! unique
  refine ⟨front ++ rest, ?_, snapshot.outside ++ callee.summary.outputs, ?_, ?_, ?_⟩
  · rw [shape.2.1, snapshot.frames, decomposition]
    exact filter_return localUnique
  · rw [shape.1]
    simpa only [List.map_append, List.map_map, Function.comp_def] using!
      snapshot.outsideKeys.append_right (callee.summary.outputs.map Lease.key)
  · intro actual member
    rcases List.mem_append.mp member with old | output
    · obtain ⟨expected, member, key, ready⟩ := snapshot.outsideReady actual old
      refine ⟨expected, ?_, key, ready⟩
      rw [shape.1]
      exact List.mem_append_left _ member
    · refine ⟨{actual with busyUntil := callee.summary.finish}, ?_, rfl,
        finished.ready actual output⟩
      rw [shape.1]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨actual, output, rfl⟩)
  · apply snapshot.ownership.trans
    rw [decomposition]
    simpa [owned, List.flatMap_append, finished.outputs, List.append_assoc] using!
      (List.perm_append_comm (l₁ := owned front) (l₂ := callee.summary.outputs)).append_right
        (owned rest) |>.append_left snapshot.outside

theorem returned_outputs_owned {before : CallMemory.State} {physical : Ledger}
    (snapshot : ReadySnapshot before physical) {callee : LocalSnapshot}
    (member : callee ∈ snapshot.locals) (finished : Finished callee) :
    ∀ output ∈ callee.summary.outputs,
      output ∈ physical.live ∧ output.busyUntil ≤ callee.summary.finish := by
  intro output returned
  refine ⟨snapshot.ownership.mem_iff.mpr ?_, finished.ready output returned⟩
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨callee, member, finished.outputs.symm ▸ returned⟩

theorem return_demand_le {timing : SysParams} {env : String → Nat}
    {before after : CallMemory.State} {physical : Ledger}
    (snapshot : ReadySnapshot before physical)
    {front rest : List LocalSnapshot} {callee : LocalSnapshot}
    (decomposition : snapshot.locals = front ++ callee :: rest)
    (unique : (before.frames.map Prod.fst).Nodup) (finished : Finished callee)
    (accepted : CallMemory.step timing env before (.leave callee.id callee.summary) = some after) :
    CallMemory.demand after ≤ CallMemory.demand before := by
  let later := snapshot.leave decomposition unique finished accepted
  have shape := leave_shape accepted
  have laterLocals : later.locals = front ++ rest := rfl
  have outputBound : callee.summary.outputs.length ≤ callee.summary.privateSlots := by
    rw [← finished.outputs]
    exact callee.privateBound
  simp only [CallMemory.demand, later.frames, laterLocals, snapshot.frames, decomposition, shape.1,
    List.length_append, List.length_map, List.map_append, List.map_map, List.map_cons,
    List.sum_append, List.sum_cons, LocalSnapshot.frame,
    Function.comp_def]
  omega

theorem return_peak_eq {timing : SysParams} {env : String → Nat}
    {before after : CallMemory.State} {physical : Ledger}
    (snapshot : ReadySnapshot before physical)
    {front rest : List LocalSnapshot} {callee : LocalSnapshot}
    (decomposition : snapshot.locals = front ++ callee :: rest)
    (unique : (before.frames.map Prod.fst).Nodup) (finished : Finished callee)
    (sane : CallMemory.demand before ≤ before.peak)
    (accepted : CallMemory.step timing env before (.leave callee.id callee.summary) = some after) :
    after.peak = before.peak := by
  rw [(leave_shape accepted).2.2]
  exact max_eq_left ((return_demand_le snapshot decomposition unique finished accepted).trans sane)

theorem returned_outputs_available {before : CallMemory.State} {physical : Ledger}
    (snapshot : ReadySnapshot before physical) {callee : LocalSnapshot}
    (member : callee ∈ snapshot.locals) (finished : Finished callee) :
    ∀ output ∈ callee.summary.outputs,
      available physical callee.summary.finish output.key = true := by
  intro output returned
  obtain ⟨owned, ready⟩ := returned_outputs_owned snapshot member finished output returned
  exact List.any_eq_true.mpr ⟨output, owned, by simp [ready]⟩

/-- Conservative caller readiness implies readiness of the actual physical lease. -/
theorem ReadySnapshot.outside_available {reserved : CallMemory.State} {physical : Ledger}
    (snapshot : ReadySnapshot reserved physical)
    (unique : (reserved.outside.live.map Lease.key).Nodup) {time : Nat} {key : Key}
    (ready : available reserved.outside time key = true) :
    available physical time key = true := by
  obtain ⟨expected, member, valid⟩ := List.any_eq_true.mp ready
  have constraints : expected.key = key ∧ expected.busyUntil ≤ time := by
    simpa using! valid
  have keyMember := snapshot.outsideKeys.mem_iff.mpr
    (List.mem_map.mpr ⟨expected, member, rfl⟩)
  obtain ⟨actual, actualMember, sameKey⟩ := List.mem_map.mp keyMember
  obtain ⟨shadow, shadowMember, shadowKey, shadowReady⟩ :=
    snapshot.outsideReady actual actualMember
  have same : shadow = expected := List.inj_on_of_nodup_map unique
    shadowMember member (shadowKey.trans sameKey)
  subst shadow
  apply List.any_eq_true.mpr
  refine ⟨actual, snapshot.ownership.mem_iff.mpr (List.mem_append_left _ actualMember), ?_⟩
  have actualKey := sameKey.trans constraints.1
  have actualReady := shadowReady.trans constraints.2
  simpa [actualKey, actualReady]

#verify_clean ReadySnapshot.outside_available
#verify_clean return_demand_le
#verify_clean return_peak_eq
#verify_clean returned_outputs_available
#verify_clean other_ids
#verify_clean filter_return
#verify_clean ReadySnapshot.leave
#verify_clean returned_outputs_owned
#verify_clean step_ids_unique
#verify_clean run_ids_unique
#verify_clean initial_run_ids_unique
#verify_clean ReadySnapshot.toSnapshot
#verify_clean of_contract_finish_finished
#verify_clean of_local_finish_finished
#verify_clean leave_shape
end FormalRV.QParamSpecSys.CallMemoryReturn
