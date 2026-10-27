import FormalRV.QParamSpecSys.CallExecution.CallEntryExecution
import FormalRV.QParamSpecSys.CallExecution.CallInternalSnapshot

/-!
# Callee progress from certified local instruction order

This module derives each callee state from its own certified instruction order and its actual entry
leases. `Entry` and `Progress` describe a callee's position; `Progress.covered`, `Progress.next`,
`Progress.finished`, `enter_progress`, `Progress.global_next` and `Progress.global_return` advance it.
The caller tracks only the consumed prefix and supplies neither the next local ledger nor a local space
proof. This is physical-memory composition, not protocol or quantum refinement.
-/
namespace FormalRV.QParamSpecSys.CallLocalProgress
open FormalRV.System.SysProg Lifetimes CallLifetimeContract SourceServices
open CallMemoryRefinement CallMemoryReturn CallBorrowedView
set_option autoImplicit false

/-- Actual entry may permute inputs and retain their readiness, but has no private allocation. -/
structure Entry (env : String → Nat) (ops : List SysOp) (start : Nat) (state : Ledger) : Prop where
  keys : (state.live.map Lease.key).Perm (localInputs env ops)
  ready : ∀ lease ∈ state.live, lease.busyUntil ≤ start
  clock : state.lastStart ≤ start
  peak : state.peak = (localInputs env ops).length

/-- This records a local prefix, never an assumed global execution or its resource bound. -/
structure Progress {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat} {ops : List SysOp}
    {actions : List CallMemory.Action} (id : Nat)
    (storage : CallLifetimeContract.Certificate timing env fields name start finish ops)
    (memory : CallMemory.Certificate timing env actions (localInputs env ops))
    (entry : Ledger) (done todo : List SysOp) (callee : LocalSnapshot) : Prop where
  partition : ordered env ops = done ++ todo
  frame : callee.frame = (id, memorySummary storage memory)
  executed : run timing env done entry = some callee.localState

/-- Every live key either existed at entry or was explicitly allocated by the executed prefix. -/
theorem run_origins {timing : SysParams} {env : String → Nat}
    {before after : Ledger} {ops : List SysOp}
    (ran : run timing env ops before = some after) :
    after.live.map Lease.key ⊆
      before.live.map Lease.key ++ ops.flatMap (LifetimeFrame.opened env) := by
  induction ops generalizing before with
  | nil =>
    cases Option.some.inj ran
    simp
  | cons op ops ih =>
    obtain ⟨middle, first, tail⟩ := Option.bind_eq_some_iff.mp ran
    intro key member
    have origin := ih tail member
    rcases List.mem_append.mp origin with previous | later
    · rw [step_eq_advance first, advance_live_keys] at previous
      rcases List.mem_append.mp previous with old | fresh
      · exact List.mem_append_left _ (List.mem_filter.mp old).1
      · exact List.mem_append_right _ (List.mem_append_left _ fresh)
    · exact List.mem_append_right _ (List.mem_append_right _ later)

/-- Unlike rebasing only live leases, this constructs the exact canonical local ledger and peak. -/
theorem snapshot_exists {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat} {ops : List SysOp}
    {actions : List CallMemory.Action} (id : Nat)
    (storage : CallLifetimeContract.Certificate timing env fields name start finish ops)
    (memory : CallMemory.Certificate timing env actions (localInputs env ops))
    (physicalBound : storage.ledger.peak ≤ memory.final.peak)
    {entry : Ledger} (admitted : Entry env ops start entry)
    {done todo : List SysOp} (partition : ordered env ops = done ++ todo) :
    ∃ callee, Progress id storage memory entry done todo callee := by
  have sane : entry.live.length ≤ entry.peak := by
    have size := admitted.keys.length_eq
    simp only [List.length_map] at size
    rw [admitted.peak]
    exact size.le
  obtain ⟨reference, actual, referenceRun, actualRun, peak, _, keys, privateEq⟩ :=
    storage.ready_prefix_unordered entry admitted.keys admitted.ready admitted.clock sane partition
  have initialBound := run_peak_mono referenceRun
  have samePeak : actual.peak = reference.peak := by
    rw [peak, admitted.peak]
    exact max_eq_right initialBound
  let localRef := of_local_prefix id storage memory physicalBound partition referenceRun
  let callee := CallLeaseRefinement.rebase localRef actual keys privateEq
  have exactState : callee.localState = actual := by
    change {actual with peak := reference.peak} = actual
    rw [← samePeak]
  exact ⟨callee, partition, rfl, exactState ▸ actualRun⟩

/-- A caller does not have to enumerate the callee's live private allocation identities. -/
theorem Progress.covered {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat} {ops : List SysOp}
    {actions : List CallMemory.Action} {id : Nat}
    {storage : CallLifetimeContract.Certificate timing env fields name start finish ops}
    {memory : CallMemory.Certificate timing env actions (localInputs env ops)}
    {entry : Ledger} (admitted : Entry env ops start entry)
    {done todo : List SysOp} {callee : LocalSnapshot}
    (progress : Progress id storage memory entry done todo callee) : CoversPrivate callee := by
  have summaryEq : callee.summary = memorySummary storage memory :=
    congrArg Prod.snd progress.frame
  intro key member
  obtain ⟨lease, live, equal⟩ := List.mem_map.mp member
  obtain ⟨live, privateKey⟩ := List.mem_filter.mp live
  have origin := run_origins progress.executed (List.mem_map.mpr ⟨lease, live, equal⟩)
  rcases List.mem_append.mp origin with old | allocated
  · have borrowed := admitted.keys.mem_iff.mp old
    have : key ∈ callee.summary.borrowed := by simpa [summaryEq, memorySummary] using borrowed
    simp [equal, this] at privateKey
  · obtain ⟨op, inDone, opened⟩ := List.mem_flatMap.mp allocated
    have inOrdered : op ∈ ordered env ops := by
      rw [progress.partition]
      exact List.mem_append_left _ inDone
    have inOps := (ordered_perm env ops).mem_iff.mp inOrdered
    simpa [summaryEq, memorySummary] using List.mem_flatMap.mpr ⟨op, inOps, opened⟩

/-- Consume the next certified instruction, deriving its state and all local space obligations. -/
theorem Progress.next {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat} {ops : List SysOp}
    {actions : List CallMemory.Action} {id : Nat}
    {storage : CallLifetimeContract.Certificate timing env fields name start finish ops}
    {memory : CallMemory.Certificate timing env actions (localInputs env ops)}
    (physicalBound : storage.ledger.peak ≤ memory.final.peak)
    {entry : Ledger} (admitted : Entry env ops start entry)
    {done todo : List SysOp} {op : SysOp} {callee : LocalSnapshot}
    (progress : Progress id storage memory entry done (op :: todo) callee) :
    ∃ next, Progress id storage memory entry (done ++ [op]) todo next ∧
      step timing env callee.localState op = some next.localState ∧
      next.frame = callee.frame ∧ CoversPrivate next := by
  have partition : ordered env ops = (done ++ [op]) ++ todo := by
    simpa only [List.append_assoc, List.singleton_append] using progress.partition
  obtain ⟨next, advanced⟩ := snapshot_exists id storage memory physicalBound admitted partition
  have ran := advanced.executed
  rw [run_append, progress.executed, Option.bind_some] at ran
  have stepRun : step timing env callee.localState op = some next.localState := by
    simpa only [run, Option.bind_some, Option.bind_fun_some] using ran
  exact ⟨next, advanced, stepRun, advanced.frame.trans progress.frame.symm,
    advanced.covered admitted⟩

/-- Empty remaining code proves the actual private outputs and their readiness for transfer. -/
theorem Progress.finished {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat} {ops : List SysOp}
    {actions : List CallMemory.Action} {id : Nat}
    {storage : CallLifetimeContract.Certificate timing env fields name start finish ops}
    {memory : CallMemory.Certificate timing env actions (localInputs env ops)}
    {entry : Ledger} (admitted : Entry env ops start entry)
    {done : List SysOp} {callee : LocalSnapshot}
    (progress : Progress id storage memory entry done [] callee) : Finished callee := by
  have sane : entry.live.length ≤ entry.peak := by
    have size := admitted.keys.length_eq
    simp only [List.length_map] at size
    rw [admitted.peak]
    exact size.le
  obtain ⟨actual, ran, _, _, outputs, _⟩ := storage.run_ready_unordered entry admitted.keys
    admitted.ready admitted.clock sane
  have allDone : ordered env ops = done := by simpa using progress.partition
  rw [allDone, progress.executed] at ran
  cases Option.some.inj ran
  have summaryEq : callee.summary = memorySummary storage memory :=
    congrArg Prod.snd progress.frame
  refine ⟨?_, ?_⟩
  · simpa [privateLeases, summaryEq, memorySummary] using outputs
  · intro output member
    rw [summaryEq] at member ⊢
    exact storage.returned_ready (List.mem_filter.mp member).1

#verify_clean run_origins
#verify_clean snapshot_exists
#verify_clean Progress.covered
#verify_clean Progress.next
#verify_clean Progress.finished

open CallMemorySeparation CallBoundaryCoherence

/-- Accepted opaque entry constructs the local progress origin and preserves all existing frames. -/
theorem enter_progress {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat} {ops : List SysOp}
    {actions : List CallMemory.Action} (id : Nat)
    (storage : CallLifetimeContract.Certificate timing env fields name start finish ops)
    (memory : CallMemory.Certificate timing env actions (localInputs env ops))
    {before after : CallMemory.State} {physical : Ledger}
    (snapshot : ReadySnapshot before physical) (coherent : Coherent snapshot)
    (separated : Separated before) (locked : CallBorrowedLocks.Locked before)
    (accepted : CallMemory.step timing env before
      (.enter id (memorySummary storage memory)) = some after)
    (clock : physical.lastStart ≤ start) :
    ∃ callee : LocalSnapshot, ∃ result : ReadySnapshot after physical,
      Entry env ops start callee.localState ∧
      Progress id storage memory callee.localState [] (ordered env ops) callee ∧
      result.locals = snapshot.locals ++ [callee] ∧ result.outside = snapshot.outside ∧
      Coherent result ∧ Separated after ∧ CallBorrowedLocks.Locked after := by
  obtain ⟨callee, frame, _, localClock, agreement, _, empty, ready, peak, _, keys⟩ :=
    entry_view_exact snapshot separated accepted
  have idEq : callee.id = id := congrArg Prod.fst frame
  have summaryEq : callee.summary = memorySummary storage memory := congrArg Prod.snd frame
  have localAccepted :
      CallMemory.step timing env before (.enter callee.id callee.summary) = some after := by
    rw [idEq, summaryEq]
    exact accepted
  let result := CallEntryReadiness.enter snapshot callee empty separated.outsideUnique localAccepted
  refine ⟨callee, result, ⟨keys, ready, localClock ▸ clock, peak⟩,
    ⟨rfl, frame, rfl⟩, rfl, rfl, ?_, step_separated separated accepted,
    CallBorrowedLocks.step_locked locked accepted⟩
  exact enter_coherent snapshot coherent callee empty agreement separated.outsideUnique localAccepted

/-- Advance an internal instruction using only progress and the callee contracts. The physical
successor, next local snapshot, private footprint, and global peak estimate are conclusions. -/
theorem Progress.global_next {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat} {ops : List SysOp}
    {actions : List CallMemory.Action} {id : Nat}
    {storage : CallLifetimeContract.Certificate timing env fields name start finish ops}
    {memory : CallMemory.Certificate timing env actions (localInputs env ops)}
    (physicalBound : storage.ledger.peak ≤ memory.final.peak)
    {entry : Ledger} (admitted : Entry env ops start entry)
    {done todo : List SysOp} {op : SysOp} {callee : LocalSnapshot}
    (progress : Progress id storage memory entry done (op :: todo) callee)
    {reserved : CallMemory.State} {physical : Ledger}
    (snapshot : ReadySnapshot reserved physical) (coherent : Coherent snapshot)
    (separated : Separated reserved) (locked : CallBorrowedLocks.Locked reserved)
    {front rest : List LocalSnapshot} (decomposition : snapshot.locals = front ++ callee :: rest)
    (clock : physical.lastStart ≤ op.startAt.toNs env) :
    ∃ next, ∃ result : ReadySnapshot reserved (Lifetimes.advance timing env physical op),
      Progress id storage memory entry (done ++ [op]) todo next ∧
      Lifetimes.step timing env physical op = some (Lifetimes.advance timing env physical op) ∧
      result.locals = front ++ next :: rest ∧
      result.outside = snapshot.outside.map (CallInternalSnapshot.refresh timing env op) ∧
      Coherent result ∧
      (Lifetimes.advance timing env physical op).peak ≤
        max physical.peak (CallMemory.demand reserved) := by
  obtain ⟨next, advanced, localRun, frame, covered⟩ := progress.next physicalBound admitted
  have summaryEq : callee.summary = memorySummary storage memory :=
    congrArg Prod.snd progress.frame
  have member : op ∈ ordered env ops := by simp [progress.partition]
  obtain ⟨opened, noRelease, window⟩ :=
    CallInternalSnapshot.source_step_obligations storage memory member
  rw [← summaryEq] at opened noRelease window
  have inside := CallInternalSnapshot.step_covered (progress.covered admitted) opened localRun
  obtain ⟨result, ran, locals, outside, coherentResult, bound⟩ :=
    CallInternalSnapshot.step_preserves snapshot separated locked decomposition frame
      (fun callee member ↦ (coherent callee member).1)
      (fun callee member ↦ (coherent callee member).2)
      covered localRun inside noRelease window clock
  exact ⟨next, result, advanced, ran, locals, outside, coherentResult, bound⟩

/-- Exhausted local progress discharges the return-output obligation; the caller supplies no
output ledger or private-space proof. Return preserves the physical ledger and its peak history. -/
theorem Progress.global_return {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat} {ops : List SysOp}
    {actions : List CallMemory.Action} {id : Nat}
    {storage : CallLifetimeContract.Certificate timing env fields name start finish ops}
    {memory : CallMemory.Certificate timing env actions (localInputs env ops)}
    {entry : Ledger} (admitted : Entry env ops start entry)
    {done : List SysOp} {callee : LocalSnapshot}
    (progress : Progress id storage memory entry done [] callee)
    {before after : CallMemory.State} {physical : Ledger}
    (snapshot : ReadySnapshot before physical) (coherent : Coherent snapshot)
    (separated : Separated before) (locked : CallBorrowedLocks.Locked before)
    {front rest : List LocalSnapshot} (decomposition : snapshot.locals = front ++ callee :: rest)
    (accepted : CallMemory.step timing env before
      (.leave id (memorySummary storage memory)) = some after) :
    ∃ result : ReadySnapshot after physical,
      result.locals = front ++ rest ∧
      result.outside = snapshot.outside ++ (memorySummary storage memory).outputs ∧
      Coherent result ∧ Separated after ∧ CallBorrowedLocks.Locked after := by
  have idEq : callee.id = id := congrArg Prod.fst progress.frame
  have summaryEq : callee.summary = memorySummary storage memory :=
    congrArg Prod.snd progress.frame
  have localAccepted :
      CallMemory.step timing env before (.leave callee.id callee.summary) = some after := by
    rw [idEq, summaryEq]
    exact accepted
  let result := snapshot.leave decomposition separated.ids (progress.finished admitted) localAccepted
  refine ⟨result, rfl, ?_, ?_, step_separated separated accepted,
    CallBorrowedLocks.step_locked locked accepted⟩
  · change snapshot.outside ++ callee.summary.outputs = _
    rw [summaryEq]
  · exact leave_coherent snapshot coherent separated decomposition
      (progress.finished admitted) localAccepted

#verify_clean enter_progress
#verify_clean Progress.global_next
#verify_clean Progress.global_return
end FormalRV.QParamSpecSys.CallLocalProgress

