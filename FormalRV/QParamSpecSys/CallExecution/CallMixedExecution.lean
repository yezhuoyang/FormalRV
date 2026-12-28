import FormalRV.QParamSpecSys.CallExecution.CallLocalProgress
import FormalRV.QParamSpecSys.CallExecution.CallCallerSnapshot

/-!
# Physical execution of mixed caller instructions and opaque calls

This module constructs the canonical physical execution of mixed caller instructions and opaque
calls from local contracts (`Contract`, `Cursor`, `Running`). `Plan` is an ordering and admission
proof, not another physical interpreter: its only transitions are the reservation steps, and its
conclusion (`Plan.execute`, `Plan.from_initial`) uses `Lifetimes.run`. Nested bodies stay inside
their immediate callee's certificate and are not double-reserved. Protocol composition and
extraction of this plan from the source planner are separate obligations.
-/
namespace FormalRV.QParamSpecSys.CallMixedExecution
open FormalRV.System.SysProg Lifetimes SourceServices CallLifetimeContract
open CallMemoryRefinement CallMemoryReturn CallBoundaryCoherence CallLocalProgress
open CallMemorySeparation
set_option autoImplicit false

structure Contract (timing : SysParams) (env : String → Nat) where
  fields : List (String × Nat)
  name : String
  start : Nat
  finish : Nat
  ops : List SysOp
  actions : List CallMemory.Action
  storage : CallLifetimeContract.Certificate timing env fields name start finish ops
  memory : CallMemory.Certificate timing env actions (localInputs env ops)
  physicalBound : storage.ledger.peak ≤ memory.final.peak

def Contract.summary {timing : SysParams} {env : String → Nat} (c : Contract timing env) :=
  memorySummary c.storage c.memory

/-- Static source progress; no actual lease or physical state is stored in the plan. -/
structure Cursor (timing : SysParams) (env : String → Nat) where
  id : Nat
  contract : Contract timing env
  done : List SysOp
  todo : List SysOp
  partition : ordered env contract.ops = done ++ todo

def Cursor.initial {timing : SysParams} {env : String → Nat}
    (id : Nat) (contract : Contract timing env) : Cursor timing env :=
  ⟨id, contract, [], ordered env contract.ops, rfl⟩

def Cursor.advance {timing : SysParams} {env : String → Nat}
    (cursor : Cursor timing env) (op : SysOp) (tail : List SysOp)
    (next : cursor.todo = op :: tail) : Cursor timing env :=
  ⟨cursor.id, cursor.contract, cursor.done ++ [op], tail, by
    simpa [next, List.append_assoc] using cursor.partition⟩

def Running {timing : SysParams} {env : String → Nat}
    (cursor : Cursor timing env) (callee : LocalSnapshot) : Prop :=
  ∃ entry, Entry env cursor.contract.ops cursor.contract.start entry ∧
    Progress cursor.id cursor.contract.storage cursor.contract.memory
      entry cursor.done cursor.todo callee

/-- Per-owner instruction order and canonical opaque admission, with only abstract space bounds.
The clock index is the last physical instruction start; boundary events do not invent work. -/
inductive Plan (timing : SysParams) (env : String → Nat) (limit : Nat) :
    List (Cursor timing env) → CallMemory.State → Nat → List SysOp →
      List (Cursor timing env) → CallMemory.State → Nat → Prop
  | nil {active state clock} : Plan timing env limit active state clock [] active state clock
  | caller {active before middle after clock finalClock op ops final}
      (accepted : CallMemory.step timing env before (.primitive op) = some middle)
      (capacity : CallMemory.demand middle ≤ limit)
      (later : clock ≤ op.startAt.toNs env)
      (tail : Plan timing env limit active middle (op.startAt.toNs env) ops final after
        finalClock) :
      Plan timing env limit active before clock (op :: ops) final after finalClock
  | enter {active before middle after clock finalClock ops final}
      (id : Nat) (contract : Contract timing env)
      (accepted : CallMemory.step timing env before (.enter id contract.summary) = some middle)
      (later : clock ≤ contract.start)
      (tail : Plan timing env limit (active ++ [Cursor.initial id contract]) middle clock
        ops final after finalClock) :
      Plan timing env limit active before clock ops final after finalClock
  | internal {front rest before after clock finalClock ops final}
      (cursor : Cursor timing env) (op : SysOp) (todo : List SysOp)
      (next : cursor.todo = op :: todo)
      (capacity : CallMemory.demand before ≤ limit)
      (later : clock ≤ op.startAt.toNs env)
      (tail : Plan timing env limit (front ++ cursor.advance op todo next :: rest)
        before (op.startAt.toNs env) ops final after finalClock) :
      Plan timing env limit (front ++ cursor :: rest) before clock (op :: ops)
        final after finalClock
  | leave {front rest before middle after clock finalClock ops final}
      (cursor : Cursor timing env) (finished : cursor.todo = [])
      (accepted : CallMemory.step timing env before
        (.leave cursor.id cursor.contract.summary) = some middle)
      (tail : Plan timing env limit (front ++ rest) middle clock ops final after finalClock) :
      Plan timing env limit (front ++ cursor :: rest) before clock ops final after finalClock

theorem matching_append {α β : Type} {relation : α → β → Prop}
    {a b : List α} {c d : List β}
    (first : List.Forall₂ relation a c) (second : List.Forall₂ relation b d) :
    List.Forall₂ relation (a ++ b) (c ++ d) := by
  induction first with
  | nil => exact second
  | cons head tail ih => exact .cons head ih

theorem matching_nil {α β : Type} {relation : α → β → Prop} {items : List β}
    (matching : List.Forall₂ relation [] items) : items = [] := by
  cases matching
  rfl

theorem matching_split {α β : Type} {relation : α → β → Prop}
    {front rest : List α} {item : α} {items : List β}
    (matching : List.Forall₂ relation (front ++ item :: rest) items) :
    ∃ left value right, items = left ++ value :: right ∧
      List.Forall₂ relation front left ∧ relation item value ∧
      List.Forall₂ relation rest right := by
  induction front generalizing items with
  | nil =>
    cases matching with
    | cons matched tail => exact ⟨[], _, _, rfl, .nil, matched, tail⟩
  | cons head front ih =>
    cases matching with
    | cons matched tail =>
      obtain ⟨left, value, right, equal, first, atValue, last⟩ := ih tail
      exact ⟨_ :: left, value, right, by simp [equal], .cons matched first, atValue, last⟩

/-- Arbitrarily many entries, internal/caller steps, and returns need no supplied intermediate
physical states. The resulting peak includes the incoming historical peak. -/
theorem Plan.execute {timing : SysParams} {env : String → Nat} {limit : Nat}
    {active final : List (Cursor timing env)} {before after : CallMemory.State}
    {clock finalClock : Nat} {ops : List SysOp}
    (plan : Plan timing env limit active before clock ops final after finalClock)
    {physical : Ledger} (snapshot : ReadySnapshot before physical)
    (matching : List.Forall₂ Running active snapshot.locals)
    (coherent : Coherent snapshot) (separated : Separated before)
    (locked : CallBorrowedLocks.Locked before) (atClock : physical.lastStart = clock) :
    ∃ output : Ledger, ∃ result : ReadySnapshot after output,
      run timing env ops physical = some output ∧
      List.Forall₂ Running final result.locals ∧ Coherent result ∧ Separated after ∧
      CallBorrowedLocks.Locked after ∧ output.lastStart = finalClock ∧
      output.peak ≤ max physical.peak limit := by
  induction plan generalizing physical with
  | nil =>
    exact ⟨physical, snapshot, rfl, matching, coherent, separated, locked, atClock,
      Nat.le_max_left _ _⟩
  | caller accepted capacity later tail ih =>
    obtain ⟨middle, ran, locals, coherentNext, separatedNext, lockedNext, bound⟩ :=
      CallCallerSnapshot.step_preserves snapshot coherent separated locked accepted
        (atClock ▸ later)
    obtain ⟨output, result, executed, matched, coherentFinal, separatedFinal, lockedFinal,
      clockFinal, boundFinal⟩ := ih middle (locals ▸ matching) coherentNext separatedNext
      lockedNext rfl
    refine ⟨output, result, ?_, matched, coherentFinal, separatedFinal, lockedFinal, clockFinal, ?_⟩
    · simp only [run, ran, Option.bind_some]; exact executed
    · exact boundFinal.trans (max_le (bound.trans (max_le_max_left _ capacity))
        (Nat.le_max_right _ _))
  | enter id contract accepted later tail ih =>
    obtain ⟨callee, middle, admitted, progress, locals, _, coherentNext, separatedNext,
      lockedNext⟩ := enter_progress id contract.storage contract.memory snapshot coherent
        separated locked accepted (atClock ▸ later)
    apply ih middle ?_ coherentNext separatedNext lockedNext atClock
    rw [locals]
    exact matching_append matching (.cons ⟨callee.localState, admitted, progress⟩ .nil)
  | internal cursor op todo next capacity later tail ih =>
    obtain ⟨front, callee, rest, decomposition, first, running, last⟩ := matching_split matching
    obtain ⟨entry, admitted, progress⟩ := running
    have pending : Progress cursor.id cursor.contract.storage cursor.contract.memory
        entry cursor.done (op :: todo) callee := next ▸ progress
    obtain ⟨newCallee, middle, advanced, ran, locals, _, coherentNext, bound⟩ :=
      pending.global_next cursor.contract.physicalBound admitted snapshot coherent separated locked
        decomposition (atClock ▸ later)
    obtain ⟨output, result, executed, matchedFinal, coherentFinal, separatedFinal, lockedFinal,
      clockFinal, boundFinal⟩ := ih middle (by
        rw [locals]
        exact matching_append first (.cons ⟨entry, admitted, advanced⟩ last))
          coherentNext separated locked rfl
    refine ⟨output, result, ?_, matchedFinal, coherentFinal, separatedFinal, lockedFinal,
      clockFinal, ?_⟩
    · simp only [run, ran, Option.bind_some]; exact executed
    · exact boundFinal.trans (max_le (bound.trans (max_le_max_left _ capacity))
        (Nat.le_max_right _ _))
  | leave cursor finished accepted tail ih =>
    obtain ⟨front, callee, rest, decomposition, first, running, last⟩ := matching_split matching
    obtain ⟨entry, admitted, progress⟩ := running
    have completed : Progress cursor.id cursor.contract.storage cursor.contract.memory
        entry cursor.done [] callee := finished ▸ progress
    obtain ⟨middle, locals, _, coherentNext, separatedNext, lockedNext⟩ :=
      completed.global_return admitted snapshot coherent separated locked decomposition accepted
    apply ih middle ?_ coherentNext separatedNext lockedNext atClock
    rw [locals]
    exact matching_append first last

#verify_clean matching_append
#verify_clean matching_nil
#verify_clean matching_split
#verify_clean Plan.execute

/-- Canonical root ownership contains persistent data exactly once and no active private frame. -/
def initial_snapshot (inputs : List Key) :
    ReadySnapshot (CallMemory.initial inputs) (Lifetimes.initial inputs) := by
  refine ⟨[], rfl, (Lifetimes.initial inputs).live, List.Perm.refl _, ?_, ?_⟩
  · intro lease member
    exact ⟨lease, member, rfl, Nat.le_refl _⟩
  · simp [owned]

/-- A closed plan constructs the whole physical run from data ownership and local contracts.
All outputs are transferred back to the final caller ledger, without duplicate allocations. -/
theorem Plan.from_initial {timing : SysParams} {env : String → Nat} {limit : Nat}
    {inputs : List Key} {after : CallMemory.State} {clock : Nat} {ops : List SysOp}
    (plan : Plan timing env limit [] (CallMemory.initial inputs) 0 ops [] after clock)
    (unique : Lifetimes.unique inputs = true) :
    ∃ output, run timing env ops (Lifetimes.initial inputs) = some output ∧
      output.peak ≤ max inputs.length limit ∧
      (output.live.map Lease.key).Perm (after.outside.live.map Lease.key) ∧
      after.frames = [] := by
  obtain ⟨output, result, ran, matched, _, _, _, _, bound⟩ := plan.execute
    (initial_snapshot inputs) .nil (by intro callee member; cases member)
    (initial_separated inputs (of_decide_eq_true unique))
    (CallBorrowedLocks.initial_locked inputs) rfl
  have empty : result.locals = [] := matching_nil matched
  have ownership := result.toSnapshot.ownership
  have frames := result.frames
  simp only [empty, List.map_nil] at frames
  change (output.live.map Lease.key).Perm
    (after.outside.live.map Lease.key ++
    result.locals.flatMap LocalSnapshot.privateKeys) at ownership
  simp only [empty, List.flatMap_nil, List.append_nil] at ownership
  exact ⟨output, ran, bound, ownership, frames⟩

#verify_clean initial_snapshot
#verify_clean Plan.from_initial
end FormalRV.QParamSpecSys.CallMixedExecution
