import FormalRV.QParamSpecSys.Execution.ProtocolInterleaving
import FormalRV.QParamSpecSys.Execution.ProtocolHistory

/-! Compose local protocol contracts while the set of active scopes changes. Boundaries transfer
the exact records and routes, including their readiness and decoded status. Internal steps consume
the next operation of a certified local continuation. No global protocol run is a premise.
-/
namespace FormalRV.QParamSpecSys.MixedProtocolExecution
open FormalRV.System.SysProg Protocol ProtocolFraming ProtocolInterleaving
set_option autoImplicit false

structure Cursor (timing : SysParams) (env : String → Nat) where
  state : State
  pending : List SysOp
  target : State
  certified : run timing env pending state = some target

theorem Cursor.next {timing : SysParams} {env : String → Nat}
    (cursor : Cursor timing env) {op : SysOp} {todo : List SysOp}
    (next : cursor.pending = op :: todo) :
    step timing env cursor.state op = some (advance timing env cursor.state op) ∧
    run timing env todo (advance timing env cursor.state op) = some cursor.target := by
  have accepted := cursor.certified
  rw [next, run] at accepted
  obtain ⟨middle, stepped, remaining⟩ := Option.bind_eq_some_iff.mp accepted
  have exactMiddle := step_eq_advance stepped
  exact ⟨exactMiddle ▸ stepped, exactMiddle ▸ remaining⟩

def Cursor.advance {timing : SysParams} {env : String → Nat}
    (cursor : Cursor timing env) (op : SysOp) (todo : List SysOp)
    (next : cursor.pending = op :: todo) : Cursor timing env :=
  ⟨Protocol.advance timing env cursor.state op, todo, cursor.target, (cursor.next next).2⟩

/-- Reuse the continuation proof when earlier scopes contribute route tokens. The resulting
target retains exactly the historical routes not invalidated by this continuation. -/
def Cursor.withExtraRoutes {timing : SysParams} {env : String → Nat}
    (cursor : Cursor timing env) (extra : List Route) : Cursor timing env :=
  let foreign : State := ⟨[], extra, 0⟩
  ⟨framed foreign cursor.state, cursor.pending,
    framed (ProtocolHistory.retained env cursor.pending foreign) cursor.target,
    ProtocolHistory.run_history cursor.certified
      (by simp [ProtocolHistory.RecordsSeparate, foreign])⟩

def aggregate {timing : SysParams} {env : String → Nat}
    (cursors : List (Cursor timing env)) : State :=
  ⟨cursors.flatMap (fun c ↦ c.state.records), cursors.flatMap (fun c ↦ c.state.routes), 0⟩

def pending {timing : SysParams} {env : String → Nat}
    (cursors : List (Cursor timing env)) : List SysOp := cursors.flatMap Cursor.pending

/-- Entry/return repartitioning preserves full tokens, not just record names or qubit counts.
A resumed continuation is certified against its actual transferred input state. Source control
flow is bound to the executed `ops` separately; this relation certifies only protocol transfer. -/
structure Transfer {timing : SysParams} {env : String → Nat}
    (before after : List (Cursor timing env)) : Prop where
  records : (aggregate before).records.Perm (aggregate after).records
  routes : (aggregate before).routes.Perm (aggregate after).routes

inductive Plan (timing : SysParams) (env : String → Nat) :
    List (Cursor timing env) → Nat → List SysOp → List (Cursor timing env) → Nat → Prop
  | nil {parts clock} : Plan timing env parts clock [] parts clock
  | boundary {before middle after clock finalClock ops}
      (transfer : Transfer before middle)
      (tail : Plan timing env middle clock ops after finalClock) :
      Plan timing env before clock ops after finalClock
  | internal {front rest after clock finalClock ops}
      (cursor : Cursor timing env) (op : SysOp) (todo : List SysOp)
      (next : cursor.pending = op :: todo)
      (separate : Separate env (aggregate (front ++ rest)) op)
      (later : clock ≤ op.startAt.toNs env)
      (tail : Plan timing env (front ++ cursor.advance op todo next :: rest)
        (op.startAt.toNs env) ops after finalClock) :
      Plan timing env (front ++ cursor :: rest) clock (op :: ops) after finalClock

theorem aggregate_split {timing : SysParams} {env : String → Nat}
    (front rest : List (Cursor timing env)) (cursor : Cursor timing env) :
    (aggregate (front ++ cursor :: rest)).records.Perm
      ((aggregate (front ++ rest)).records ++ cursor.state.records) ∧
    (aggregate (front ++ cursor :: rest)).routes.Perm
      ((aggregate (front ++ rest)).routes ++ cursor.state.routes) := by
  constructor
  · simpa [aggregate, List.append_assoc] using
      (List.perm_append_comm : cursor.state.records ++ (aggregate rest).records |>.Perm
        ((aggregate rest).records ++ cursor.state.records)).append_left (aggregate front).records
  · simpa [aggregate, List.append_assoc] using
      (List.perm_append_comm : cursor.state.routes ++ (aggregate rest).routes |>.Perm
        ((aggregate rest).routes ++ cursor.state.routes)).append_left (aggregate front).routes

/-- Arbitrarily many overlapping local continuations and exact entry/return transfers construct
the canonical global protocol run. Foreign records and routes cannot be consumed by an opaque step.
-/
theorem Plan.execute {timing : SysParams} {env : String → Nat}
    {before after : List (Cursor timing env)} {clock finalClock : Nat} {ops : List SysOp}
    (plan : Plan timing env before clock ops after finalClock) {global : State}
    (records : global.records.Perm (aggregate before).records)
    (routes : global.routes.Perm (aggregate before).routes) (atClock : global.lastStart = clock) :
    ∃ output, run timing env ops global = some output ∧
      output.records.Perm (aggregate after).records ∧
      output.routes.Perm (aggregate after).routes ∧ output.lastStart = finalClock := by
  induction plan generalizing global with
  | nil => exact ⟨global, rfl, records, routes, atClock⟩
  | boundary transfer tail ih =>
    exact ih (records.trans transfer.records) (routes.trans transfer.routes) atClock
  | @internal front rest after clock finalClock ops cursor op todo next separate later tail ih =>
    have incoming := aggregate_split front rest cursor
    have placed := step_in_partition (cursor.next next).1 separate
      (records.trans incoming.1) (routes.trans incoming.2) (atClock ▸ later)
    have outgoing := aggregate_split front rest (cursor.advance op todo next)
    obtain ⟨output, ran, finalRecords, finalRoutes, finalTime⟩ := ih
      (placed.2.1.trans outgoing.1.symm) (placed.2.2.trans outgoing.2.symm) rfl
    exact ⟨output, by simp only [run, placed.1, Option.bind_some]; exact ran,
      finalRecords, finalRoutes, finalTime⟩

structure Choice {timing : SysParams} {env : String → Nat}
    (parts : List (Cursor timing env)) (op : SysOp) where
  front : List (Cursor timing env)
  cursor : Cursor timing env
  rest : List (Cursor timing env)
  partition : parts = front ++ cursor :: rest
  next : cursor.pending = op :: cursor.pending.tail

def choose {timing : SysParams} {env : String → Nat} (op : SysOp) :
    (parts : List (Cursor timing env)) → Option (Choice parts op)
  | [] => none
  | cursor :: rest =>
    if next : cursor.pending = op :: cursor.pending.tail then
      some ⟨[], cursor, rest, rfl, next⟩
    else do
      let found ← choose op rest
      return ⟨cursor :: found.front, found.cursor, found.rest,
        by simp [found.partition], found.next⟩

structure Built (timing : SysParams) (env : String → Nat)
    (parts : List (Cursor timing env)) (clock : Nat) (ops : List SysOp) where
  final : List (Cursor timing env)
  finalClock : Nat
  plan : Plan timing env parts clock ops final finalClock

theorem reindex {timing : SysParams} {env : String → Nat}
    {a b final : List (Cursor timing env)} {clock finalClock : Nat} {ops : List SysOp}
    (equal : a = b) (plan : Plan timing env b clock ops final finalClock) :
    Plan timing env a clock ops final finalClock := by
  subst b
  exact plan

/-- Local certification is reusable by callers; it is distinct from global execution. -/
def certifyLocal (timing : SysParams) (env : String → Nat) (ops : List SysOp) (state : State) :
    Option (Cursor timing env) :=
  match accepted : run timing env ops state with
  | none => none
  | some target => some ⟨state, ops, target, accepted⟩

structure Prepared {timing : SysParams} {env : String → Nat}
    (parts : List (Cursor timing env)) where
  updated : List (Cursor timing env)
  transfer : Transfer parts updated

/-- Move exactly the foreign route tokens that this instruction invalidates into its local scope.
They are not deleted at the boundary. Every affected continuation is re-certified with its actual
remaining tokens; a future use of a removed route therefore causes rejection. Records stay put. -/
def prepareRoutes (timing : SysParams) (env : String → Nat)
    {parts : List (Cursor timing env)} {op : SysOp} (found : Choice parts op) :
    Option (Prepared parts) := do
  let invalid := fun route : Route ↦ route.keys.any (invalidates env op).contains
  let transferred := (aggregate (found.front ++ found.rest)).routes.filter invalid
  let repair := fun cursor : Cursor timing env ↦ certifyLocal timing env cursor.pending
    {cursor.state with routes := cursor.state.routes.filter (fun route ↦ !invalid route)}
  let front ← found.front.mapM repair
  let current := found.cursor.withExtraRoutes transferred
  let rest ← found.rest.mapM repair
  let updated := front ++ current :: rest
  if records : (aggregate parts).records.Perm (aggregate updated).records then
    if routes : (aggregate parts).routes.Perm (aggregate updated).routes then
      return ⟨updated, ⟨records, routes⟩⟩
    else none
  else none

/-- Weave already certified local continuations into a supplied physical ordering. This performs
only finite separation/order checks; it does not run the global protocol interpreter. -/
instance separateDecidable (env : String → Nat) (foreign : State) (op : SysOp) :
    Decidable (Separate env foreign op) := by
  unfold Separate
  infer_instance

def weave (timing : SysParams) (env : String → Nat) : (ops : List SysOp) →
    (parts : List (Cursor timing env)) → (clock : Nat) → Option (Built timing env parts clock ops)
  | [], parts, clock => some ⟨parts, clock, .nil⟩
  | op :: ops, parts, clock => do
    let original ← choose op parts
    let prepared ← if Separate env (aggregate (original.front ++ original.rest)) op then
      some (⟨parts, ⟨List.Perm.refl _, List.Perm.refl _⟩⟩ : Prepared parts)
      else prepareRoutes timing env original
    let found ← choose op prepared.updated
    if separate : Separate env (aggregate (found.front ++ found.rest)) op then
      if later : clock ≤ op.startAt.toNs env then do
        let result ← weave timing env ops
          (found.front ++ found.cursor.advance op found.cursor.pending.tail found.next :: found.rest)
          (op.startAt.toNs env)
        return ⟨result.final, result.finalClock, .boundary prepared.transfer (reindex found.partition
          (.internal found.cursor op found.cursor.pending.tail found.next separate later result.plan))⟩
      else none
    else none

theorem complete_of_records_perm {a b : State} (records : a.records.Perm b.records) :
    complete a = complete b := records.all_eq

#verify_clean Cursor.next
#verify_clean Cursor.withExtraRoutes
#verify_clean aggregate_split
#verify_clean Plan.execute
#verify_clean weave
#verify_clean prepareRoutes
#verify_clean complete_of_records_perm
end FormalRV.QParamSpecSys.MixedProtocolExecution
