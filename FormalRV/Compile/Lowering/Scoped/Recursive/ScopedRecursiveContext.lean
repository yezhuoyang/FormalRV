import FormalRV.Compile.Lowering.Scoped.ScopedLoweringBounds
import FormalRV.Compile.Lowering.Walk.FamilySparseContext

/-!
# Scoped exports and allocation envelope of recursive lowering

Accepted recursive lowering constructs its scoped exports and allocation envelope. `lower` produces a `Result`
from a caller state, with `entry` and `finish` moving between scoped and local states and `Result.state` the
returned state. Incoming origin tags and record families survive; only newly generated ports receive the
current lexical depth (`ports_erase`, `Result.ports`, `records_prepend`, `records_return`).
`Result.allocated`, `Result.sparse`, `Result.decoding` and `Result.correct` give the allocation, sparse replay
and decoding facts. The underlying walk refuses general loops and retained calls.
-/

namespace FormalRV.Compile.ScopedRecursiveContext

open FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedAllocationContext (State Allocated)

def entry (caller : State) (position : LocalLowering.State) : LocalLowering.State :=
  { position with bindings := { position.bindings with
    ports := ScopedPortRelocation.erase caller.ports
    next := caller.next } }

def finish (caller : State) (depth : Nat) (before after : LocalLowering.State) : State :=
  { ports := (ChoiceContext.ports before after).map (fun e ↦ ⟨e, depth⟩) ++ caller.ports
    records := (ChoiceContext.records before after).map .scalar ++ caller.records
    next := after.bindings.next
    ledger := ⟨depth, ⟨caller.next, after.bindings.next⟩⟩ :: caller.ledger }

structure Result (cfg : LocalLowering.Config) (caller : State) (position : LocalLowering.State)
    (serial : Nat) (program : QParamPPMAST) where
  body : RecursiveChoice.Result
  accepted : RecursiveChoice.lower cfg (entry caller position) serial program = .ok body

def lower (cfg : LocalLowering.Config) (caller : State) (position : LocalLowering.State)
    (serial : Nat) (program : QParamPPMAST) :
    Except Unit (Result cfg caller position serial program) :=
  match accepted : RecursiveChoice.lower cfg (entry caller position) serial program with
  | .error message => .error message
  | .ok body => .ok ⟨body, accepted⟩

def Result.state (result : Result cfg caller position serial program) (depth : Nat) : State :=
  finish caller depth (entry caller position) result.body.after

theorem acceptance (cfg : LocalLowering.Config) (caller : State) (position : LocalLowering.State)
    (serial : Nat) (program : QParamPPMAST) :
    (lower cfg caller position serial program).isOk =
      (RecursiveChoice.lower cfg (entry caller position) serial program).isOk := by
  unfold lower
  split <;> rename_i value equal <;> exact (congrArg Except.isOk equal).symm

theorem ports_erase (caller : State) (depth : Nat) (before after : LocalLowering.State)
    (imports : ScopedPortRelocation.erase caller.ports = before.bindings.ports)
    (growth : ∃ newer, after.bindings.ports = newer ++ before.bindings.ports) :
    ScopedPortRelocation.erase (finish caller depth before after).ports = after.bindings.ports := by
  obtain ⟨newer, shape⟩ := growth
  simp only [finish, ScopedPortRelocation.erase, List.map_append, List.map_map, Function.comp_def,
    List.map_id_fun']
  change ChoiceContext.ports before after ++ ScopedPortRelocation.erase caller.ports = _
  rw [ChoiceContext.ports_prefix shape, imports, shape]

theorem allocated (valid : Allocated env above depth caller) (before after : LocalLowering.State)
    (position : before.bindings.next = caller.next)
    (bounded : ScopedLoweringBounds.Bounded env before after)
    (ordered : env.eval before.bindings.next ≤ env.eval after.bindings.next) :
    Allocated env above depth (finish caller depth before after) := by
  refine ⟨?_, ?_, ?_⟩
  · intro source patch origin member
    rcases List.mem_append.mp member with member | member
    · obtain ⟨produced, present, equal⟩ := List.mem_map.mp member
      have sameEntry := congrArg ScopedPortRelocation.Export.entry equal
      have sameDepth := congrArg ScopedPortRelocation.Export.depth equal
      dsimp at sameEntry sameDepth
      subst produced
      have bounds := bounded source patch present
      refine ⟨⟨depth, ⟨caller.next, after.bindings.next⟩⟩, List.mem_cons_self, sameDepth, ?_⟩
      simpa only [position] using! bounds
    · obtain ⟨r, present, same, lower, upper⟩ := valid.covered source patch origin member
      exact ⟨r, List.mem_cons_of_mem _ present, same, lower, upper⟩
  · intro a ha b hb different region
    rcases List.mem_cons.mp ha with rfl | ha <;> rcases List.mem_cons.mp hb with rfl | hb
    · exact False.elim (different rfl)
    · exact Or.inr (valid.room b hb region.symm)
    · exact Or.inl (valid.room a ha region)
    · exact valid.separated a ha b hb different region
  · intro r member region
    rcases List.mem_cons.mp member with rfl | member
    · exact le_rfl
    · exact (valid.room r member region).trans (by simpa only [position] using! ordered)

theorem Result.allocated (result : Result cfg caller position serial program)
    (valid : Allocated env above depth caller) : Allocated env above depth (result.state depth) :=
  ScopedRecursiveContext.allocated valid _ _ rfl
    (ScopedLoweringBounds.accepted cfg env _ serial program result.body
    result.accepted) (RecursiveChoice.derive _ _ _ _ _ result.accepted |>.ordered env).2.2.2

theorem Result.ports (result : Result cfg caller position serial program) (depth : Nat) :
    ScopedPortRelocation.erase (result.state depth).ports = result.body.after.bindings.ports :=
  ports_erase caller depth _ _ rfl
    ((RecursiveChoice.derive _ _ _ _ _ result.accepted).growth ({} : Environment)).ports

theorem records_prepend (env : Environment) (older : List RecordFamilies.Export)
    (records : ExecutionSimulation.Records) (tracked : RecordFamilies.Tracks env older records)
    (newer : List (SymbolicRecordLookup.Entry × Bool))
    (known : ∀ item ∈ newer, item.1.certain = true → item.2 = true) :
    RecordFamilies.Tracks env (newer.map (fun item ↦ .scalar item.1) ++ older)
      (RecordLedger.apply (SymbolicRecordLookup.history env newer) records) := by
  induction newer with
  | nil => exact tracked
  | cons item rest ih =>
      have tail := ih (fun pair member ↦ known pair (List.mem_cons_of_mem _ member))
      have pushed := tail.push (entry := .scalar item.1) (taken := fun _ _ ↦ item.2)
        (known item List.mem_cons_self)
      simpa only [List.map_cons, List.cons_append, SymbolicRecordLookup.history,
        List.flatMap_cons, RecordLedger.apply_append, RecordFamilies.writes] using! pushed

theorem records_return (related : ContextHistory.Relates env before after input output history)
    (older : List RecordFamilies.Export) (tracked : RecordFamilies.Tracks env older input.records) :
    RecordFamilies.Tracks env ((ChoiceContext.records before after).map .scalar ++ older)
      output.records := by
  rw [ChoiceContext.records_prefix related.records, related.ledger]
  simpa only [List.map_map, Function.comp_def] using!
    records_prepend env older input.records tracked history.records related.valid.records

def Result.sparse (result : Result cfg caller position serial program) (depth : Nat) :
    FamilySparseContext.State :=
  FamilySparseContext.ofLocal result.body.after
    (ScopedPortRelocation.erase (result.state depth).ports) (result.state depth).records

noncomputable def Result.decoding (result : Result cfg caller position serial program)
    (env : Environment) (gadgets : List FormalRV.QParamQEC.Syntax.Gadget) (fuel : Nat) :
    TargetComposition.Derivation gadgets result.body.output.budget fuel
      (LocalLowering.targetContext cfg env) (result.body.output.program cfg).spine
      (result.body.output.tree cfg env) :=
  result.body.output.decoding cfg env gadgets fuel

theorem Result.correct (result : Result cfg caller position serial program)
    (env : Environment) (ctx : Instrument.Context) (depth above : Nat)
    (allocation : Allocated env above depth caller)
    (decls : List (String × String × Nat)) (gadgets : PPMGadgetEnv) (fuel : Nat)
    (before : List Cursor) (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : result.body.output.Conditions cfg env decls) (fresh : ChoiceSpine.Fresh env)
    (nonempty : before ≠ [])
    (valid : ∀ c ∈ before,
      HierarchicalLowering.SparseInvariant cfg env ctx (entry caller position) c)
    (records : ∀ c ∈ before, RecordFamilies.Tracks env caller.records c.records) :
    ∃ after, SparseReplay.Derivation cfg.code decls before
      (SourceExecution.expand gadgets fuel ctx program)
      (DynamicPreparationMatch.spine (result.body.output.tree cfg env)) after ∧
      Allocated env above depth (result.state depth) ∧
      (∀ c ∈ after, FamilySparseContext.Invariant cfg env ctx (result.sparse depth) c ∧
        ScopedAllocationContext.Invariant env ctx cfg.base above depth (result.state depth)
          (FamilySparseContext.staticCursor env (result.sparse depth) c)) ∧
      ContextHistory.Branches env (entry caller position) result.body.after before after := by
  obtain ⟨after, replay, validAfter, histories⟩ := RecursiveChoice.correct cfg
    (entry caller position) serial program result.body result.accepted env ctx decls gadgets
    fuel before positive rounds conditions fresh nonempty valid
  have allocatedAfter := result.allocated allocation
  refine ⟨after, replay, allocatedAfter, ?_, histories⟩
  intro c member
  obtain ⟨input, inputMember, history, related⟩ := histories c member
  have tracked := records_return related caller.records (records input inputMember)
  have joined : FamilySparseContext.Invariant cfg env ctx (result.sparse depth) c := by
    apply FamilySparseContext.join cfg env ctx result.body.after c (validAfter c member)
    · rw [result.ports depth]
      exact (validAfter c member).exact.bindings.scope.ports
    · exact tracked
  exact ⟨joined, ⟨joined.bindings, allocatedAfter⟩⟩

#verify_clean ports_erase
#verify_clean acceptance
#verify_clean allocated
#verify_clean Result.allocated
#verify_clean Result.ports
#verify_clean records_prepend
#verify_clean records_return
#verify_clean Result.correct
#verify_clean Result.decoding

end FormalRV.Compile.ScopedRecursiveContext
