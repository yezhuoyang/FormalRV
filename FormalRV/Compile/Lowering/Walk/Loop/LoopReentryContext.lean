import FormalRV.Compile.Lowering.Walk.Effect.EffectLoopEntry
import FormalRV.Compile.Lowering.Walk.Hierarchical.HierarchicalSparse

/-!
# Imported bindings restored at a loop boundary

This module restores imported bindings at a loop boundary while retaining the actual cursor's
allocation history. `entry` masks potentially written bindings, and the next slot supplies all four
resource floors (`restore`, `initial`, `branches`); `entry_idempotent` shows that reusing a masked
entry cannot weaken imports a second time. This result does not transport the loop binder or
relocate a body into its reserved slot.
-/

namespace FormalRV.Compile.LoopReentryContext

open FormalRV.QParamPPM
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open LocalLowering (Config State bases)
open HierarchicalLowering (SparseInvariant staticCursor)
open SourceEffects (Flags Keeps Branches)

def entry (effects : Flags) (imports position : State) : State :=
  { position with bindings := { position.bindings with
    ports := EffectLoopEntry.ports effects imports.bindings.ports
    records := imports.bindings.records.map (EffectLoopEntry.record effects) } }

/-- Entry reconstruction changes the symbolic imports, never the executed cursor or its log. -/
theorem restore (cfg : Config) (env : Environment) (ctx : Instrument.Context)
    (effects : Flags) (imports allocated position : State) (input output : Cursor)
    (incoming : SparseInvariant cfg env ctx imports input)
    (exiting : SparseInvariant cfg env ctx allocated output)
    (kept : Keeps effects input.matching output.matching)
    (ordered : ReservationTraversal.Ordered (bases env allocated) (bases env position)) :
    SparseInvariant cfg env ctx (entry effects imports position) output := by
  refine ⟨exiting.bound.trans ordered.2.2.2, ?_⟩
  refine ⟨⟨⟨exiting.exact.bindings.scope.scalars, exiting.exact.bindings.scope.arrays,
    exiting.exact.bindings.scope.placement, ?_⟩, ?_, rfl⟩,
    exiting.exact.family, exiting.exact.dataFamily, ?_, ?_, ?_, ?_, exiting.exact.names⟩
  · have branches : Branches effects [input] [output] := by
      intro cursor member
      have equal := List.mem_singleton.mp member
      subst cursor
      exact ⟨input, by simp, kept⟩
    exact EffectLoopEntry.preserved_ports env effects imports.bindings.ports branches
      (by intro cursor member; obtain rfl := List.mem_singleton.mp member
          exact incoming.exact.bindings.scope.ports) output (by simp)
  · exact EffectLoopEntry.reenter_records env effects imports.bindings.records input output
      kept incoming.exact.bindings.records
  · intro pair member
    exact (exiting.exact.recordCeiling pair member).trans ordered.2.1
  · intro pair member
    exact (exiting.exact.physicalFloor pair member).trans ordered.1
  · intro pair member
    exact (exiting.exact.syndromeFloor pair member).trans ordered.2.2.1
  · intro pair member
    exact (exiting.exact.recordFloor pair member).trans ordered.2.1

/-- Mask the first iteration's imports with the same rule used for later re-entry. -/
theorem initial (cfg : Config) (env : Environment) (ctx : Instrument.Context)
    (effects : Flags) (imports : State) (cursor : Cursor)
    (valid : SparseInvariant cfg env ctx imports cursor) :
    SparseInvariant cfg env ctx (entry effects imports imports) cursor :=
  restore cfg env ctx effects imports imports imports cursor cursor valid valid
    (Keeps.refl effects cursor.matching) (ReservationTraversal.Ordered.refl _)

/-- Every exit branch recovers its own imported bindings and keeps its own allocation history. -/
theorem branches (cfg : Config) (env : Environment) (ctx : Instrument.Context)
    (effects : Flags) (imports allocated position : State) (before after : List Cursor)
    (incoming : ∀ c ∈ before, SparseInvariant cfg env ctx imports c)
    (exiting : ∀ c ∈ after, SparseInvariant cfg env ctx allocated c)
    (kept : Branches effects before after)
    (ordered : ReservationTraversal.Ordered (bases env allocated) (bases env position)) :
    ∀ c ∈ after, SparseInvariant cfg env ctx (entry effects imports position) c := by
  intro output member
  obtain ⟨input, inputMember, keeps⟩ := kept output member
  exact restore cfg env ctx effects imports allocated position input output
    (incoming input inputMember) (exiting output member) keeps ordered

theorem port_twice (item : SymbolicPorts.Export) :
    LoopEntry.port (LoopEntry.port item) = LoopEntry.port item := by cases item <;> rfl

theorem record_twice (effects : Flags) (item : SymbolicRecordLookup.Entry) :
    EffectLoopEntry.record effects (EffectLoopEntry.record effects item) =
      EffectLoopEntry.record effects item := by
  cases written : effects.record item.reg <;>
    simp [EffectLoopEntry.record, written, LoopEntry.record]

/-- Reusing a masked entry on later iterations cannot weaken imports a second time. -/
theorem entry_idempotent (effects : Flags) (imports previous position : State) :
    entry effects (entry effects imports previous) position = entry effects imports position := by
  cases written : effects.ports <;>
    simp [entry, EffectLoopEntry.ports, written, List.map_map, Function.comp_def,
      port_twice, record_twice]

#verify_clean port_twice
#verify_clean record_twice
#verify_clean entry_idempotent
#verify_clean restore
#verify_clean initial
#verify_clean branches

end FormalRV.Compile.LoopReentryContext
