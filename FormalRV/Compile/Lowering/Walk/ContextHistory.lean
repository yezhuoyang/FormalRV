import FormalRV.Compile.Lowering.Walk.Local.LocalGuardContext

/-!
# Relative histories between compiler contexts

This module defines compositional differences between compiler contexts: a `History` contains only new writes,
in newest-first execution order, and `Valid`, `Relates`, `Delta` and `Branches` relate two contexts and their
cursors. Unlike an absolute tracking invariant, this interface fixes the incoming map and ledger, so a callee
cannot manufacture or replace the caller's history. Reservation is deliberately separate: a skipped guard has
empty writes and nonempty capacity. `refl`, `trans`, `step`, `close_taken` and `close_skipped` compose and
close the histories.
-/

namespace FormalRV.Compile.ContextHistory

open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open LocalLowering (State)

structure History where
  ports : List (SymbolicPorts.Export × List PortHistory.Write) := []
  records : List (SymbolicRecordLookup.Entry × Bool) := []

structure Valid (env : Environment) (family : String) (history : History) : Prop where
  ports : ∀ item ∈ history.ports, SymbolicPorts.Represents env family item.1 item.2
  records : ∀ item ∈ history.records, item.1.certain = true → item.2 = true

structure Relates (env : Environment) (before after : State) (input output : Cursor)
    (history : History) : Prop where
  valid : Valid env input.family history
  ports : after.bindings.ports = history.ports.map Prod.fst ++ before.bindings.ports
  records : after.bindings.records = history.records.map Prod.fst ++ before.bindings.records
  family : output.family = input.family
  addressing : output.addressing = { input.addressing with
    ancilla := PortHistory.apply (SymbolicPorts.history history.ports) input.addressing.ancilla }
  ledger : output.records =
    RecordLedger.apply (SymbolicRecordLookup.history env history.records) input.records

def Delta (env : Environment) (before after : State) (input output : Cursor) : Prop :=
  ∃ history, Relates env before after input output history

def Branches (env : Environment) (before after : State) (inputs outputs : List Cursor) : Prop :=
  ∀ output ∈ outputs, ∃ input ∈ inputs, Delta env before after input output

theorem refl (env : Environment) (state : State) (cursor : Cursor) :
    Delta env state state cursor cursor :=
  ⟨{}, ⟨⟨by simp, by simp⟩, rfl, rfl, rfl, rfl, rfl⟩⟩

def History.append (newer older : History) : History :=
  ⟨newer.ports ++ older.ports, newer.records ++ older.records⟩

theorem trans (left : Delta env before middle input intermediate)
    (right : Delta env middle after intermediate output) : Delta env before after input output := by
  obtain ⟨a, ha⟩ := left
  obtain ⟨b, hb⟩ := right
  refine ⟨b.append a, ⟨⟨?_, ?_⟩, ?_, ?_, hb.family.trans ha.family, ?_, ?_⟩⟩
  · intro item member
    rcases List.mem_append.mp member with member | member
    · simpa only [ha.family] using! hb.valid.ports item member
    · exact ha.valid.ports item member
  · intro item member
    rcases List.mem_append.mp member with member | member
    · exact hb.valid.records item member
    · exact ha.valid.records item member
  · simp only [History.append, List.map_append, List.append_assoc, hb.ports, ha.ports]
  · simp only [History.append, List.map_append, List.append_assoc, hb.records, ha.records]
  · rw [hb.addressing, ha.addressing]
    simp only [History.append, SymbolicPorts.history, List.flatMap_append, PortHistory.apply_append]
  · rw [hb.ledger, ha.ledger]
    simp only [History.append, SymbolicRecordLookup.history, List.flatMap_append,
      RecordLedger.apply_append]

theorem Branches.refl (env : Environment) (state : State) (inputs : List Cursor) :
    Branches env state state inputs inputs :=
  fun cursor member ↦ ⟨cursor, member, ContextHistory.refl env state cursor⟩

theorem Branches.trans (left : Branches env before middle inputs intermediates)
    (right : Branches env middle after intermediates outputs) :
    Branches env before after inputs outputs := by
  intro output member
  obtain ⟨intermediate, hi, hr⟩ := right output member
  obtain ⟨input, member, hl⟩ := left intermediate hi
  exact ⟨input, member, ContextHistory.trans hl hr⟩

theorem step (cfg : LocalLowering.Config) (env : Environment) (state : State)
    (cursor : Cursor) (reserved : env.eval state.bindings.next = cursor.reserved)
    (op : LocalLowering.Op) :
    Delta env state (LocalLowering.next cfg state op) cursor
      (LocalLowering.update cfg env state op cursor) := by
  cases op with
  | prepare species source =>
      let actual := PortPreparation.actual env cursor.family true true source state.bindings.next
        (PreparationExecution.arity species)
      refine ⟨⟨actual, []⟩, ⟨⟨PortPreparation.represented _ _ _ _ _ _ _ (by simp),
        by simp⟩, ?_, rfl, rfl, ?_, rfl⟩⟩
      · simp only [actual, PortPreparation.shape]
        rfl
      · have ports := PortHistory.prepare cursor true species (env.eval source)
        rw [← reserved, ← PortPreparation.writes env cursor.family true true source
          state.bindings.next] at ports
        change (cursor.prepare true species (env.eval source)).addressing = _
        have eta : (cursor.prepare true species (env.eval source)).addressing =
            { cursor.addressing with ancilla :=
              (cursor.prepare true species (env.eval source)).addressing.ancilla } := rfl
        rw [eta, ports]
  | measure factors reg source =>
      refine ⟨⟨[], [(⟨reg, source, LocalLowering.recordBand cfg state, true⟩, true)]⟩,
        ⟨⟨by simp, by simp⟩, rfl, rfl, rfl, rfl, rfl⟩⟩
  | frame factors | conditional band factors | rotation spec =>
      exact ⟨{}, ⟨⟨by simp, by simp⟩, rfl, rfl, rfl, rfl, rfl⟩⟩

def History.weaken (history : History) : History :=
  ⟨history.ports.map (fun item ↦ (GuardExports.port item.1, item.2)),
    history.records.map (fun item ↦ (GuardExports.record item.1, item.2))⟩

theorem close_taken (inside : Delta env before after input output) :
    Delta env before (LocalLowering.closeGuard before after) input output := by
  obtain ⟨history, h⟩ := inside
  refine ⟨history.weaken, ⟨⟨?_, ?_⟩, ?_, ?_, h.family, ?_, ?_⟩⟩
  · intro item member
    change item ∈ history.ports.map _ at member
    obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
    exact GuardExports.port_represents (h.valid.ports original originalMember)
  · intro item member
    obtain ⟨original, member, rfl⟩ := List.mem_map.mp member
    simp [GuardExports.record]
  · simpa only [History.weaken, List.map_map, Function.comp_def] using!
      LocalLowering.close_ports h.ports
  · simpa only [History.weaken, List.map_map, Function.comp_def] using!
      LocalLowering.close_records h.records
  · simpa only [History.weaken, SymbolicPorts.history, List.flatMap_map,
      Function.comp_def] using! h.addressing
  · simpa only [History.weaken, SymbolicRecordLookup.history, List.flatMap_map,
      Function.comp_def, SymbolicRecordLookup.writes, GuardExports.record] using! h.ledger

theorem close_skipped (growth : LocalLowering.Growth env before result) (input : Cursor)
    (count : Nat) : Delta env before (LocalLowering.closeGuard before result.after) input
      (DynamicPreparationMatch.reserve input count) := by
  obtain ⟨ports, hp⟩ := growth.ports
  obtain ⟨records, hr⟩ := growth.records
  refine ⟨⟨ports.map (fun e ↦ (GuardExports.port e, [])),
    records.map (fun e ↦ (GuardExports.record e, false))⟩, ⟨⟨?_, ?_⟩, ?_, ?_, rfl, ?_, ?_⟩⟩
  · intro item member
    obtain ⟨entry, _, rfl⟩ := List.mem_map.mp member
    exact GuardExports.port_empty entry
  · intro item member
    obtain ⟨entry, _, rfl⟩ := List.mem_map.mp member
    simp [GuardExports.record]
  · simpa only [List.map_map, Function.comp_def] using! LocalLowering.close_ports hp
  · simpa only [List.map_map, Function.comp_def] using! LocalLowering.close_records hr
  · simp [SymbolicPorts.history, List.flatMap_map, PortHistory.apply,
      DynamicPreparationMatch.reserve]
    have empty : ports.flatMap (fun _ ↦ ([] : List PortHistory.Write)) = [] := by
      induction ports <;> simp_all
    rw [empty]
    rfl
  · simp [SymbolicRecordLookup.history, List.flatMap_map, SymbolicRecordLookup.writes,
      RecordLedger.apply, DynamicPreparationMatch.reserve]
    have empty : records.flatMap (fun _ ↦ ([] : List RecordLedger.Write)) = [] := by
      induction records <;> simp_all
    rw [empty]
    rfl

#verify_clean refl
#verify_clean trans
#verify_clean Branches.refl
#verify_clean Branches.trans
#verify_clean step
#verify_clean close_taken
#verify_clean close_skipped

end FormalRV.Compile.ContextHistory
