import FormalRV.Compile.Lowering.Walk.ContextHistory
import FormalRV.Compile.Lowering.Walk.Hierarchical.HierarchicalSparse

/-!
# Compiler contexts at a parameter-choice exit

Parameter-choice exits retain the entry bindings in both arms and reserve disjoint bands. This module defines
the second arm's entry `secondEntry`, which starts after the first arm's bands with the original active
bindings, and the shared exit `join`. Only one arm contributes writes: `skipped` is the empty history of the
unselected arm, and `left_history`, `right_history` and `second_history` give the relative history of each
outcome. The shared exit weakens both new prefixes, matching the compiler's refusal to use an unresolved
conditional output as a definite producer.
-/

namespace FormalRV.Compile.ChoiceContext

open TranslationValidation (Environment)
open LocalLowering (Config State)
open GuardedPreparationCursor (Cursor)
open HierarchicalLowering (SparseInvariant staticCursor)
open ContextHistory (History Delta Relates)

def ports (before after : State) : List SymbolicPorts.Export :=
  after.bindings.ports.take (after.bindings.ports.length - before.bindings.ports.length)

def records (before after : State) : List SymbolicRecordLookup.Entry :=
  after.bindings.records.take (after.bindings.records.length - before.bindings.records.length)

/-- The second arm starts after the first arm's bands, with the original active bindings. -/
def secondEntry (before left : State) : State :=
  { left with bindings := { before.bindings with next := left.bindings.next } }

def join (before left right : State) : State :=
  { right with bindings := { right.bindings with
    ports := (ports before left).map GuardExports.port ++
      (ports before right).map GuardExports.port ++ before.bindings.ports
    records := (records before left).map GuardExports.record ++
      (records before right).map GuardExports.record ++ before.bindings.records } }

theorem ports_prefix (shape : after.bindings.ports = newer ++ before.bindings.ports) :
    ports before after = newer := by simp [ports, shape]

theorem records_prefix (shape : after.bindings.records = newer ++ before.bindings.records) :
    records before after = newer := by simp [records, shape]

def skipped (before after : State) : History :=
  ⟨(ports before after).map (fun e ↦ (GuardExports.port e, [])),
    (records before after).map (fun e ↦ (GuardExports.record e, false))⟩

theorem skipped_valid (env : Environment) (family : String) (before after : State) :
    ContextHistory.Valid env family (skipped before after) := by
  constructor
  · intro item member
    obtain ⟨entry, _, rfl⟩ := List.mem_map.mp member
    exact GuardExports.port_empty entry
  · intro item member
    obtain ⟨entry, _, rfl⟩ := List.mem_map.mp member
    simp [GuardExports.record]

theorem empty_flatMap (xs : List α) : xs.flatMap (fun _ ↦ ([] : List β)) = [] := by
  induction xs <;> simp_all

theorem skipped_ports (before after : State) :
    SymbolicPorts.history (skipped before after).ports = [] := by
  simp [skipped, SymbolicPorts.history, List.flatMap_map, empty_flatMap]

theorem skipped_records (env : Environment) (before after : State) :
    SymbolicRecordLookup.history env (skipped before after).records = [] := by
  simp [skipped, SymbolicRecordLookup.history, List.flatMap_map, SymbolicRecordLookup.writes,
    empty_flatMap]

theorem weaken_valid (valid : ContextHistory.Valid env family history) :
    ContextHistory.Valid env family history.weaken := by
  constructor
  · intro item member
    obtain ⟨entry, entryMember, rfl⟩ := List.mem_map.mp member
    exact GuardExports.port_represents (valid.ports entry entryMember)
  · intro item member
    obtain ⟨entry, _, rfl⟩ := List.mem_map.mp member
    simp [GuardExports.record]

theorem append_valid (left : ContextHistory.Valid env family a)
    (right : ContextHistory.Valid env family b) :
    ContextHistory.Valid env family (a.append b) := by
  constructor
  · intro item member
    rcases List.mem_append.mp member with member | member
    · exact left.ports item member
    · exact right.ports item member
  · intro item member
    rcases List.mem_append.mp member with member | member
    · exact left.records item member
    · exact right.records item member

theorem left_history (inside : Delta env before left input output) (right : State) :
    Delta env before (join before left right) input output := by
  obtain ⟨history, h⟩ := inside
  refine ⟨history.weaken.append (skipped before right), ⟨append_valid (weaken_valid h.valid)
    (skipped_valid env input.family before right), ?_, ?_, h.family, ?_, ?_⟩⟩
  · simp [join, ports_prefix h.ports, History.append, History.weaken, skipped,
      List.map_map, Function.comp_def, List.append_assoc]
  · simp [join, records_prefix h.records, History.append, History.weaken, skipped,
      List.map_map, Function.comp_def, List.append_assoc]
  · simpa only [History.append, SymbolicPorts.history, List.flatMap_append,
      show List.flatMap Prod.snd (skipped before right).ports = [] from skipped_ports _ _,
      List.append_nil, History.weaken, List.flatMap_map, Function.comp_def] using! h.addressing
  · simp only [History.append, SymbolicRecordLookup.history, List.flatMap_append]
    change output.records = RecordLedger.apply
      (SymbolicRecordLookup.history env history.weaken.records ++
        SymbolicRecordLookup.history env (skipped before right).records) input.records
    rw [skipped_records, List.append_nil]
    simpa only [History.weaken, SymbolicRecordLookup.history, List.flatMap_map,
      Function.comp_def, SymbolicRecordLookup.writes, GuardExports.record] using! h.ledger

theorem right_history (inside : Delta env before right input output) (left : State) :
    Delta env before (join before left right) input output := by
  obtain ⟨history, h⟩ := inside
  refine ⟨(skipped before left).append history.weaken, ⟨append_valid
    (skipped_valid env input.family before left) (weaken_valid h.valid), ?_, ?_, h.family, ?_, ?_⟩⟩
  · simp [join, ports_prefix h.ports, History.append, History.weaken, skipped,
      List.map_map, Function.comp_def, List.append_assoc]
  · simp [join, records_prefix h.records, History.append, History.weaken, skipped,
      List.map_map, Function.comp_def, List.append_assoc]
  · simpa only [History.append, SymbolicPorts.history, List.flatMap_append,
      show List.flatMap Prod.snd (skipped before left).ports = [] from skipped_ports _ _,
      List.nil_append, History.weaken, List.flatMap_map, Function.comp_def] using! h.addressing
  · simp only [History.append, SymbolicRecordLookup.history, List.flatMap_append]
    change output.records = RecordLedger.apply
      (SymbolicRecordLookup.history env (skipped before left).records ++
        SymbolicRecordLookup.history env history.weaken.records) input.records
    rw [skipped_records, List.nil_append]
    simpa only [History.weaken, SymbolicRecordLookup.history, List.flatMap_map,
      Function.comp_def, SymbolicRecordLookup.writes, GuardExports.record] using! h.ledger

theorem second_history (inside : Delta env (secondEntry before left) right input output) :
    Delta env before right input output := by
  obtain ⟨history, h⟩ := inside
  exact ⟨history, ⟨h.valid, h.ports, h.records, h.family, h.addressing, h.ledger⟩⟩

#verify_clean ports_prefix
#verify_clean records_prefix
#verify_clean skipped_valid
#verify_clean empty_flatMap
#verify_clean skipped_ports
#verify_clean skipped_records
#verify_clean weaken_valid
#verify_clean append_valid
#verify_clean left_history
#verify_clean right_history
#verify_clean second_history

end FormalRV.Compile.ChoiceContext
