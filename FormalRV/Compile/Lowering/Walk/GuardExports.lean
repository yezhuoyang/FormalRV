import FormalRV.Compile.Lowering.Walk.CompilerContext

/-!
# Export weakening when a runtime guard closes

Closing a runtime guard weakens only its new export prefix (`port`, `record`). Existing bindings survive; new
bindings describe both taken writes (`ports_taken`, `records_taken`) and the empty history of a skipped branch
(`ports_skipped`, `records_skipped`).
-/

namespace FormalRV.Compile.GuardExports

open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)

def port : SymbolicPorts.Export → SymbolicPorts.Export
  | .prepared source _ => .barrier (some source)
  | .barrier source => .barrier source

def record (entry : SymbolicRecordLookup.Entry) : SymbolicRecordLookup.Entry :=
  { entry with certain := false }

theorem port_represents (valid : SymbolicPorts.Represents env family entry writes) :
    SymbolicPorts.Represents env family (port entry) writes := by
  cases entry with
  | prepared source patch =>
      subst writes
      simp [port, SymbolicPorts.Represents]
  | barrier source => exact valid

theorem port_empty (entry : SymbolicPorts.Export) :
    SymbolicPorts.Represents env family (port entry) [] := by
  cases entry <;> simp [port, SymbolicPorts.Represents]
  case barrier source => cases source <;> simp [SymbolicPorts.Represents]

/-- Weaken a precise export prefix on a branch that actually ran the guarded body. -/
theorem ports_taken (tracked : SymbolicPorts.Tracks env family (newer ++ older) ports) :
    SymbolicPorts.Tracks env family (newer.map port ++ older) ports := by
  obtain ⟨actual, initial, shape, valid, same⟩ := tracked
  let front := actual.take newer.length
  let tail := actual.drop newer.length
  have frontShape : front.map Prod.fst = newer := by
    simp [front, List.map_take, shape]
  have tailShape : tail.map Prod.fst = older := by
    simp [tail, List.map_drop, shape]
  let changed := front.map (fun item ↦ (port item.1, item.2)) ++ tail
  refine ⟨changed, initial, ?_, ?_, ?_⟩
  · simp [changed, List.map_map, Function.comp_def, ← frontShape, tailShape]
  · intro item member
    rcases List.mem_append.mp member with member | member
    · obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
      exact port_represents (valid original (List.mem_of_mem_take originalMember))
    · exact valid item (List.mem_of_mem_drop member)
  · have histories : SymbolicPorts.history changed = SymbolicPorts.history actual := by
      simp only [changed, SymbolicPorts.history, List.flatMap_append, List.flatMap_map,
        Function.comp_def]
      rw [← List.flatMap_append]
      simp [front, tail]
    rw [histories]
    exact same

/-- A skipped guard contributes empty write histories for precisely its new port prefix. -/
theorem ports_skipped (newer : List SymbolicPorts.Export)
    (tracked : SymbolicPorts.Tracks env family older ports) :
    SymbolicPorts.Tracks env family (newer.map port ++ older) ports := by
  have appended := tracked.prepend env family older ports
    (newer.map (fun entry ↦ (port entry, []))) (by
      intro item member
      obtain ⟨entry, _, rfl⟩ := List.mem_map.mp member
      exact port_empty entry)
  have empty : SymbolicPorts.history (newer.map (fun entry ↦ (port entry, []))) = [] := by
    induction newer <;> simp_all [SymbolicPorts.history]
  simpa only [List.map_map, Function.comp_def, empty, PortHistory.apply, List.foldr_nil]
    using! appended

theorem records_taken (tracked : RecordComposition.Tracks env (newer ++ older) cursor) :
    RecordComposition.Tracks env (newer.map record ++ older) cursor := by
  obtain ⟨actual, initial, shape, valid, same⟩ := tracked
  let front := actual.take newer.length
  let tail := actual.drop newer.length
  have frontShape : front.map Prod.fst = newer := by
    simp [front, List.map_take, shape]
  have tailShape : tail.map Prod.fst = older := by
    simp [tail, List.map_drop, shape]
  let changed := front.map (fun item ↦ (record item.1, item.2)) ++ tail
  refine ⟨changed, initial, ?_, ?_, ?_⟩
  · simp [changed, List.map_map, Function.comp_def, ← frontShape, tailShape]
  · intro item member
    rcases List.mem_append.mp member with member | member
    · obtain ⟨original, _, rfl⟩ := List.mem_map.mp member
      simp [record]
    · exact valid item (List.mem_of_mem_drop member)
  · have histories : SymbolicRecordLookup.history env changed =
        SymbolicRecordLookup.history env actual := by
      have unchanged (xs : List (SymbolicRecordLookup.Entry × Bool)) :
          SymbolicRecordLookup.history env (xs.map (fun item ↦ (record item.1, item.2))) =
            SymbolicRecordLookup.history env xs := by
        simp only [SymbolicRecordLookup.history, List.flatMap_map]
        congr 1
      simp only [changed, SymbolicRecordLookup.history, List.flatMap_append]
      change SymbolicRecordLookup.history env (front.map _) ++
        SymbolicRecordLookup.history env tail = _
      rw [unchanged]
      simp [SymbolicRecordLookup.history, front, tail, ← List.flatMap_append]
    rw [histories]
    exact same

theorem records_skipped (newer : List SymbolicRecordLookup.Entry)
    (tracked : RecordComposition.Tracks env older cursor) :
    RecordComposition.Tracks env (newer.map record ++ older) cursor := by
  induction newer with
  | nil => exact tracked
  | cons entry rest ih =>
      simpa [Cursor.write] using!
        ih.write env (rest.map record ++ older) cursor (record entry) false (by simp [record])

#verify_clean port_represents
#verify_clean port_empty
#verify_clean ports_taken
#verify_clean ports_skipped
#verify_clean records_taken
#verify_clean records_skipped

end FormalRV.Compile.GuardExports
