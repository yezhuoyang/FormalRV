import FormalRV.Compile.Lowering.Records.RecordFamilies
import FormalRV.Compile.Lowering.Walk.GuardExports

/-!
# Guard return for retained record families

Guard return weakens new scalar and retained-family records (`weaken`). Both the actual body history (`taken`)
and an empty skipped history (`skipped`, `empty`) satisfy the same returned producer context; `known`,
`writes` and `represented` give the meaning of a weakened export.
-/

namespace FormalRV.Compile.RecordFamilyGuards

open RecordFamilies
open TranslationValidation (Environment)

def weaken : Export → Export
  | .scalar entry => .scalar (GuardExports.record entry)
  | .loop family => .loop { family with body := family.body.map GuardExports.record }

theorem entry (family : Family) (site : Nat) :
    ({ family with body := family.body.map GuardExports.record } : Family).entry site =
      GuardExports.record (family.entry site) := by
  simp [Family.entry, List.getElem?_map, GuardExports.record]
  cases family.body[site]? <;> rfl

theorem known (env : Environment) (item : Export) (taken : Outcomes) :
    Known env (weaken item) taken := by
  cases item with
  | scalar item => simp [weaken, Known, GuardExports.record]
  | loop family => simp [weaken, Known, entry, GuardExports.record]

theorem writes (env : Environment) (item : Export) (taken : Outcomes) :
    RecordFamilies.writes env (weaken item) taken = RecordFamilies.writes env item taken := by
  cases item with
  | scalar item => rfl
  | loop family =>
      have cells (ctx : SymbolicLoopRecords.Context) :
          SymbolicLoopRecords.cell ctx
            ({ family with body := family.body.map GuardExports.record } : Family).entry taken =
              SymbolicLoopRecords.cell ctx family.entry taken := by
        funext i site
        simp only [SymbolicLoopRecords.cell, entry, GuardExports.record, SymbolicLoopRecords.pairs]
      simp only [weaken, RecordFamilies.writes, Family.context, Family.sites, List.length_map,
        cells]

theorem represented (valid : Represents env item actual) :
    Represents env (weaken item) actual := by
  obtain ⟨taken, _, shape⟩ := valid
  exact ⟨taken, known env item taken, shape.trans (writes env item taken).symm⟩

theorem empty (env : Environment) (item : Export) : Represents env (weaken item) [] := by
  refine ⟨fun _ _ ↦ false, known env item _, ?_⟩
  rw [writes]
  cases item <;>
    simp [RecordFamilies.writes, SymbolicRecordLookup.writes, LoopRecordSummary.executed,
      SymbolicLoopRecords.cell]

theorem taken (tracked : Tracks env (newer ++ older) records) :
    Tracks env (newer.map weaken ++ older) records := by
  obtain ⟨actual, initial, shape, valid, same⟩ := tracked
  let front := actual.take newer.length
  let tail := actual.drop newer.length
  have frontShape : front.map Prod.fst = newer := by simp [front, List.map_take, shape]
  have tailShape : tail.map Prod.fst = older := by simp [tail, List.map_drop, shape]
  let changed := front.map (fun item ↦ (weaken item.1, item.2)) ++ tail
  refine ⟨changed, initial, ?_, ?_, ?_⟩
  · simp [changed, List.map_map, Function.comp_def, ← frontShape, tailShape]
  · intro item member
    rcases List.mem_append.mp member with member | member
    · obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
      exact represented (valid original (List.mem_of_mem_take originalMember))
    · exact valid item (List.mem_of_mem_drop member)
  · have histories : history changed = history actual := by
      simp only [changed, history, List.flatMap_append, List.flatMap_map]
      rw [← List.flatMap_append]
      simp [front, tail]
    rw [histories]
    exact same

theorem skipped (newer : List Export) (tracked : Tracks env older records) :
    Tracks env (newer.map weaken ++ older) records := by
  induction newer with
  | nil => exact tracked
  | cons item rest ih =>
      obtain ⟨actual, initial, shape, valid, same⟩ := ih
      refine ⟨(weaken item, []) :: actual, initial, by simp [shape], ?_, ?_⟩
      · intro pair member
        rcases List.mem_cons.mp member with rfl | member
        · exact empty env item
        · exact valid pair member
      · simpa only [history, List.flatMap_cons, List.nil_append] using! same

#verify_clean entry
#verify_clean known
#verify_clean writes
#verify_clean represented
#verify_clean empty
#verify_clean taken
#verify_clean skipped

end FormalRV.Compile.RecordFamilyGuards
