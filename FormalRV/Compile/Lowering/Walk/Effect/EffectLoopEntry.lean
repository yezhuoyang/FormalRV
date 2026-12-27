import FormalRV.Compile.Lowering.Walk.Effect.EffectInference

/-!
# Imported loop bindings preserved by source effects

This module derives preservation of imported loop bindings from the computed source effects. `ports` and
`record` invalidate the exports an effect mask may overwrite, so invalidated ports and records cannot be read
as their pre-loop values: an accepted lookup through the masked records reads an unwritten register with its
original result (`selector_origin`). Unwritten namespaces retain their actual latest writer on every branch,
without equality assumptions about intermediate cursors (`preserved_ports`, `preserved_selector`,
`preserved_records`, `reenter_records`). The `inferred_ports`, `inferred_selector` and `inferred_records`
theorems take the effect invariant from the complete source syntax walk.
-/

namespace FormalRV.Compile.EffectLoopEntry

open FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.QParamQEC.Syntax (Band)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open SourceEffects

def ports (effects : Flags) (exports : List SymbolicPorts.Export) : List SymbolicPorts.Export :=
  if effects.ports then exports.map LoopEntry.port else exports

def record (effects : Flags) (entry : SymbolicRecordLookup.Entry) :
    SymbolicRecordLookup.Entry :=
  if effects.record entry.reg then LoopEntry.record entry else entry

theorem selector_origin (effects : Flags) (entries : List SymbolicRecordLookup.Entry)
    (reg : CReg) (index : IdxExpr) (band : Band)
    (accepted : SymbolicRecordLookup.resolve reg index (entries.map (record effects)) =
      .ok (some band)) :
    effects.record reg = false ∧ SymbolicRecordLookup.resolve reg index entries =
      .ok (some band) := by
  induction entries with
  | nil => simp [SymbolicRecordLookup.resolve] at accepted
  | cons entry rest ih =>
      by_cases same : entry.reg = reg
      · cases effect : effects.record reg with
        | true =>
            have next : SymbolicRecordLookup.resolve reg index (rest.map (record effects)) =
                .ok (some band) := by
              cases comparison : SymbolicRecordLookup.compare entry.index index <;>
                simpa [SymbolicRecordLookup.resolve, record, same, effect, LoopEntry.record,
                  comparison] using! accepted
            exact False.elim (Bool.false_ne_true ((ih next).1.symm.trans effect))
        | false =>
            have start : record effects entry = entry := by simp [record, same, effect]
            cases comparison : SymbolicRecordLookup.compare entry.index index with
            | same law =>
                exact ⟨rfl, by simpa [SymbolicRecordLookup.resolve, start, same, comparison]
                  using! accepted⟩
            | apart law =>
                have next := ih (by simpa [SymbolicRecordLookup.resolve, start, same, comparison]
                  using! accepted)
                exact ⟨rfl, by simpa [SymbolicRecordLookup.resolve, same, comparison]
                  using! next.2⟩
            | unknown =>
                simp [SymbolicRecordLookup.resolve, start, same, comparison] at accepted
      · have different : (record effects entry).reg ≠ reg := by
          unfold record
          split <;> exact same
        have next := ih (by simpa [SymbolicRecordLookup.resolve, different] using! accepted)
        exact ⟨next.1, by simpa [SymbolicRecordLookup.resolve, same] using! next.2⟩

theorem preserved_ports (env : Environment) (effects : Flags)
    (exports : List SymbolicPorts.Export) (keeps : Branches effects before after)
    (tracked : ∀ c ∈ before, SymbolicPorts.Tracks env c.family exports c.addressing.ancilla) :
    ∀ c ∈ after,
      SymbolicPorts.Tracks env c.family (ports effects exports) c.addressing.ancilla := by
  intro output ho
  cases effect : effects.ports with
  | true => simpa [ports, effect] using! LoopEntry.ports env output.family exports _
  | false =>
      obtain ⟨input, hi, h⟩ := keeps output ho
      have family : output.family = input.family := h.family
      have active : output.addressing.ancilla = input.addressing.ancilla := h.ports effect
      simpa [ports, effect, family, active] using! tracked input hi

theorem preserved_selector (env : Environment) (effects : Flags)
    (entries : List SymbolicRecordLookup.Entry) (keeps : Branches effects before after)
    (tracked : ∀ c ∈ before, RecordComposition.Tracks env entries c)
    (reg : CReg) (index : IdxExpr) (band : Band)
    (accepted : SymbolicRecordLookup.resolve reg index (entries.map (record effects)) =
      .ok (some band)) :
    ∀ c ∈ after, c.records.lookup reg (env.eval index) = some (band.at env) := by
  obtain ⟨absent, original⟩ := selector_origin effects entries reg index band accepted
  intro output ho
  obtain ⟨input, hi, h⟩ := keeps output ho
  have same : output.records.lookup reg = input.records.lookup reg := h.records reg absent
  rw [same]
  exact RecordComposition.selector env entries input (tracked input hi) reg index band original

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

/-- The complete source syntax walk supplies the effect invariant. Call depth, loop counts,
parameter environments and guarded allocation branches are arbitrary. -/
theorem inferred_ports
    (d : SourceComposition.Derivation code decls gadgets fuel ctx program before target after)
    (env : Environment) (exports : List SymbolicPorts.Export)
    (tracked : ∀ c ∈ before, SymbolicPorts.Tracks env c.family exports c.addressing.ancilla) :
    ∀ c ∈ after, SymbolicPorts.Tracks env c.family
      (ports (body (EffectInference.lookup (EffectInference.infer gadgets)) program) exports)
      c.addressing.ancilla :=
  preserved_ports env _ exports (EffectInference.inferred_sound d) tracked

theorem inferred_selector
    (d : SourceComposition.Derivation code decls gadgets fuel ctx program before target after)
    (env : Environment) (entries : List SymbolicRecordLookup.Entry)
    (tracked : ∀ c ∈ before, RecordComposition.Tracks env entries c)
    (reg : CReg) (index : IdxExpr) (band : Band)
    (accepted : SymbolicRecordLookup.resolve reg index (entries.map
      (record (body (EffectInference.lookup (EffectInference.infer gadgets)) program))) =
      .ok (some band)) :
    ∀ c ∈ after, c.records.lookup reg (env.eval index) = some (band.at env) :=
  preserved_selector env _ entries (EffectInference.inferred_sound d) tracked reg index band
    accepted

def masked (effects : Flags) (item : SymbolicRecordLookup.Entry × Bool) :=
  (record effects item.1, item.2 && !(effects.record item.1.reg))

theorem masked_history (env : Environment) (effects : Flags)
    (actual : List (SymbolicRecordLookup.Entry × Bool)) :
    SymbolicRecordLookup.history env (actual.map (masked effects)) =
      (SymbolicRecordLookup.history env actual).filter (fun w ↦ !(effects.record w.reg)) := by
  induction actual with
  | nil => rfl
  | cons item rest ih =>
      simp only [SymbolicRecordLookup.history, SymbolicRecordLookup.writes] at ih
      cases taken : item.2 <;> cases written : effects.record item.1.reg <;>
        simp [SymbolicRecordLookup.history, masked, record, LoopEntry.record,
          SymbolicRecordLookup.writes, taken, written, ih]

theorem masked_latest (effects : Flags) (reg : CReg) (index : Nat)
    (writes : List RecordLedger.Write) :
    RecordLedger.latest reg index (writes.filter (fun w ↦ !(effects.record w.reg))) =
      if effects.record reg then none else RecordLedger.latest reg index writes := by
  induction writes with
  | nil => cases effects.record reg <;> rfl
  | cons head tail ih =>
      by_cases same : head.reg = reg
      · cases written : effects.record reg <;>
          simp [RecordLedger.latest, RecordLedger.sameKey, same, written, ih]
      · cases written : effects.record head.reg <;>
          simp [RecordLedger.latest, RecordLedger.sameKey, same, written, ih]

/-- Re-entry preserves the full binding invariant, even when writes in the other namespace
have extended the allocation log. Changed namespaces become unresolved barriers. -/
theorem reenter_records (env : Environment) (effects : Flags)
    (entries : List SymbolicRecordLookup.Entry) (before after : Cursor)
    (keeps : SourceEffects.Keeps effects before.matching after.matching)
    (tracked : RecordComposition.Tracks env entries before) :
    RecordComposition.Tracks env (entries.map (record effects)) after := by
  obtain ⟨actual, initial, shape, known, lookup⟩ := tracked
  refine ⟨actual.map (masked effects), after.records, ?_, ?_, ?_⟩
  · simp only [List.map_map, masked, Function.comp_def, ← shape]
  · intro item member
    obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
    cases written : effects.record original.1.reg with
    | true => simp [masked, record, written, LoopEntry.record]
    | false => simpa [masked, record, written] using! known original originalMember
  · funext reg index
    rw [RecordLedger.lookup, masked_history, masked_latest]
    cases written : effects.record reg with
    | true => simp
    | false =>
        have old := congrFun (congrFun lookup reg) index
        rw [RecordLedger.lookup] at old
        have same := congrFun (keeps.records reg written) index
        cases found : RecordLedger.latest reg index (SymbolicRecordLookup.history env actual) with
        | none => simp
        | some pair => simpa only [written, Bool.false_eq_true, ite_false, found,
            Option.orElse_some] using! same.trans old

theorem preserved_records (env : Environment) (effects : Flags)
    (entries : List SymbolicRecordLookup.Entry) (keeps : Branches effects before after)
    (tracked : ∀ c ∈ before, RecordComposition.Tracks env entries c) :
    ∀ c ∈ after, RecordComposition.Tracks env (entries.map (record effects)) c := by
  intro output member
  obtain ⟨input, inputMember, kept⟩ := keeps output member
  exact reenter_records env effects entries input output kept (tracked input inputMember)

theorem inferred_records
    (d : SourceComposition.Derivation code decls gadgets fuel ctx program before target after)
    (env : Environment) (entries : List SymbolicRecordLookup.Entry)
    (tracked : ∀ c ∈ before, RecordComposition.Tracks env entries c) :
    ∀ c ∈ after, RecordComposition.Tracks env (entries.map
      (record (body (EffectInference.lookup (EffectInference.infer gadgets)) program))) c :=
  preserved_records env _ entries (EffectInference.inferred_sound d) tracked

#verify_clean masked_history
#verify_clean masked_latest
#verify_clean reenter_records
#verify_clean preserved_records
#verify_clean inferred_records
#verify_clean selector_origin
#verify_clean preserved_ports
#verify_clean preserved_selector
#verify_clean inferred_ports
#verify_clean inferred_selector

end FormalRV.Compile.EffectLoopEntry
