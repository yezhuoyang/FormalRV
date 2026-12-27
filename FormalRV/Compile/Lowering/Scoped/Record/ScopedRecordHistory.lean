import FormalRV.Compile.Lowering.Scoped.Control.ScopedControlContext

/-!
# Exact record-store histories for scoped lowering

This module defines exact record-store extensions for scoped lowering: a `History` pairs each export with its
record writes, and `Valid` and `Delta` relate an incoming store to its extension. Unlike an absolute lookup
invariant, these histories fix the incoming store, retain producer origins, and describe only new writes. A
skipped guard contributes empty histories while retaining its uncertain export barriers (`skipped`). `leaf`,
`sequence`, `sequence_cursor` and `control` construct the histories from accepted leaf, sequence and control
lowering.
-/

namespace FormalRV.Compile.ScopedRecordHistory

open TranslationValidation (Environment)
open FormalRV.QEC.Parametric (IdxExpr)
open ScopedRecordOrigins (Export move)
open ExecutionSimulation (Records)
open ScopedSequenceRecords (State)

abbrev History := List (Export × List RecordLedger.Write)

def writes (actual : History) : List RecordLedger.Write := actual.flatMap Prod.snd

def Valid (env : Environment) (offset : IdxExpr) (above : Nat) (actual : History) : Prop :=
  ∀ item ∈ actual, RecordFamilies.Represents env (move offset above item.1).entry item.2

def Delta (env : Environment) (offset : IdxExpr) (above : Nat)
    (before after : List Export) (input output : Records) : Prop :=
  ∃ actual : History, after = actual.map Prod.fst ++ before ∧
    Valid env offset above actual ∧ output = RecordLedger.apply (writes actual) input

theorem refl (env : Environment) (offset : IdxExpr) (above : Nat)
    (entries : List Export) (records : Records) :
    Delta env offset above entries entries records records :=
  ⟨[], rfl, by simp [Valid], rfl⟩

theorem trans (left : Delta env offset above before middle input intermediate)
    (right : Delta env offset above middle after intermediate output) :
    Delta env offset above before after input output := by
  obtain ⟨a, ha, va, ra⟩ := left
  obtain ⟨b, hb, vb, rb⟩ := right
  refine ⟨b ++ a, by simp only [List.map_append, List.append_assoc, hb, ha], ?_, ?_⟩
  · intro item member
    rcases List.mem_append.mp member with member | member
    · exact vb item member
    · exact va item member
  · simp only [writes, List.flatMap_append, RecordLedger.apply_append, rb, ra]

theorem taken (inside : Delta env offset above before.records.exports after.records.exports
    input output) :
    Delta env offset above before.records.exports
      (ScopedGuardReturn.close before after).records.exports input output := by
  obtain ⟨actual, shape, valid, ledger⟩ := inside
  refine ⟨actual.map (fun item ↦ (ScopedGuardReturn.record item.1, item.2)), ?_, ?_, ?_⟩
  · change (ScopedGuardReturn.records before after).map _ ++ _ = _
    rw [ScopedGuardReturn.records_prefix shape]
    simp only [List.map_map, Function.comp_def]
  · intro item member
    obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
    rw [ScopedGuardReturn.record_move]
    exact RecordFamilyGuards.represented (valid original originalMember)
  · simpa only [writes, List.flatMap_map, Function.comp_def] using! ledger

theorem skipped (env : Environment) (offset : IdxExpr) (above : Nat)
    (before after : State) (input : Records) :
    Delta env offset above before.records.exports
      (ScopedGuardReturn.close before after).records.exports input input := by
  refine ⟨(ScopedGuardReturn.records before after).map
    (fun item ↦ (ScopedGuardReturn.record item, [])), ?_, ?_, ?_⟩
  · simp only [ScopedGuardReturn.close, List.map_map, Function.comp_def]
  · intro item member
    obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
    rw [ScopedGuardReturn.record_move]
    exact RecordFamilyGuards.empty env (move offset above original).entry
  · unfold writes
    rw [List.flatMap_map]
    rw [List.flatMap_eq_nil_iff.mpr (by intro item member; rfl)]
    rfl

theorem leaf (result : ScopedLeafEmission.Result cfg caller position source)
    (older : ScopedRecordContext.Context caller.records)
    (offset : ProgramRelocation.Offsets) (above depth : Nat) (env : Environment)
    (records : Records) (fresh : above < depth) (rounds : 0 < cfg.code.d) :
    Delta env offset.record above older.exports
      (ScopedRecordContext.leaf depth result older).exports records
      (ScopedSequenceRecords.leafRecords result offset above env records) := by
  cases shape : result.op with
  | measure target reg index =>
      let entry : SymbolicRecordLookup.Entry :=
        ⟨reg, index, LocalLowering.recordBand cfg (ScopedRecursiveContext.entry caller position),
          true⟩
      let placed := ScopedRecordWrites.positioned offset.record above depth entry
      let actual := SymbolicRecordLookup.writes env placed true
      refine ⟨[(⟨.scalar entry, depth⟩, actual)], ?_, ?_, ?_⟩
      · simp only [ScopedRecordContext.leaf_exports, shape, ScopedRecordContext.writes,
          List.map_cons, List.map_nil, List.singleton_append, entry]
      · intro item member
        obtain rfl := List.mem_singleton.mp member
        refine ⟨fun _ _ ↦ true, ?_, ?_⟩
        · simp [move, fresh, ScopedRecordOrigins.shift, RecordFamilies.Known]
        · simp only [move, fresh, ↓reduceIte, ScopedRecordOrigins.shift,
            RecordFamilies.writes, actual, placed, ScopedRecordWrites.positioned]
      · have endpoint := ScopedRecordWrites.final_pair cfg
          (ScopedRecursiveContext.entry caller position) target offset above env rounds
        simp only [ScopedSequenceRecords.leafRecords, shape, writes, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, actual, placed, ScopedRecordWrites.positioned,
          fresh, ↓reduceIte, SymbolicRecordLookup.writes,
          RecordLedger.apply, List.foldr_cons, List.foldr_nil, entry, endpoint]
  | prepare species index | frame target | rotation spec | conditional band target =>
      refine ⟨[], ?_, by simp [Valid], ?_⟩
      · simp only [ScopedRecordContext.leaf_exports, shape, ScopedRecordContext.writes,
          List.map_nil, List.nil_append]
      · simp only [ScopedSequenceRecords.leafRecords, shape, writes, List.flatMap_nil,
          RecordLedger.apply, List.foldr_nil]

theorem sequence (d : ScopedSequenceRecords.Lowered cfg depth before source output)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment) (records : Records)
    (fresh : above < depth) (rounds : 0 < cfg.code.d) :
    Delta env offset.record above before.records.exports output.after.records.exports
      records (d.executeRecords offset above env records) := by
  induction d generalizing records with
  | nop | conditional | familyConditional => exact refl _ _ _ _ _
  | leaf result plain => exact leaf result _ offset above depth env records fresh rounds
  | seq a b ia ib => exact trans (ia records) (ib (a.executeRecords offset above env records))

theorem sequence_cursor (d : ScopedSequenceRecords.Lowered cfg depth before source output)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment)
    (cursor : GuardedPreparationCursor.Cursor) (fresh : above < depth) (rounds : 0 < cfg.code.d) :
    Delta env offset.record above before.records.exports output.after.records.exports
      cursor.records (d.execute offset above env cursor).records := by
  rw [d.execute_records]
  exact sequence d offset above env cursor.records fresh rounds

theorem control (d : ScopedControlLowering.Lowered cfg depth before source output)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment)
    (cursors : List GuardedPreparationCursor.Cursor)
    (fresh : above < depth) (rounds : 0 < cfg.code.d) :
    ∀ c ∈ d.execute offset above env cursors, ∃ initial ∈ cursors,
      Delta env offset.record above before.records.exports output.after.records.exports
        initial.records c.records := by
  induction d generalizing cursors with
  | sequence body =>
      intro c member
      obtain ⟨initial, initialMember, rfl⟩ := List.mem_map.mp member
      exact ⟨initial, initialMember, sequence_cursor body offset above env initial fresh rounds⟩
  | embed indexed body ih => exact ih cursors fresh rounds
  | seq a b ia ib =>
      intro c member
      obtain ⟨middle, middleMember, right⟩ := ib _ fresh rounds c member
      obtain ⟨initial, member, left⟩ := ia cursors fresh rounds middle middleMember
      exact ⟨initial, member, trans left right⟩
  | guard indexed selected body ih =>
      intro c member
      rcases List.mem_append.mp member with member | member
      · obtain ⟨initial, member, inside⟩ := ih cursors fresh rounds c member
        exact ⟨initial, member, taken inside⟩
      · obtain ⟨initial, initialMember, rfl⟩ := List.mem_map.mp member
        exact ⟨initial, initialMember, skipped env offset.record above _ _ initial.records⟩

#verify_clean refl
#verify_clean trans
#verify_clean taken
#verify_clean skipped
#verify_clean leaf
#verify_clean sequence
#verify_clean sequence_cursor
#verify_clean control

end FormalRV.Compile.ScopedRecordHistory
