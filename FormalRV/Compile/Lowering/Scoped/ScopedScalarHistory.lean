import FormalRV.Compile.Lowering.Scoped.Recursive.ScopedRecursiveRecordCorrect

/-!
# Scalar measurement rows of a scoped body prefix

This module bridges common recursive lowering to retained loop-family rows: a scalar body prefix has one
origin-tagged row per possible measurement (`encode`, `rows`), and exact scoped histories recover each row's
actual outcome without losing duplicate writes or skipped guards (`decode`, `decode_encode`, `generated`).
`sequence_prefix`, `guard_prefix`, `control_prefix` and `recursive_prefix` build the prefix through each
lowering form.
-/

namespace FormalRV.Compile.ScopedScalarHistory

open TranslationValidation (Environment)
open FormalRV.QEC.Parametric (IdxExpr)
open SymbolicRecordLookup (Entry)
open ScopedRecordOrigins (Export move)
open ScopedRecordHistory (History Valid Delta writes)

def encode (depth : Nat) (rows : List Entry) : List Export :=
  rows.map (fun row ↦ ⟨.scalar row, depth⟩)

def placed (offset : IdxExpr) (above depth : Nat) (rows : List Entry) : List Entry :=
  rows.map (ScopedRecordWrites.positioned offset above depth)

theorem scalar_move (offset : IdxExpr) (above depth : Nat) (row : Entry) :
    (move offset above ⟨.scalar row, depth⟩).entry =
      .scalar (ScopedRecordWrites.positioned offset above depth row) := by
  by_cases fresh : above < depth <;>
    simp [move, ScopedRecordOrigins.shift, ScopedRecordWrites.positioned, fresh]

theorem extract (env : Environment) (offset : IdxExpr) (above depth : Nat) (rows : List Entry)
    (actual : History) (shape : actual.map Prod.fst = encode depth rows)
    (valid : Valid env offset above actual) :
    ∃ history : List (Entry × Bool), history.map Prod.fst = placed offset above depth rows ∧
      (∀ item ∈ history, item.1.certain = true → item.2 = true) ∧
      writes actual = SymbolicRecordLookup.history env history := by
  induction rows generalizing actual with
  | nil =>
      have empty : actual = [] := List.map_eq_nil_iff.mp shape
      subst actual
      exact ⟨[], rfl, by simp, rfl⟩
  | cons row rows ih =>
      cases actual with
      | nil => simp [encode] at shape
      | cons item rest =>
          obtain ⟨tag, chunk⟩ := item
          have head : tag = ⟨.scalar row, depth⟩ := (List.cons.inj shape).1
          subst tag
          have represented := valid (⟨.scalar row, depth⟩, chunk) List.mem_cons_self
          rw [scalar_move] at represented
          obtain ⟨taken, known, chunkShape⟩ := represented
          dsimp only at chunkShape
          obtain ⟨history, historyShape, historyKnown, historyWrites⟩ :=
            ih rest (List.cons.inj shape).2
              (fun item member ↦ valid item (List.mem_cons_of_mem _ member))
          refine ⟨(ScopedRecordWrites.positioned offset above depth row, taken 0 0) :: history,
            ?_, ?_, ?_⟩
          · simp only [List.map_cons, placed, List.map_cons] at historyShape ⊢
            rw [historyShape]
          · intro item member
            rcases List.mem_cons.mp member with rfl | member
            · exact known
            · exact historyKnown item member
          · change chunk ++ writes rest = _
            rw [chunkShape, historyWrites]
            rfl

theorem delta (inside : Delta env offset above before after input output)
    (rows : List Entry) (shape : after = encode depth rows ++ before) :
    ∃ history : List (Entry × Bool), history.map Prod.fst = placed offset above depth rows ∧
      (∀ item ∈ history, item.1.certain = true → item.2 = true) ∧
      output = RecordLedger.apply (SymbolicRecordLookup.history env history) input := by
  obtain ⟨actual, actualShape, valid, ledger⟩ := inside
  have tags : actual.map Prod.fst = encode depth rows :=
    List.append_cancel_right (actualShape.symm.trans shape)
  obtain ⟨history, historyShape, known, actualWrites⟩ := extract env offset above depth rows
    actual tags valid
  exact ⟨history, historyShape, known, actualWrites ▸ ledger⟩

theorem encode_append (depth : Nat) (a b : List Entry) :
    encode depth (a ++ b) = encode depth a ++ encode depth b := List.map_append

theorem encode_weaken (depth : Nat) (rows : List Entry) :
    encode depth (rows.map GuardExports.record) =
      (encode depth rows).map ScopedGuardReturn.record := by
  simp only [encode, List.map_map, Function.comp_def, ScopedGuardReturn.record,
    RecordFamilyGuards.weaken]

theorem sequence_prefix (d : ScopedSequenceRecords.Lowered cfg depth before source output) :
    ∃ rows, output.after.records.exports = encode depth rows ++ before.records.exports := by
  induction d with
  | nop | conditional | familyConditional => exact ⟨[], rfl⟩
  | leaf result plain => exact ⟨_, ScopedRecordContext.leaf_exports _ _ _⟩
  | seq a b ia ib =>
      obtain ⟨left, leftShape⟩ := ia
      obtain ⟨right, rightShape⟩ := ib
      exact ⟨right ++ left, by rw [encode_append, rightShape, leftShape, List.append_assoc]⟩

theorem guard_prefix (shape : after.records.exports = encode depth rows ++ before.records.exports) :
    (ScopedGuardReturn.close before after).records.exports =
      encode depth (rows.map GuardExports.record) ++ before.records.exports := by
  change (ScopedGuardReturn.records before after).map _ ++ _ = _
  rw [ScopedGuardReturn.records_prefix shape, encode_weaken]

theorem control_prefix (d : ScopedControlLowering.Lowered cfg depth before source output) :
    ∃ rows, output.after.records.exports = encode depth rows ++ before.records.exports := by
  induction d with
  | sequence body => exact sequence_prefix body
  | embed indexed body ih => exact ih
  | guard indexed selected body ih =>
      obtain ⟨rows, shape⟩ := ih
      exact ⟨_, guard_prefix shape⟩
  | seq a b ia ib =>
      obtain ⟨left, leftShape⟩ := ia
      obtain ⟨right, rightShape⟩ := ib
      exact ⟨right ++ left, by rw [encode_append, rightShape, leftShape, List.append_assoc]⟩

theorem recursive_prefix (d : ScopedRecursiveLowering.Lowered cfg depth serial
    before source output) :
    ∃ rows, output.after.records.exports = encode depth rows ++ before.records.exports := by
  induction d with
  | basic body => exact control_prefix body
  | embed indexed body ih => exact ih
  | guard indexed selected body ih | familyGuard scope indexed selected body ih =>
      obtain ⟨rows, shape⟩ := ih
      exact ⟨_, guard_prefix shape⟩
  | seq a b ia ib =>
      obtain ⟨left, leftShape⟩ := ia
      obtain ⟨right, rightShape⟩ := ib
      exact ⟨right ++ left, by rw [encode_append, rightShape, leftShape, List.append_assoc]⟩
  | choice indexed left right ia ib =>
      obtain ⟨leftRows, leftShape⟩ := ia
      obtain ⟨rightRows, rightShape⟩ := ib
      dsimp only [ScopedChoiceContext.secondEntry] at rightShape
      refine ⟨leftRows.map GuardExports.record ++ rightRows.map GuardExports.record, ?_⟩
      change _ ++ _ ++ _ = _
      rw [ScopedGuardReturn.records_prefix leftShape,
        ScopedGuardReturn.records_prefix rightShape, encode_append, encode_weaken, encode_weaken]

def decode (exports : List Export) : List Entry := exports.filterMap (fun item ↦
  match item.entry with | .scalar row => some row | .loop _ => none)

def rows (before after : ScopedSequenceRecords.State) : List Entry :=
  decode (ScopedGuardReturn.records before after)

theorem decode_encode (depth : Nat) (entries : List Entry) :
    decode (encode depth entries) = entries := by
  simp [decode, encode, List.filterMap_map]

theorem generated (d : ScopedRecursiveLowering.Lowered cfg depth serial before source output) :
    output.after.records.exports = encode depth (rows before output.after) ++
      before.records.exports := by
  obtain ⟨entries, shape⟩ := recursive_prefix d
  rw [rows, ScopedGuardReturn.records_prefix shape, decode_encode]
  exact shape

#verify_clean scalar_move
#verify_clean extract
#verify_clean delta
#verify_clean encode_append
#verify_clean encode_weaken
#verify_clean sequence_prefix
#verify_clean guard_prefix
#verify_clean control_prefix
#verify_clean recursive_prefix
#verify_clean decode_encode
#verify_clean generated

end FormalRV.Compile.ScopedScalarHistory
