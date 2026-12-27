import FormalRV.Compile.Lowering.Records.ScopedRecordOrigins
import FormalRV.Compile.Lowering.Scoped.Sequence.ScopedSequenceLowering

/-!
# Record-origin contexts from scoped lowering

Accepted scoped lowering constructs record-origin contexts. A `Context` lists origin tags together with an
erasure equation that ties every tag to the actual returned record family, so parallel lists cannot drift. The
module builds contexts for leaves and generated sequences (`leaf`, `generated`), places them at an offset
(`placed`), and proves that `Tracks` gives the selected record (`selected`), together with the export and
suffix facts `leaf_exports`, `generated_suffix` and `placed_prepend`.
-/

namespace FormalRV.Compile.ScopedRecordContext

open FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open ScopedRecordOrigins (Export erase move)
open LocalLowering (Config State Op)

structure Context (entries : List RecordFamilies.Export) where
  exports : List Export
  erasure : erase exports = entries

def empty : Context [] := ⟨[], rfl⟩

def prepend (depth : Nat) (newer : List RecordFamilies.Export) (older : Context entries) :
    Context (newer ++ entries) :=
  ⟨newer.map (⟨·, depth⟩) ++ older.exports, by
    simp only [erase, List.map_append, List.map_map, Function.comp_def, List.map_id_fun']
    rw [← erase, older.erasure]
    rfl⟩

def leaf (depth : Nat) (result : ScopedLeafEmission.Result cfg caller position source)
    (older : Context caller.records) : Context (result.bindings depth).records :=
  prepend depth
    ((ChoiceContext.records (ScopedRecursiveContext.entry caller position) result.after).map
      RecordFamilies.Export.scalar) older

def generated (d : ScopedSequenceLowering.Lowered cfg depth before source output)
    (older : Context before.bindings.records) : Context output.after.bindings.records :=
  match d with
  | .nop _ => older
  | .leaf result => leaf depth result older
  | .seq a b =>
      let middle := generated a older
      let finalContext := generated b middle
      finalContext

def placed (offset : IdxExpr) (above : Nat) (context : Context entries) :
    List RecordFamilies.Export := erase (context.exports.map (move offset above))

def Tracks (env : Environment) (offset : IdxExpr) (above : Nat) (context : Context entries)
    (records : ExecutionSimulation.Records) : Prop :=
  RecordFamilies.Tracks env (placed offset above context) records

theorem selected (env : Environment) (offset : IdxExpr) (above : Nat) (context : Context entries)
    (records : ExecutionSimulation.Records) (tracked : Tracks env offset above context records)
    (reg : CReg) (index : IdxExpr) (pair : FormalRV.QParamQEC.Syntax.Band × Nat)
    (accepted : ScopedRecordOrigins.resolve reg index context.exports = .ok (some pair)) :
    records.lookup reg (env.eval index) =
      some ((ScopedRecordOrigins.movePair offset above pair).1.at env) := by
  apply ScopedRecordOrigins.lookup env reg index (context.exports.map (move offset above))
    records tracked (ScopedRecordOrigins.movePair offset above pair)
  rw [ScopedRecordOrigins.resolve_move, accepted]
  rfl

def writes (cfg : Config) (state : State) : Op → List SymbolicRecordLookup.Entry
  | .measure _ reg index => [⟨reg, index, LocalLowering.recordBand cfg state, true⟩]
  | _ => []

theorem written (cfg : Config) (state : State) (op : Op) :
    ChoiceContext.records state (ScopedLeafEmission.next cfg state op) = writes cfg state op := by
  cases op with
  | measure target reg index =>
      apply ChoiceContext.records_prefix
      rfl
  | prepare species source | frame target | conditional band target | rotation spec =>
      simp [ChoiceContext.records, ScopedLeafEmission.next_bindings, LocalLowering.next,
        CompilerContext.State.prepare, writes]

theorem leaf_exports (depth : Nat) (result : ScopedLeafEmission.Result cfg caller position source)
    (older : Context caller.records) :
    (leaf depth result older).exports =
      (writes cfg (ScopedRecursiveContext.entry caller position) result.op).map
        (fun e ↦ ⟨.scalar e, depth⟩) ++ older.exports := by
  simp only [leaf, prepend, ScopedLeafEmission.Result.after, written,
    List.map_map, Function.comp_def]

theorem generated_suffix (d : ScopedSequenceLowering.Lowered cfg depth before source output)
    (older : Context before.bindings.records) :
    ∃ newer, (generated d older).exports = newer ++ older.exports := by
  induction d with
  | nop => exact ⟨[], rfl⟩
  | leaf result => exact ⟨_, rfl⟩
  | seq a b ia ib =>
      obtain ⟨left, leftShape⟩ := ia older
      obtain ⟨right, rightShape⟩ := ib (generated a older)
      exact ⟨right ++ left, by simpa only [List.append_assoc, leftShape] using! rightShape⟩

theorem placed_prepend (offset : IdxExpr) (above depth : Nat) (newer : List RecordFamilies.Export)
    (older : Context entries) :
    placed offset above (prepend depth newer older) =
      newer.map (fun e ↦ if above < depth then ScopedRecordOrigins.shift offset e else e) ++
        placed offset above older := by
  simp only [placed, prepend, List.map_append, erase, List.map_map, Function.comp_def]
  by_cases h : above < depth <;> simp [move, h]

#verify_clean empty
#verify_clean prepend
#verify_clean leaf
#verify_clean generated
#verify_clean selected
#verify_clean written
#verify_clean leaf_exports
#verify_clean generated_suffix
#verify_clean placed_prepend

end FormalRV.Compile.ScopedRecordContext
