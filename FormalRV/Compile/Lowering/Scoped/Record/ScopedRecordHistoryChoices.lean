import FormalRV.Compile.Lowering.Scoped.Record.ScopedRecordHistory
import FormalRV.Compile.Lowering.Scoped.Choice.ScopedChoiceContext
import FormalRV.Compile.Lowering.Scoped.ScopedEnvironment

/-!
# Exact record histories through parameter choices

This module extends `ScopedRecordHistory` to parameter choices. The unselected arm retains barriers but
contributes no writes (`weaken`, `empty`, `choice_left`, `choice_right`), extensional environment transport
preserves every actual row (`transport`), and `Branches` with `Branches.trans` and `Branches.below` relate the
histories of sparse branches.
-/

namespace FormalRV.Compile.ScopedRecordHistory

open ScopedSequenceRecords (State)
open ScopedGuardReturn (record records)
open ScopedChoiceContext (join)
open GuardedPreparationCursor (Cursor)
open TranslationValidation (Environment)
open ScopedRecordOrigins (Export move)
open FormalRV.QEC.Parametric (IdxExpr)

def weaken (actual : History) : History := actual.map (fun item ↦ (record item.1, item.2))

def empty (entries : List Export) : History := entries.map (fun item ↦ (record item, []))

theorem weaken_valid (actual : History) (valid : Valid env offset above actual) :
    Valid env offset above (weaken actual) := by
  intro item member
  obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
  rw [ScopedGuardReturn.record_move]
  exact RecordFamilyGuards.represented (valid original originalMember)

theorem empty_valid (env : Environment) (offset : IdxExpr) (above : Nat)
    (entries : List Export) : Valid env offset above (empty entries) := by
  intro item member
  obtain ⟨original, _, rfl⟩ := List.mem_map.mp member
  rw [ScopedGuardReturn.record_move]
  exact RecordFamilyGuards.empty env (move offset above original).entry

theorem weaken_writes (actual : History) : writes (weaken actual) = writes actual := by
  simp only [writes, weaken, List.flatMap_map]

theorem empty_writes (entries : List Export) : writes (empty entries) = [] := by
  unfold writes empty
  rw [List.flatMap_map]
  exact List.flatMap_eq_nil_iff.mpr (by intro item member; rfl)

theorem append_valid (a b : History) (va : Valid env offset above a)
    (vb : Valid env offset above b) : Valid env offset above (a ++ b) := by
  intro item member
  rcases List.mem_append.mp member with member | member
  · exact va item member
  · exact vb item member

theorem choice_left (inside : Delta env offset above before.records.exports left.records.exports
    input output) (right : State) :
    Delta env offset above before.records.exports (join before left right).records.exports
      input output := by
  obtain ⟨actual, shape, valid, ledger⟩ := inside
  refine ⟨weaken actual ++ empty (records before right), ?_,
    append_valid _ _ (weaken_valid _ valid) (empty_valid _ _ _ _), ?_⟩
  · change _ ++ _ ++ _ = _
    rw [ScopedGuardReturn.records_prefix shape]
    simp only [weaken, empty, List.map_append, List.map_map, Function.comp_def]
  · rw [writes, List.flatMap_append]
    change output = RecordLedger.apply (writes (weaken actual) ++ writes (empty _)) input
    rw [weaken_writes, empty_writes, List.append_nil]
    exact ledger

theorem choice_right (inside : Delta env offset above before.records.exports right.records.exports
    input output) (left : State) :
    Delta env offset above before.records.exports (join before left right).records.exports
      input output := by
  obtain ⟨actual, shape, valid, ledger⟩ := inside
  refine ⟨empty (records before left) ++ weaken actual, ?_,
    append_valid _ _ (empty_valid _ _ _ _) (weaken_valid _ valid), ?_⟩
  · change _ ++ _ ++ _ = _
    rw [ScopedGuardReturn.records_prefix shape]
    simp only [weaken, empty, List.map_append, List.map_map, Function.comp_def]
  · rw [writes, List.flatMap_append]
    change output = RecordLedger.apply (writes (empty _) ++ writes (weaken actual)) input
    rw [empty_writes, weaken_writes, List.nil_append]
    exact ledger

theorem transport (equivalent : EnvironmentTransport.Equivalent first second)
    (inside : Delta first offset above before after input output) :
    Delta second offset above before after input output := by
  obtain ⟨actual, shape, valid, ledger⟩ := inside
  exact ⟨actual, shape, fun item member ↦
    (equivalent.family_represents _).mp (valid item member), ledger⟩

def Branches (env : Environment) (offset : IdxExpr) (above : Nat)
    (before after : List Export) (inputs outputs : List Cursor) : Prop :=
  ∀ output ∈ outputs, ∃ input ∈ inputs,
    Delta env offset above before after input.records output.records

theorem Branches.trans (left : Branches env offset above before middle inputs intermediates)
    (right : Branches env offset above middle after intermediates outputs) :
    Branches env offset above before after inputs outputs := by
  intro output member
  obtain ⟨intermediate, intermediateMember, right⟩ := right output member
  obtain ⟨input, inputMember, left⟩ := left intermediate intermediateMember
  exact ⟨input, inputMember, ScopedRecordHistory.trans left right⟩

theorem Branches.below (related : List.Forall₂ SparseReplay.Below actual shadow)
    (histories : Branches env offset above before after inputs shadow) :
    Branches env offset above before after inputs actual := by
  induction related with
  | nil => intro c member; simp at member
  | @cons a b actual shadow relation relations ih =>
      intro c member
      rcases List.mem_cons.mp member with rfl | member
      · obtain ⟨input, inputMember, history⟩ := histories b List.mem_cons_self
        exact ⟨input, inputMember, relation.records.symm ▸ history⟩
      · exact ih (fun c member ↦ histories c (List.mem_cons_of_mem _ member)) c member

#verify_clean weaken_valid
#verify_clean empty_valid
#verify_clean weaken_writes
#verify_clean empty_writes
#verify_clean append_valid
#verify_clean choice_left
#verify_clean choice_right
#verify_clean transport
#verify_clean Branches.trans
#verify_clean Branches.below

end FormalRV.Compile.ScopedRecordHistory
