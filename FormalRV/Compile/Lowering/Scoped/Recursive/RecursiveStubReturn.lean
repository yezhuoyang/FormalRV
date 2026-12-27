import FormalRV.Compile.Lowering.Scoped.Recursive.RecursiveReturnHistory
import FormalRV.Compile.Lowering.Scoped.Recursive.RecursivePortReturnHistory

/-!
# Joint record and port return of a native recursive stub

The native recursive stub returns record and port barriers together, and their histories must refer to the
same input cursor on each exit branch. This module defines the joint `Transition` and derives it from the
executable replay receipt (`atoms`, `densePlan`, `plan`), using the existing history relations and a checked
source-effect table; `certified` states that both native return interfaces hold for the same predecessor
cursor.
-/

namespace FormalRV.Compile.RecursiveStubReturn

open FormalRV.QParamPPM
open SourceEffects (Flags action body)
open GuardedPreparationCursor (Cursor)

def Transition (env : TranslationValidation.Environment) (effects : Flags)
    (before after : Cursor) : Prop :=
  RecursiveRecordHistory.Execution env (RecursiveReturnHistory.summary effects)
    before.records after.records ∧
  RecursivePortReturnHistory.Transition effects before.matching after.matching

theorem unchanged (env : TranslationValidation.Environment) (effects : Flags) (input : Cursor)
    (amount : Cursor → Nat) : Transition env effects input (SparseReplay.advance amount input) :=
  ⟨RecursiveReturnHistory.unchanged _ _ _,
    RecursivePortReturnHistory.unchanged _ _ _ rfl rfl⟩

theorem Transition.weaken (h : Transition env small before after)
    (bounded : EffectInference.covers large small = true) :
    Transition env large before after :=
  ⟨RecursiveReturnHistory.weaken bounded h.1, h.2.weaken bounded⟩

theorem Transition.trans (a : Transition env effects before middle)
    (b : Transition env effects middle after) : Transition env effects before after :=
  ⟨RecursiveReturnHistory.sequence a.1 b.1, a.2.trans b.2⟩

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

theorem atoms (env : TranslationValidation.Environment) (handlers : String → Flags)
    (matched : List.Forall₂ (DynamicPreparationMatch.Matched code decls source target)
      before after) :
    ∀ output ∈ after, ∃ input ∈ before,
      Transition env (action handlers source) input output := by
  induction matched with
  | nil => intro output present; simp at present
  | cons matched rest ih =>
      intro output present
      rcases List.mem_cons.mp present with rfl | present
      · exact ⟨_, List.mem_cons_self, RecursiveReturnHistory.atom env handlers matched,
          RecursivePortReturnHistory.atom handlers matched⟩
      · obtain ⟨input, member, transition⟩ := ih output present
        exact ⟨input, List.mem_cons_of_mem _ member, transition⟩

theorem densePlan (env : TranslationValidation.Environment) (handlers : String → Flags)
    (d : DynamicReplay.Plan code decls before source target after) :
    ∀ output ∈ after, ∃ input ∈ before,
      Transition env (action handlers source) input output := by
  induction d with
  | skip =>
      intro output present
      exact ⟨output, present, RecursiveReturnHistory.unchanged _ _ _,
        RecursivePortReturnHistory.unchanged _ _ _ rfl rfl⟩
  | leaf matched => exact atoms env handlers matched
  | seq first second ia ib =>
      intro output present
      obtain ⟨middle, member, b⟩ := ib output present
      obtain ⟨input, inputMember, a⟩ := ia middle member
      exact ⟨input, inputMember,
        (a.weaken (SparseSourceEffects.covers_left _ _)).trans
          (b.weaken (SparseSourceEffects.covers_right _ _))⟩
  | guard inside selector ih =>
      intro output present
      rcases List.mem_append.mp present with present | present
      · exact ih output present
      · obtain ⟨input, inputMember, rfl⟩ := List.mem_map.mp present
        exact ⟨input, inputMember, RecursiveReturnHistory.unchanged _ _ _,
          RecursivePortReturnHistory.unchanged _ _ _ rfl rfl⟩

theorem plan (env : TranslationValidation.Environment) (handlers : String → Flags)
    (d : SparseReplay.Plan code decls before source target after) :
    ∀ output ∈ after, ∃ input ∈ before,
      Transition env (action handlers source) input output := by
  induction d with
  | checked d => exact densePlan env handlers d
  | reserve amount inside ih =>
      intro output present
      obtain ⟨reserved, member, transition⟩ := ih output present
      obtain ⟨input, inputMember, rfl⟩ := List.mem_map.mp member
      exact ⟨input, inputMember, (unchanged _ _ _ _).trans transition⟩
  | seq first second ia ib =>
      intro output present
      obtain ⟨middle, member, b⟩ := ib output present
      obtain ⟨input, inputMember, a⟩ := ia middle member
      exact ⟨input, inputMember,
        (a.weaken (SparseSourceEffects.covers_left _ _)).trans
          (b.weaken (SparseSourceEffects.covers_right _ _))⟩
  | guard amount inside selector ih =>
      intro output present
      rcases List.mem_append.mp present with present | present
      · exact ih output present
      · obtain ⟨input, inputMember, rfl⟩ := List.mem_map.mp present
        exact ⟨input, inputMember, unchanged _ _ _ _⟩

/-- Both native return interfaces hold for the same predecessor cursor, including guarded
and reserved branches. The histories are conclusions, not inputs to this adapter. -/
theorem certified (env : TranslationValidation.Environment)
    (table : EffectInference.Table) (checked : EffectInference.check gadgets table = true)
    (earlier : RecursiveRecordSummary.Summary)
    (offset : FormalRV.QEC.Parametric.IdxExpr) (above depth : Nat)
    (older : List ScopedPortRelocation.Export)
    (c : SparseReplay.Certificate code decls before
      (SourceExecution.expand gadgets fuel ctx program) target) :
    ∀ output ∈ c.after, ∃ input ∈ before,
      RecursiveRecordExtension.Extension env earlier
        (.seq earlier (RecursiveReturnHistory.summary
          (body (EffectInference.lookup table) program))) input.records output.records ∧
      ScopedPortHistory.Relates env offset above older
        (RecursivePortReturnHistory.returned (body (EffectInference.lookup table) program)
          depth older) input output := by
  intro output present
  obtain ⟨input, member, transition⟩ := plan env _ c.plan output present
  have bounded := transition.weaken (SparseSourceEffects.expanded _ checked fuel ctx program)
  exact ⟨input, member, .push .same bounded.1, bounded.2.scoped env offset above depth older⟩

#verify_clean unchanged
#verify_clean Transition.weaken
#verify_clean Transition.trans
#verify_clean atoms
#verify_clean densePlan
#verify_clean plan
#verify_clean certified

end FormalRV.Compile.RecursiveStubReturn
