import FormalRV.Compile.Lowering.Walk.SparseSourceEffects
import FormalRV.Compile.Lowering.Scoped.Recursive.RecursiveRecordExtension

/-!
# Record history of a native recursive stub

Native recursive stubs expose namespace barriers, not exact exported writer expressions: `summary` is the
barrier over the record registers in an effect mask (`registers`). Every sparse replay branch supplies a
finite, ordered write history for this same summary (`atom`, `atoms`, `replay`). The effect bound is inferred
from source syntax, including recursive calls, and `inferred` derives the stub's record extension from replay
and the inferred source effects.
-/

namespace FormalRV.Compile.RecursiveReturnHistory

open FormalRV.QParamPPM
open SourceEffects (Flags action body)
open RecursiveRecordSummary (Summary Represents)
open RecursiveRecordHistory (Execution)
open GuardedPreparationCursor (Cursor)

def registers (effects : Flags) : List CReg := [.c, .m].filter effects.record

def summary (effects : Flags) : Summary := .barrier (registers effects)

theorem member (effects : Flags) (reg : CReg) :
    reg ∈ registers effects ↔ effects.record reg = true := by
  cases reg <;> simp [registers]

theorem unchanged (env : TranslationValidation.Environment) (effects : Flags)
    (records : ExecutionSimulation.Records) : Execution env (summary effects) records records :=
  ⟨[], .barrier (by simp), rfl⟩

theorem weaken (bounded : EffectInference.covers large small = true)
    (executed : Execution env (summary small) input output) :
    Execution env (summary large) input output := by
  obtain ⟨writes, represented, same⟩ := executed
  cases represented with
  | barrier allowed =>
      refine ⟨writes, .barrier ?_, same⟩
      intro w present
      have active := (member small w.reg).mp (allowed w present)
      apply (member large w.reg).mpr
      obtain ⟨ports, c, m⟩ := SparseSourceEffects.covers_iff _ _ |>.mp bounded
      cases reg : w.reg <;> cases flag : large.record w.reg <;>
        simp_all [Flags.record]

theorem sequence (first : Execution env (summary effects) input middle)
    (second : Execution env (summary effects) middle output) :
    Execution env (summary effects) input output := by
  obtain ⟨a, va, sa⟩ := first
  obtain ⟨b, vb, sb⟩ := second
  cases va with
  | barrier aa => cases vb with
    | barrier ab =>
        refine ⟨b ++ a, .barrier ?_, ?_⟩
        · intro w present
          exact (List.mem_append.mp present).elim (ab w) (aa w)
        · rw [RecordLedger.apply_append]
          exact sb.trans (RecordComposition.apply_lookup_congr _ _ _ sa)

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

theorem atom (env : TranslationValidation.Environment) (handlers : String → Flags)
    (matched : PreparationMatch.Atom code decls before source target after) :
    Execution env (summary (action handlers source)) before.records after.records := by
  cases matched with
  | ordinary matched =>
      cases matched with
      | meas hp hf fresh =>
          refine ⟨[⟨.c, _, _⟩], .barrier ?_, rfl⟩
          intro w present
          obtain rfl := List.mem_singleton.mp present
          simp [registers, action, body, Flags.write, Flags.record]
      | measP hp hf fresh =>
          refine ⟨[⟨‹CSite›.reg, _, _⟩], .barrier ?_, rfl⟩
          intro w present
          obtain rfl := List.mem_singleton.mp present
          apply (member _ _).mpr
          cases hr : (‹CSite›.reg) <;> simp [action, body, Flags.write, Flags.record, hr]
      | rotation hf hm => exact unchanged _ _ _
      | frame hf => exact unchanged _ _ _
      | conditional hs hf => exact unchanged _ _ _
  | preparation hk => exact unchanged _ _ _

theorem atoms (env : TranslationValidation.Environment) (handlers : String → Flags)
    (matched : List.Forall₂ (DynamicPreparationMatch.Matched code decls source target)
      before after) :
    ∀ output ∈ after, ∃ input ∈ before,
      Execution env (summary (action handlers source)) input.records output.records := by
  induction matched with
  | nil => intro output present; simp at present
  | cons matched rest ih =>
      intro output present
      rcases List.mem_cons.mp present with rfl | present
      · exact ⟨_, List.mem_cons_self, atom env handlers matched⟩
      · obtain ⟨input, member, execution⟩ := ih output present
        exact ⟨input, List.mem_cons_of_mem _ member, execution⟩

theorem replay (env : TranslationValidation.Environment) (handlers : String → Flags)
    (d : SparseReplay.Derivation code decls before source target after) :
    ∀ output ∈ after, ∃ input ∈ before,
      Execution env (summary (action handlers source)) input.records output.records := by
  induction d with
  | skip => intro output present; exact ⟨output, present, unchanged _ _ _⟩
  | leaf matched =>
      intro output present
      obtain ⟨reserved, member, execution⟩ := atoms env handlers matched output present
      obtain ⟨input, present, rfl⟩ := List.mem_map.mp member
      exact ⟨input, present, execution⟩
  | seq first second ia ib =>
      intro output present
      obtain ⟨middle, present, b⟩ := ib output present
      obtain ⟨input, present, a⟩ := ia middle present
      exact ⟨input, present, sequence
        (weaken (SparseSourceEffects.covers_left _ _) a)
        (weaken (SparseSourceEffects.covers_right _ _) b)⟩
  | guard inside selector ih =>
      intro output present
      rcases List.mem_append.mp present with present | present
      · exact ih output present
      · obtain ⟨input, inputMember, rfl⟩ := List.mem_map.mp present
        exact ⟨input, inputMember, unchanged _ _ _⟩

/-- The native stub's record extension is a conclusion of replay and inferred source effects;
callers do not supply exact recursive write histories. -/
theorem inferred (env : TranslationValidation.Environment) (earlier : Summary)
    (d : SparseReplay.Derivation code decls before
      (SourceExecution.expand gadgets fuel ctx program) target after) :
    ∀ output ∈ after, ∃ input ∈ before,
      RecursiveRecordExtension.Extension env earlier
        (.seq earlier (summary (body (EffectInference.lookup (EffectInference.infer gadgets))
          program))) input.records output.records := by
  intro output present
  obtain ⟨input, present, execution⟩ := replay env _ d output present
  exact ⟨input, present, .push .same (weaken
    (SparseSourceEffects.expanded _ (EffectInference.infer_checked gadgets) fuel ctx program)
    execution)⟩

#verify_clean member
#verify_clean unchanged
#verify_clean weaken
#verify_clean sequence
#verify_clean atom
#verify_clean atoms
#verify_clean replay
#verify_clean inferred

end FormalRV.Compile.RecursiveReturnHistory
