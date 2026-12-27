import FormalRV.Compile.Lowering.Walk.Choice.ChoiceSyntax
import FormalRV.Examples.CompilerExport.ChoiceRecordsQuantum

/-! Construct retained choice syntax from the actual exported source. Measurements inside the
two loops keep their binder-extended environments. Decoding, sparse replay and returned histories
are conclusions; the continuation runs in the original environment. -/
namespace FormalRV.CompilerExportTests.ChoiceRecordsSyntax

open FormalRV.Compile FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (Prog)
open TranslationValidation (Environment)
open HierarchicalLowering
open ChoiceRecordsFixture ChoiceRecords
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def guard := (ProductionPredicate.lower predicate).getD (.lit 0)

theorem indexed : ProductionPredicate.lower predicate = some guard := rfl

def generatedBody : Prog := .seq (prep.output.program cfg)
  (.seq (measured.output.program cfg) (ChoiceSyntax.thenProgram cfg "rv_g0" "rv_e0" guard result))

def generatedTree (n : Nat) := TargetContinuation.attach (prep.output.tree cfg (environment n))
  (TargetContinuation.attach (measured.output.tree cfg (environment n))
    (ChoiceSyntax.thenTree cfg (environment n) "rv_g0" "rv_e0" guard result))

def budget := prep.output.budget + (measured.output.budget + ChoiceSyntax.thenBudget result)

noncomputable def decoding (n fuel : Nat) : TargetComposition.Derivation target.gadgets budget
    fuel (LocalLowering.targetContext cfg (environment n)) generatedBody.spine (generatedTree n) :=
  TargetContinuation.append (prep.output.decoding cfg (environment n) target.gadgets fuel)
    (TargetContinuation.append (measured.output.decoding cfg (environment n) target.gadgets fuel)
      (ChoiceSyntax.then_decoding cfg (environment n) target.gadgets fuel "rv_g0" "rv_e0"
        guard result))

theorem constructed (n fuel : Nat) : ∃ after,
    SparseReplay.Derivation cfg.code target.mergedDecls [start n]
      (SourceExecution.expand source.gadgets fuel (context n) (source.progBody.getD .nop))
      (DynamicPreparationMatch.spine (generatedTree n)) after ∧
    (∀ c ∈ after, SparseInvariant cfg (environment n) (context n) result.2.after c) ∧
    ContextHistory.Branches (environment n) {} result.2.after [start n] after := by
  have hp : prep.summary.Conditions cfg (environment n) target.mergedDecls := by
    intro item member
    change item ∈ prep.output.items at member
    exact conditions n item (by simp [items, member])
  have hm : measured.summary.Conditions cfg (environment n) target.mergedDecls := by
    intro item member
    change item ∈ measured.output.items at member
    exact conditions n item (by simp [items, member])
  have hc : result.1.Conditions cfg (environment n) target.mergedDecls := by
    constructor
    · intro item member
      change item ∈ result.1.left.output.items at member
      exact conditions n item (by simp [items, member])
    · intro item member
      change item ∈ result.1.right.output.items at member
      exact conditions n item (by simp [items, member])
  have ht : result.2.summary.Conditions cfg (environment n) target.mergedDecls := by
    intro item member
    change item ∈ result.2.output.items at member
    exact conditions n item (by simp [items, member])
  obtain ⟨prepared, prepReplay, prepValid, prepHistory⟩ := sparse_history cfg (environment n)
    (context n) target.mergedDecls source.gadgets fuel {} preparation [start n] prep
    (by decide +kernel) (by decide +kernel) prep_lowered hp (by simp)
    (by intro c member; rcases List.mem_singleton.mp member with rfl; exact entry n)
  obtain ⟨ready, measureReplay, measureValid, measureHistory⟩ := sparse_history cfg (environment n)
    (context n) target.mergedDecls source.gadgets fuel prep.after measurement prepared measured
    (by decide +kernel) (by decide +kernel) measure_lowered hm
    (prepReplay.nonempty (by simp)) prepValid
  obtain ⟨after, choiceReplay, choiceValid, choiceHistory⟩ := ChoiceSyntax.correct_then cfg
    (environment n) (context n) target.mergedDecls source.gadgets fuel measured.after predicate
    first second ending ready result "rv_g0" "rv_e0" guard (by decide +kernel) (by decide +kernel)
    choice_lowered indexed hc ht rfl rfl (measureReplay.nonempty (prepReplay.nonempty (by simp)))
    measureValid
  refine ⟨after, ?_, choiceValid, prepHistory.trans (measureHistory.trans choiceHistory)⟩
  simpa only [source_shape, generatedTree, TargetContinuation.spine_attach,
    SourceComposition.expansion, SourceExecution.expandBody] using!
      SparseReplay.Derivation.seq prepReplay (.seq measureReplay choiceReplay)

/-- The actual production choice uses exactly the bracket proved above. -/
theorem actual_loop_bounds :
    target.body.spine.filterMap (fun node ↦ match node with
      | .forRange name lo hi _ => some (name, lo, hi)
      | _ => none) = [("rv_g0", .lit 0, guard), ("rv_e0", .lit 0, .sub (.lit 1) guard)] := by
  decide +kernel

def generated := { target with body := generatedBody }

def certified (n : Fin 3) := FileQuantum.certify source generated (environment n) rfl 7 1 5
  ChoiceRecordsQuantum.place ChoiceRecordsQuantum.inventory budget 8 budget

theorem certified_accepted : ∀ n, (certified n).toOption.isSome = true := by decide +kernel

#verify_clean indexed
#verify_clean decoding
#verify_clean constructed
#verify_clean actual_loop_bounds
#verify_clean certified_accepted

end FormalRV.CompilerExportTests.ChoiceRecordsSyntax
