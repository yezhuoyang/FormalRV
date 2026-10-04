import FormalRV.Examples.CompilerExport.GuardNestedChoice
import FormalRV.Compile.RecursiveChoiceCoverage

/-! Whole-file construction for an actual guard/choice source, uniformly in its parameter.
The example supplies no header result, decoded tree, replay, histories, or scope-check result. -/
namespace FormalRV.CompilerExportTests.GuardNestedChoiceFile

open FormalRV.Compile FormalRV.QParamPPM
open GuardNestedChoiceFixture GuardNestedChoice
open ChoiceRecords (environment context start)
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

theorem header (n : Nat) : LocalLowering.InputHeader cfg source (environment n) := by
  refine ⟨by decide +kernel, rfl, ?_, by decide, by decide, by decide, ?_, rfl, rfl⟩
  · intro name member
    have same : name = "n" := List.mem_singleton.mp member
    subst name
    rfl
  · change ValidationTraversal.codeSelectionMatches "surface" 1 cfg.code = true
    decide +kernel

theorem operands (n : Nat) : ∀ item ∈ result.output.items,
    LocalLowering.OperandConditions cfg (environment n) item.op := by
  intro item member
  have valid := result.output.conditions_iff.mp (conditions n) item member
  cases equation : item.op with
  | prepare species source | frame target | conditional band target => trivial
  | rotation spec => simpa only [equation, LocalLowering.OperandConditions,
      LocalLowering.LocalConditions] using valid
  | measure target reg source =>
      simp only [equation, LocalLowering.LocalConditions] at valid
      exact ⟨valid.1, valid.2.2⟩

theorem data_within (n : Nat) : RecursiveChoice.DataWithin 1 (context n) body := by
  intro factor member isData
  change factor ∈ [_, _, _, _, _, _] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases isData
  all_goals exact ⟨0, rfl, by decide⟩

noncomputable def constructed (n fuel : Nat) :
    RecursiveChoice.FileReceipt cfg (environment n) source (.lit 1) result fuel :=
  RecursiveChoice.file_correct cfg (environment n) source body (.lit 1) result fuel
    (header n) rfl rfl rfl lowered (ChoiceRecords.entry n) (operands n)
    (ChoiceSpine.fresh n) (data_within n) rfl rfl rfl

theorem scope_checked (n fuel : Nat) : DynamicFileScope.check source generated (environment n)
    (SourceExecution.expand source.gadgets fuel (context n) body)
    (result.output.tree cfg (environment n)) = true :=
  (constructed n fuel).scope

/-- The old local bound ignores choices and would miss this invalid arm. -/
def invalidArm : QParamPPMAST := .ite (.isZero (.var "n")) .nop
  (.measP [⟨.lit 1, .z, .q⟩] ⟨.lit 0, .c⟩)

theorem local_bound_misses_arm (n : Nat) : LocalLowering.DataWithin 1 (context n) invalidArm := by
  simp [LocalLowering.DataWithin, LocalLowering.operands, invalidArm]

theorem recursive_bound_rejects_arm (n : Nat) :
    ¬ RecursiveChoice.DataWithin 1 (context n) invalidArm := by
  intro bound
  obtain ⟨i, site, tooSmall⟩ := bound ⟨.lit 1, .z, .q⟩ (by simp [invalidArm,
    RecursiveChoice.operands, LocalLowering.operands]) rfl
  have same : 1 = i := by simpa [context, CheckedExecution.sourceContext,
    Instrument.Context.site, Instrument.Context.index] using site
  omega

#verify_clean header
#verify_clean operands
#verify_clean data_within
#verify_clean constructed
#verify_clean scope_checked
#verify_clean local_bound_misses_arm
#verify_clean recursive_bound_rejects_arm

end FormalRV.CompilerExportTests.GuardNestedChoiceFile
