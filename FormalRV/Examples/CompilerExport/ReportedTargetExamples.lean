import FormalRV.Compile.ReportedTargetConstruction
import FormalRV.Compile.ArtifactRead
import FormalRV.Compile.ArtifactText
import FormalRV.Compile.ArtifactReflection
import FormalRV.Examples.CompilerExport.RecursiveRankSecondFixture
import FormalRV.Examples.CompilerExport.RecursiveRankSecondReport
import FormalRV.Examples.CompilerExport.LookupTargetFixture
import FormalRV.Examples.CompilerExport.LookupResourceFixture

/-! Check an actual native recursive artifact whose rank is its second formal. The conclusion
is uniform decoding and fuel stability, not source histories or quantum correctness. -/
namespace FormalRV.CompilerExportTests.ReportedTargetExamples

open FormalRV.Compile
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

artifact_text_def sourceBytes from "compiler/test/fixtures/translation/RecursiveRankSecond.qppm"
artifact_text_def targetBytes from
  "FormalRV/Examples/CompilerExport/RecursiveRankSecondFixture.qec"
artifact_qec_def parsedTarget := ArtifactRead.target targetBytes

theorem source_read : ArtifactRead.source sourceBytes = some RecursiveRankSecondFixture.source := by
  unfold ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars sourceBytes
  simp only [String.toList_ofList]
  rfl

theorem target_read : ArtifactRead.target targetBytes = some parsedTarget := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars targetBytes
  simp only [String.toList_ofList]
  decide +kernel

theorem report_source_fresh : RecursiveRankSecondReport.sourceText = sourceBytes := rfl

def report : RecursiveResourceCheck.Report := RecursiveRankSecondReport.reports[0]

theorem rank_is_second : report.formals = ["W", "d"] ∧ report.rank = "d" := by decide

def candidate := ReportedTargetConstruction.generate parsedTarget.gadgets report
  "Surface" "LogicData" 256

theorem accepted : candidate.isSome = true := by decide +kernel

def certificate := candidate.get accepted

theorem body_decodes (ctx : TargetExecution.Context)
    (data : ctx.environment.dataFamily = "LogicData")
    (logical : ctx.logicalFamily = "LogicalAncilla") :
    ∃ budget tree, GuardedTargetExecution.expand parsedTarget.gadgets budget
      (RankedTargetConstruction.value ctx "d") ctx certificate.signature.gadget.gbody.spine =
        .ok tree := certificate.body_decodes ctx data logical

theorem call_stable (ctx : TargetExecution.Context) (width depth : IdxExpr)
    (bases : CallConvention.Bases) (data : ctx.environment.dataFamily = "LogicData")
    (logical : ctx.logicalFamily = "LogicalAncilla") :
    ∃ budget tree, ∀ extraBudget extraFuel,
      GuardedTargetExecution.expand parsedTarget.gadgets (budget + extraBudget)
        (ctx.environment.eval depth + 1 + extraFuel) ctx
        [.call "walk" (CallConvention.actuals [width, depth] bases
          "LogicData" "LogicalAncilla")] = .ok tree := by
  let produced := certificate.call ctx [width, depth] bases rfl data logical
  refine ⟨produced.budget, produced.tree, ?_⟩
  intro extraBudget extraFuel
  have entry : RankedTargetConstruction.value
      (CallConvention.enter ctx report.formals [width, depth] bases) report.rank =
        ctx.environment.eval depth := by
    simp [report, RecursiveRankSecondReport.reports, RankedTargetConstruction.value,
      CallConvention.enter, CallConvention.environment, TranslationValidation.Environment.eval,
      nexpr_eval, List.lookup]
  simpa only [entry] using
    certificate.call_stable ctx [width, depth] bases rfl data logical extraBudget extraFuel

theorem program_decodes (ctx : TargetExecution.Context)
    (data : ctx.environment.dataFamily = "LogicData")
    (logical : ctx.logicalFamily = "LogicalAncilla") :
    ∃ budget tree, GuardedTargetExecution.expand parsedTarget.gadgets budget
      (ctx.environment.eval (.var "n") + 1) ctx parsedTarget.body.spine = .ok tree := by
  obtain ⟨budget, tree, stable⟩ := call_stable ctx (.var "W") (.var "n")
    ⟨.lit 0, .lit 0, .lit 0, .lit 0, .lit 0⟩ data logical
  exact ⟨budget, tree, by simpa only [Nat.add_zero] using stable 0 0⟩

def zeroBases : CallConvention.Bases := ⟨.lit 0, .lit 0, .lit 0, .lit 0, .lit 0⟩

def selfCall (args : List IdxExpr) : Prog :=
  .call "walk" (CallConvention.actuals args zeroBases "LogicData" "LogicalAncilla")

def check (p : Prog) := ReportedTargetConstruction.read report "LogicData" 64 false [p]

theorem missing_guard :
    (check (selfCall [.var "W", .sub (.var "d") (.lit 1)])).isSome = false := by decide +kernel

theorem misplaced_rank : (check (.forRange "i" (.lit 0) (RankedTargetSyntax.positiveUpper "d")
    (selfCall [.sub (.var "d") (.lit 1), .var "W"]))).isSome = false := by decide +kernel

theorem shadowed_rank : (check (.forRange "d" (.lit 0) (RankedTargetSyntax.positiveUpper "d")
    (selfCall [.var "W", .sub (.var "d") (.lit 1)]))).isSome = false := by decide +kernel

theorem nondecreasing : (check (.forRange "i" (.lit 0) (RankedTargetSyntax.positiveUpper "d")
    (selfCall [.var "W", .var "d"]))).isSome = false := by decide +kernel

theorem invalid_report : (ReportedTargetConstruction.generate parsedTarget.gadgets
    { report with actuals := [[.var "W", .var "d"]] }
    "Surface" "LogicData" 256).isSome = false := by decide +kernel

#verify_clean source_read
#verify_clean target_read
#verify_clean report_source_fresh
#verify_clean rank_is_second
#verify_clean accepted
#verify_clean body_decodes
#verify_clean call_stable
#verify_clean program_decodes
#verify_clean missing_guard
#verify_clean misplaced_rank
#verify_clean shadowed_rank
#verify_clean nondecreasing
#verify_clean invalid_report

namespace Lookup

def report : RecursiveResourceCheck.Report := LookupResourceFixture.reports[0]

def candidate := ReportedTargetConstruction.generate LookupTargetFixture.target.gadgets report
  "Surface" "LogicData" 512

theorem accepted : candidate.isSome = true := by decide +kernel

def certificate := candidate.get accepted

theorem body_decodes (ctx : TargetExecution.Context)
    (data : ctx.environment.dataFamily = "LogicData")
    (logical : ctx.logicalFamily = "LogicalAncilla") :
    ∃ budget tree, GuardedTargetExecution.expand LookupTargetFixture.target.gadgets budget
      (RankedTargetConstruction.value ctx report.rank) ctx
      certificate.signature.gadget.gbody.spine = .ok tree :=
  certificate.body_decodes ctx data logical

#verify_clean accepted
#verify_clean body_decodes

end Lookup

end FormalRV.CompilerExportTests.ReportedTargetExamples
