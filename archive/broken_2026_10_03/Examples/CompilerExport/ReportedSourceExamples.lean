import FormalRV.Compile.ReportedSourceConstruction
import FormalRV.Examples.CompilerExport.ReportedTargetExamples

/-! Uniform source expansion for the same native reports used by target construction.
The second-rank fixture deliberately uses folded tests/arguments accepted by OCaml. -/
namespace FormalRV.CompilerExportTests.ReportedSourceExamples

open FormalRV.Compile
open FormalRV.QParamPPM Instrument
open FormalRV.Shor.Program.GateLang (GExpr MapExpr)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def report := ReportedTargetExamples.report

def candidate := ReportedSourceConstruction.generate RecursiveRankSecondFixture.source.gadgets report

theorem accepted : candidate.isSome = true := by decide +kernel

def certificate := candidate.get accepted

theorem body_ready (ctx : Context) :
    SourceFuel.ready (SourceExecution.expand RecursiveRankSecondFixture.source.gadgets
      (ctx.index (.var "d")) ctx certificate.gadget.body) = true :=
  certificate.ready _ ctx (Nat.le_refl _)

theorem entry_value (ctx : Context) (width depth : GExpr) (placement : MapExpr) :
    (ctx.called certificate.gadget [width, depth] placement).index (.var report.rank) =
      ctx.index depth := by
  simp [Context.called, Context.index, certificate.formals, report,
    ReportedTargetExamples.report, RecursiveRankSecondReport.reports, nexpr_eval]

theorem call_ready (ctx : Context) (width depth : GExpr) (placement : MapExpr) :
    SourceFuel.ready (SourceExecution.expand RecursiveRankSecondFixture.source.gadgets
      (ctx.index depth + 1) ctx (.call "walk" [width, depth] placement)) = true := by
  simpa only [entry_value] using certificate.call_ready ctx [width, depth] placement
    (by rw [certificate.formals]; rfl)

theorem call_stable (ctx : Context) (width depth : GExpr) (placement : MapExpr) (extra : Nat) :
    SourceExecution.expand RecursiveRankSecondFixture.source.gadgets (ctx.index depth + 1 + extra)
      ctx (.call "walk" [width, depth] placement) =
    SourceExecution.expand RecursiveRankSecondFixture.source.gadgets (ctx.index depth + 1)
      ctx (.call "walk" [width, depth] placement) := by
  simpa only [entry_value] using certificate.call_stable ctx [width, depth] placement
    (by rw [certificate.formals]; rfl) extra

theorem program_ready (ctx : Context) :
    ((ArtifactRead.source ReportedTargetExamples.sourceBytes).bind fun file ↦
      file.progBody.map fun program ↦ SourceFuel.ready (SourceExecution.expand file.gadgets
        (ctx.index (.var "n") + 1) ctx program)) = some true := by
  rw [ReportedTargetExamples.source_read]
  change some (SourceFuel.ready (SourceExecution.expand RecursiveRankSecondFixture.source.gadgets
    (ctx.index (.var "n") + 1) ctx (.call "walk" [.var "W", .var "n"] MapExpr.idM))) = _
  rw [call_ready]

def recursiveCall (args : List GExpr) : QParamPPMAST := .call "walk" args MapExpr.idM

def check (p : QParamPPMAST) := ReportedSourceConstruction.read report false p

theorem missing_guard :
    (check (recursiveCall [.var "W", .sub (.var "d") (.lit 1)])).isSome = false := by
  decide +kernel

theorem runtime_guard : (check (.cond ⟨.lit 0, .c⟩
    (recursiveCall [.var "W", .sub (.var "d") (.lit 1)]))).isSome = false := by decide +kernel

theorem misplaced_rank : (check (.ite (.nonzero (.var "d"))
    (recursiveCall [.sub (.var "d") (.lit 1), .var "W"]) .nop)).isSome = false := by decide +kernel

theorem shadowed_rank : (check (.forRange "d" (.lit 0) (.lit 1)
    (.ite (.nonzero (.var "d"))
      (recursiveCall [.var "W", .sub (.var "d") (.lit 1)]) .nop))).isSome = false := by
  decide +kernel

theorem nondecreasing : (check (.ite (.nonzero (.var "d"))
    (recursiveCall [.var "W", .var "d"]) .nop)).isSome = false := by decide +kernel

#verify_clean accepted
#verify_clean body_ready
#verify_clean entry_value
#verify_clean call_ready
#verify_clean call_stable
#verify_clean program_ready
#verify_clean missing_guard
#verify_clean runtime_guard
#verify_clean misplaced_rank
#verify_clean shadowed_rank
#verify_clean nondecreasing

namespace Lookup

def report : RecursiveResourceCheck.Report := LookupResourceFixture.reports[0]

def candidate := ReportedSourceConstruction.generate LookupTargetFixture.source.gadgets report

theorem accepted : candidate.isSome = true := by decide +kernel

def certificate := candidate.get accepted

theorem body_ready (ctx : Context) :
    SourceFuel.ready (SourceExecution.expand LookupTargetFixture.source.gadgets
      (ctx.index (.var report.rank)) ctx certificate.gadget.body) = true :=
  certificate.ready _ ctx (Nat.le_refl _)

#verify_clean accepted
#verify_clean body_ready

end Lookup

end FormalRV.CompilerExportTests.ReportedSourceExamples
