import FormalRV.Compile.ReportedSourceMultiplicity
import FormalRV.Examples.CompilerExport.ReportedSourceExamples
import FormalRV.Examples.CompilerExport.RecursiveLoopFixture
import FormalRV.Examples.CompilerExport.RecursiveLoopResourceFixture

/-! Bind actual native report multiplicities to source execution. A deliberately unary
summary of the binary source passes numerical/rank checks but fails this new obligation. -/
namespace FormalRV.CompilerExportTests.ReportedMultiplicityExamples

open FormalRV.Compile
open FormalRV.QParamPPM Instrument
open FormalRV.Shor.Program.GateLang (GExpr MapExpr)
open RecursiveResourceCheck

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def candidate := ReportedSourceMultiplicity.check RecursiveRankSecondFixture.source.gadgets
  ReportedSourceExamples.report

theorem accepted : candidate.isSome = true := by decide +kernel

def certificate := candidate.get accepted

theorem raw_source_associated :
    ArtifactRead.source ReportedTargetExamples.sourceBytes =
      some RecursiveRankSecondReport.source :=
  ReportedTargetExamples.source_read

theorem two_children (ctx : Context) : SelfCallMultiplicity.visits "walk" ctx
    certificate.gadget.body ≤ 2 :=
  certificate.immediate ctx

def unary : Report :=
  { ReportedSourceExamples.report with
    children := 1
    rows := ReportedSourceExamples.report.rows.map fun row ↦
      { row with solved := .mul (levels 1 ReportedSourceExamples.report.rank) row.localCost } }

theorem undercount_passes_numerical_check : (generate unary).isSome = true := by decide +kernel

theorem undercount_passes_rank_check :
    (ReportedSourceConstruction.generate RecursiveRankSecondFixture.source.gadgets unary).isSome =
      true := by decide +kernel

theorem binary_source_has_two_entries :
    SelfCallMultiplicity.visits "walk" { env := [("W", 0), ("d", 1)] }
      RecursiveRankSecondFixture.source.gadgets[0].body = 2 := by decide +kernel

theorem undercount_refused :
    (ReportedSourceMultiplicity.check RecursiveRankSecondFixture.source.gadgets unary).isSome =
      false := by decide +kernel

namespace Loop

def candidate := ReportedSourceMultiplicity.check RecursiveLoopFixture.source.gadgets
  RecursiveLoopResourceFixture.reports[0]

theorem accepted : candidate.isSome = true := by decide +kernel

def certificate := candidate.get accepted

theorem two_children (ctx : Context) : SelfCallMultiplicity.visits "walk" ctx
    certificate.gadget.body ≤ 2 :=
  certificate.immediate ctx

end Loop

namespace Lookup

def candidate := ReportedSourceMultiplicity.check LookupTargetFixture.source.gadgets
  ReportedSourceExamples.Lookup.report

theorem accepted : candidate.isSome = true := by decide +kernel

def certificate := candidate.get accepted

theorem reported_children (ctx : Context) :
    SelfCallMultiplicity.visits certificate.gadget.name ctx
      certificate.gadget.body ≤ ReportedSourceExamples.Lookup.report.children :=
  certificate.immediate ctx

end Lookup

def self : QParamPPMAST := .call "walk" [.var "W", .sub (.var "d") (.lit 1)] MapExpr.idM

def counted (body : QParamPPMAST) :=
  (SelfCallMultiplicity.generate "walk" body).map (·.1)

theorem head_first_multiplicity :
    counted (.forRangeH "j" (.lit 2) (.lit 4) self) = some 2 := by decide +kernel

theorem descending_multiplicity :
    counted (.forRangeDown "j" (.lit 2) self) = some 2 := by decide +kernel

theorem nested_multiplicity :
    counted (.forRange "i" (.lit 0) (.lit 2)
      (.forRangeDown "j" (.lit 2) self)) = some 4 := by decide +kernel

theorem empty_loop :
    counted (.forRange "i" (.lit 4) (.lit 2) (.app self (.app self self))) = some 0 := by
  decide +kernel

theorem symbolic_recursive_loop_refused :
    counted (.forRange "i" (.lit 0) (.var "n") self) = none := by decide +kernel

theorem symbolic_nonrecursive_loop :
    counted (.forRange "i" (.lit 0) (.var "n") (.frameP [])) = some 0 := by decide +kernel

def shifted : QParamPPMAST :=
  .forRange "j" (.var "d") (.add (.var "d") (.lit 2)) self

theorem shifted_span : counted shifted = some 2 := by decide +kernel

theorem shifted_head_first :
    counted (.forRangeH "j" (.add (.var "d") (.lit 2))
      (.add (.var "d") (.lit 4)) self) = some 2 := by decide +kernel

theorem reversed_span_empty :
    counted (.forRange "j" (.add (.var "d") (.lit 4))
      (.add (.var "d") (.lit 2)) self) = some 0 := by decide +kernel

theorem shifted_uniform (ctx : Context) :
    SelfCallMultiplicity.visits "walk" ctx shifted ≤ 2 :=
  ((SelfCallMultiplicity.generate "walk" shifted).get (by decide +kernel)).2.sound ctx

#verify_clean accepted
#verify_clean raw_source_associated
#verify_clean two_children
#verify_clean undercount_passes_numerical_check
#verify_clean undercount_passes_rank_check
#verify_clean binary_source_has_two_entries
#verify_clean undercount_refused
#verify_clean Loop.accepted
#verify_clean Loop.two_children
#verify_clean Lookup.accepted
#verify_clean Lookup.reported_children
#verify_clean head_first_multiplicity
#verify_clean descending_multiplicity
#verify_clean nested_multiplicity
#verify_clean empty_loop
#verify_clean symbolic_recursive_loop_refused
#verify_clean symbolic_nonrecursive_loop
#verify_clean shifted_span
#verify_clean shifted_head_first
#verify_clean reversed_span_empty
#verify_clean shifted_uniform

end FormalRV.CompilerExportTests.ReportedMultiplicityExamples
