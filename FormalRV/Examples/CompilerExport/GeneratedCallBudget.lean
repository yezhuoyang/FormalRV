import FormalRV.Compile.Source.SourceCallBudget
import FormalRV.Examples.CompilerExport.CallReturnFixture
import FormalRV.Examples.CompilerExport.ParametricFixtures
import FormalRV.Examples.CompilerExport.DescendingNestedFixture

/-! Call-depth certificates computed from actual OCaml-exported source trees. Loop trips and
parameter values are arbitrary. Malformed callees and hidden exhausted branches are controls. -/
namespace FormalRV.CompilerExportTests.GeneratedCallBudget

open FormalRV.Compile FormalRV.QParamPPM FormalRV.Shor.Program.GateLang

def source := CallReturnFixture.source.progBody.getD .nop

theorem nested_depth : SourceCallBudget.generate CallReturnFixture.source.gadgets 8 source =
    some 2 := by decide +kernel

theorem nested_ready (ctx : Instrument.Context) (fuel : Nat) (enough : 2 ≤ fuel) :
    SourceFuel.ready (SourceExecution.expand CallReturnFixture.source.gadgets fuel ctx source) =
      true := SourceCallBudget.ready nested_depth ctx fuel enough

theorem nested_stable (ctx : Instrument.Context) (fuel : Nat) (enough : 2 ≤ fuel) :
    SourceExecution.expand CallReturnFixture.source.gadgets fuel ctx source =
      SourceExecution.expand CallReturnFixture.source.gadgets 2 ctx source :=
  SourceCallBudget.stable nested_depth ctx fuel enough

theorem loop_depth : SourceCallBudget.generate ParametricRotationCall.source.gadgets 8
    (ParametricRotationCall.source.progBody.getD .nop) = some 1 := by decide +kernel

theorem loop_ready (ctx : Instrument.Context) (fuel : Nat) (enough : 1 ≤ fuel) :
    SourceFuel.ready (SourceExecution.expand ParametricRotationCall.source.gadgets fuel ctx
      (ParametricRotationCall.source.progBody.getD .nop)) = true :=
  SourceCallBudget.ready loop_depth ctx fuel enough

theorem call_free_zero : SourceCallBudget.generate DescendingNestedFixture.source.gadgets 0
    (DescendingNestedFixture.source.progBody.getD .nop) = some 0 := by decide +kernel

theorem insufficient_refused :
    SourceCallBudget.generate CallReturnFixture.source.gadgets 1 source = none := by decide +kernel

theorem missing_refused : SourceCallBudget.generate [] 8 source = none := by decide +kernel

def wrongArity := CallReturnFixture.source.gadgets.map fun g ↦
  if g.name == "refresh" then { g with params := [] } else g

theorem wrong_arity_refused : SourceCallBudget.generate wrongArity 8 source = none := by
  decide +kernel

def cycle : PPMGadgetEnv :=
  [⟨"again", [], .call "again" [] MapExpr.idM⟩]

theorem cycle_refused :
    SourceCallBudget.generate cycle 8 (.call "again" [] MapExpr.idM) = none := by decide +kernel

theorem guarded_missing_refused : SourceCallBudget.generate [] 8
    (.cond { reg := .c, idx := .lit 0 } (.call "absent" [] MapExpr.idM)) = none := by decide +kernel

#verify_clean nested_depth
#verify_clean nested_ready
#verify_clean nested_stable
#verify_clean loop_depth
#verify_clean loop_ready
#verify_clean call_free_zero
#verify_clean insufficient_refused
#verify_clean missing_refused
#verify_clean wrong_arity_refused
#verify_clean cycle_refused
#verify_clean guarded_missing_refused

end FormalRV.CompilerExportTests.GeneratedCallBudget
