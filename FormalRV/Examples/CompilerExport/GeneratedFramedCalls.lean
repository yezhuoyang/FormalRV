import FormalRV.Compile.Lowering.Calls.FramedTargetDerivation
import FormalRV.Compile.Source.SourceResourceFrame
import FormalRV.Compile.Target.TargetFuel
import FormalRV.Examples.CompilerExport.GeneratedCallFrames
import FormalRV.Examples.CompilerExport.CallReturnCorrect

/-! Decode the complete actual nested-call output uniformly in the source parameter and
all four enclosing bases. Also transport the source operands using the existing proved
partial CCZ overwrite and returned Y port, rather than a hand-written address table. -/
namespace FormalRV.CompilerExportTests.GeneratedFramedCalls

open FormalRV.Compile FormalRV.QParamQEC.Syntax
open CallReturnFixture (target)
open GeneratedCallFrames (context)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000

def candidate (n : Nat) :=
  TargetDerivationProducer.certify target.gadgets 16 2 (context n) target.body.spine

theorem accepted (n : Nat) : (candidate n).isSome = true := rfl

def localCertificate (n : Nat) := (candidate n).get (accepted n)

noncomputable def certificate (n : Nat) (outer : ValidationTraversal.CallFrame) :=
  FramedTargetDerivation.certificate (localCertificate n) outer

theorem whole_body (n : Nat) (outer : ValidationTraversal.CallFrame) :
    GuardedTargetExecution.expand target.gadgets 16 2
      (TargetCallFrame.reframe outer (context n)) target.body.spine =
        .ok (certificate n outer).tree := (certificate n outer).expands

theorem larger_fuel (n : Nat) (outer : ValidationTraversal.CallFrame)
    (syntaxBudget calls : Nat) :
    GuardedTargetExecution.expand target.gadgets (16 + syntaxBudget) (2 + calls)
      (TargetCallFrame.reframe outer (context n)) target.body.spine =
        .ok (certificate n outer).tree :=
  TargetFuel.expand_add _ _ _ _ _ _ _ _ (whole_body n outer)

theorem insufficient_calls (n : Nat) :
    (TargetDerivationProducer.certify target.gadgets 16 1 (context n)
      target.body.spine).isSome = false := rfl

theorem source_operands (n : Nat) (outer : ValidationTraversal.CallFrame) :
    ExecutionMatch.groundSource CallReturnCorrect.code
      (SourceResourceFrame.addressing outer "LogicalAncilla" (CallReturnCorrect.after n).addressing)
      (CallReturnCorrect.context n) CallReturnCorrect.operands =
        some (TranslationValidation.groundTarget
          (ResourceFrame.environment outer "LogicalAncilla" (CallReturnCorrect.env n))
          (outer.target "LogicalAncilla" CallReturnCorrect.last.target)) :=
  SourceResourceFrame.matching _ _ _ _ _ _ _ _
    (by change "LogicData" ≠ "LogicalAncilla"; decide +kernel)
    (CallReturnCorrect.factors n)

#verify_clean accepted
#verify_clean whole_body
#verify_clean larger_fuel
#verify_clean insufficient_calls
#verify_clean source_operands

end FormalRV.CompilerExportTests.GeneratedFramedCalls
