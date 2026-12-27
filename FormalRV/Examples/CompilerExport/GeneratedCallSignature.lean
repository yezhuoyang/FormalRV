import FormalRV.Compile.Lowering.RecordCompiler.DeclaredCallSignature
import FormalRV.Examples.CompilerExport.CallLoopFixture

/-! Admit actual exported refresh/wrapper signatures and reject malformed declarations.
These checks cover the call ABI only; body compatibility has its own independent proof. -/
namespace FormalRV.CompilerExportTests.GeneratedCallSignature

open FormalRV.Compile
open FormalRV.QParamQEC.Syntax
open CallLoopFixture (target)

set_option Elab.async false

def candidate := DeclaredCallSignature.generate target.gadgets "refresh" ["a", "r"]
  "Surface" "LogicData"

theorem accepted : candidate.isSome = true := by decide +kernel

def compiled := candidate.get accepted

theorem wrapper : (DeclaredCallSignature.generate target.gadgets "wrapper" ["a", "r"]
    "Surface" "LogicData").isSome = true := by decide +kernel

theorem resolves (env : TranslationValidation.Environment) (family : env.dataFamily = "LogicData")
    (args : List FormalRV.QEC.Parametric.IdxExpr) (bases : CallConvention.Bases)
    (arity : args.length = 2) :
    TargetExecution.called target.gadgets (CheckedExecution.targetContext env) "refresh"
      (CallConvention.actuals args bases "LogicData" "LogicalAncilla") =
      .ok (CallConvention.enter (CheckedExecution.targetContext env) ["a", "r"] args bases,
        compiled.gadget) := compiled.resolves env family args bases (by simpa using! arity.symm)

theorem undeclared : (DeclaredCallSignature.generate target.gadgets "absent" ["a", "r"]
    "Surface" "LogicData").isSome = false := by decide +kernel

theorem scalar_order : (DeclaredCallSignature.generate target.gadgets "refresh" ["r", "a"]
    "Surface" "LogicData").isSome = false := by decide +kernel

theorem wrong_code : (DeclaredCallSignature.generate target.gadgets "refresh" ["a", "r"]
    "LP2" "LogicData").isSome = false := by decide +kernel

theorem wrong_family : (DeclaredCallSignature.generate target.gadgets "refresh" ["a", "r"]
    "Surface" "OtherData").isSome = false := by decide +kernel

def missingBase : List Gadget :=
  [{ compiled.gadget with gformals := compiled.gadget.gformals.eraseIdx 2 }]

theorem missing_base : (DeclaredCallSignature.generate missingBase "refresh" ["a", "r"]
    "Surface" "LogicData").isSome = false := by decide +kernel

def duplicatedBase : List Gadget :=
  [{ compiled.gadget with gformals := compiled.gadget.gformals.set 2 (.idx "rv_recordbase") }]

theorem duplicated_base : (DeclaredCallSignature.generate duplicatedBase "refresh" ["a", "r"]
    "Surface" "LogicData").isSome = false := by decide +kernel

#verify_clean accepted
#verify_clean wrapper
#verify_clean resolves
#verify_clean undeclared
#verify_clean scalar_order
#verify_clean wrong_code
#verify_clean wrong_family
#verify_clean missing_base
#verify_clean duplicated_base

end FormalRV.CompilerExportTests.GeneratedCallSignature
