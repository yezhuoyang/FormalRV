import FormalRV.Compile.Lowering.Scoped.Control.ScopedControlFraming
import FormalRV.Compile.Lowering.RecordCompiler.Call.CallFrameEntry
import FormalRV.Examples.CompilerExport.CallLoopFixture

/-! The actual parsed refresh body exercises generic scoped-body framing at every caller
environment and base tuple. Its rendered instructions agree with the saved OCaml export. -/
namespace FormalRV.CompilerExportTests.GeneratedBodyFraming

open FormalRV.Compile FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open CallLoopFixture (source target)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

def cfg : LocalLowering.Config := { code := target.codes[0] }

def candidate := ScopedControlLowering.lower (CallEntryState.config cfg) 2
  CallEntryState.empty source.gadgets[0].body

theorem compiled_ok : candidate.toOption.isSome = true := by decide +kernel

def compiled := candidate.toOption.get compiled_ok

theorem local_checked : ScopedControlFraming.check 0 compiled.2 = true := by decide +kernel

theorem names (serial : Nat) : cfg.dataFamily ++ "Merged" ++ toString serial ≠
    "LogicalAncilla" := by
  intro equal
  have size := congrArg String.length equal
  simp only [String.length_append] at size
  change 15 + serial.repr.length = 14 at size
  omega

theorem printed : compiled.1.instructions.flatMap (ArtifactSurface.program 0) =
    target.gadgets[0].gbody.spine.flatMap (ArtifactSurface.program 0) := by decide +kernel

noncomputable def body (env : Environment) (args : List IdxExpr) (bases : CallConvention.Bases) :=
  ScopedControlFraming.construct compiled.2 local_checked names SymbolicCallEntry.offsets
    (CallConvention.environment env ["a", "r"] args bases) target.gadgets 0 target.mergedDecls

theorem independently_decoded (env : Environment) (args : List IdxExpr)
    (bases : CallConvention.Bases) :
    (TargetDerivationProducer.certify target.gadgets compiled.2.budget 0
      (CallConvention.enter (CheckedExecution.targetContext env) ["a", "r"] args bases)
      compiled.1.instructions).isSome = true := by
  rw [← CallFrameEntry.entered env ["a", "r"] args bases (by decide +kernel)]
  exact TargetDerivationComplete.accepted (body env args bases).decoding

theorem related (env : Environment) (args : List IdxExpr) (bases : CallConvention.Bases) :
    List.Forall₂ (TargetReplayTransport.Relates cfg.code target.mergedDecls)
      (DynamicPreparationMatch.spine (compiled.2.tree SymbolicCallEntry.offsets 0
        (CallConvention.environment env ["a", "r"] args bases)))
      (DynamicPreparationMatch.spine (body env args bases).tree) :=
  (body env args bases).compatible

def operands : LTarget := (compiled.1.instructions.findSome? fun
  | .stmt (.mergeOp factors _) => some factors
  | _ => none).getD []

theorem operands_local : CallLocalOperands.check 0 operands = true := by decide +kernel

def erased : LTarget := operands.map fun f ↦ { f with boundDepth := 0 }

theorem erased_not_local : CallLocalOperands.check 0 erased = false := by decide +kernel

theorem erased_changes_address :
    TranslationValidation.groundTarget {} (LogicalRelocation.target (.lit 3) 0 erased) ≠
      TranslationValidation.groundTarget {}
        (({ logical := 3 } : ValidationTraversal.CallFrame).target "LogicalAncilla" erased) := by
  decide +kernel

#verify_clean compiled_ok
#verify_clean local_checked
#verify_clean names
#verify_clean printed
#verify_clean independently_decoded
#verify_clean related
#verify_clean operands_local
#verify_clean erased_not_local
#verify_clean erased_changes_address

end FormalRV.CompilerExportTests.GeneratedBodyFraming
