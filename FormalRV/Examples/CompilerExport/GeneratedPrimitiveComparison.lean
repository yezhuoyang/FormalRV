import FormalRV.Compile.SyntaxComparison.FlatBodyComparison
import FormalRV.Compile.Lowering.Scoped.Program.ScopedProgramFraming
import FormalRV.Compile.Lowering.RecordCompiler.Call.CallEntryState
import FormalRV.Examples.CompilerExport.RotationContextFixture

/-! The actual rotation example supplies a measurement/preparation/ppmrot prefix. Compare its
fresh reference lowering to the unmodified exported prefix for arbitrary parameter values and
call frames. A sign mutation is rejected before any parameter environment is chosen. -/
namespace FormalRV.CompilerExportTests.GeneratedPrimitiveComparison

open FormalRV.Compile FormalRV.QParamQEC.Syntax
open RotationContextFixture (source target)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

def initialBody : FormalRV.QParamPPM.QParamPPMAST :=
  match source.progBody.getD .nop with
  | .app first (.app second (.app third _)) => .app first (.app second third)
  | _ => .nop

def cfg : LocalLowering.Config := { code := target.codes[0] }
def offset : ProgramRelocation.Offsets := ⟨.lit 0, .lit 0, .lit 0, .lit 0⟩

def candidate := ScopedProgramLowering.lower cfg [] offset 0 1 0 CallEntryState.empty []
  target.mergedDecls initialBody

theorem lowered : candidate.isSome = true := by decide +kernel

def compiled := candidate.get lowered
def actual := target.body.spine.take 11
def compared := FlatBodyComparison.generate 30 (ScopedProgramFraming.relative compiled.2) actual

theorem compared_ok : compared.isSome = true := by decide +kernel

noncomputable def comparison (ctx : TargetExecution.Context) :=
  (compared.get compared_ok).construct cfg.code target.mergedDecls target.gadgets 0 ctx

theorem independently_decoded (ctx : TargetExecution.Context) :
    (TargetDerivationProducer.certify target.gadgets (compared.get compared_ok).budget 0 ctx
      actual).isSome = true := TargetDerivationComplete.accepted (comparison ctx).secondDecoding

def rotation := (actual.findSome? fun
  | .stmt (.ppmRot spec) => some spec
  | _ => none).get (by decide +kernel)

theorem changed_sign_refused :
    (PrimitiveSyntaxComparison.generate (.ppmRot rotation)
      (.ppmRot { rotation with rneg := !rotation.rneg })).isSome = false := by decide +kernel

theorem changed_magic_count_refused :
    (PrimitiveSyntaxComparison.generate (.ppmRot rotation)
      (.ppmRot { rotation with rmagic := .lit 9 })).isSome = false := by decide +kernel

#verify_clean lowered
#verify_clean compared_ok
#verify_clean independently_decoded
#verify_clean changed_sign_refused
#verify_clean changed_magic_count_refused

end FormalRV.CompilerExportTests.GeneratedPrimitiveComparison
