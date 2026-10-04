import FormalRV.Compile.Lowering.RecordCompiler.LinkedRecordCompilerCertificate
import FormalRV.Examples.CompilerExport.GeneratedCallFrames

/-! A checked counterexample to the old receipt's unrestricted target environment domain.
The actual QEC declaration fixes LogicData; changing only the decoder's family must fail at
every budget. This motivates the explicit declaration hypothesis in the new call interface. -/
namespace FormalRV.CompilerExportTests.RetainedFamilyDomain

open FormalRV.Compile
open CallReturnFixture (target)
open GeneratedCallFrames (request)

set_option maxRecDepth 30000

def wrongFamily : TranslationValidation.Environment := { dataFamily := "DifferentData" }

def call : List FormalRV.QParamQEC.Syntax.Prog := [.call request.1 request.2]

theorem refused (budget fuel : Nat) :
    (GuardedTargetExecution.expand target.gadgets budget fuel
      (RelocatedSurgerySyntax.context wrongFamily) call).isOk = false := by
  cases budget with
  | zero => rfl
  | succ budget => cases fuel <;> rfl

theorem unrestricted_impossible
    (cfg : LocalLowering.Config) (scope : List SymbolicSelectorRange.Bound)
    (offset : ProgramRelocation.Offsets) (above depth : Nat)
    (gadgets : FormalRV.QParamPPM.PPMGadgetEnv)
    (decls : List (String × String × Nat)) (serial : Nat) (before : RecordContextLowering.State)
    (source : FormalRV.QParamPPM.QParamPPMAST) (after : RecordContextLowering.State) (next : Nat) :
    ¬Nonempty (LinkedRecordCompilerCertificate.Receipt cfg scope offset above depth gadgets decls
      serial before source ⟨after, call, next⟩ target.gadgets) := by
  intro ⟨receipt⟩
  have decoded := (receipt.decoding wrongFamily (receipt.targetFuel wrongFamily) le_rfl).expands
  have impossible := refused (receipt.budget wrongFamily) (receipt.targetFuel wrongFamily)
  rw [decoded] at impossible
  cases impossible

#verify_clean refused
#verify_clean unrestricted_impossible

end FormalRV.CompilerExportTests.RetainedFamilyDomain
