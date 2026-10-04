import FormalRV.Compile.FileCertificate.DynamicFileStructure
import FormalRV.Compile.Injection.RotationMatching
import FormalRV.Examples.CompilerExport.RotationFixtures

/-! Actual compiler exports distinguish logical indices within a high-rate code block.
Unresolved symbolic aliases are checked after evaluation, independently of the emitted flag. -/
namespace FormalRV.CompilerExportTests.RotationPortControls

open FormalRV.Compile FormalRV.QParamPPM FormalRV.QParamQEC.Syntax TranslationValidation

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option Elab.async false

def check (source : SourceFile) (target : File) (env : Environment) : Bool :=
  match target.codes, GuardedTargetExecution.expand target.gadgets 256 8
      (CheckedExecution.targetContext env) target.body.spine with
  | [code], .ok tree =>
    (DynamicReplayProducer.certifyAll code target.mergedDecls
      [DynamicFileStructure.initialCursor env]
      (SourceExecution.expand source.gadgets 8 (CheckedExecution.sourceContext env)
        (source.progBody.getD .nop)) tree).isSome
  | _, _ => false

def aliasEnvironment (aliased : Bool) : Environment :=
  { vars := [("e", 7), ("a", 0), ("b", if aliased then 0 else 1)] }

theorem distinct_symbolic_accepted :
    check RotationSymbolicAlias.source RotationSymbolicAlias.target (aliasEnvironment false) =
      true := by decide +kernel

theorem aliased_symbolic_refused :
    check RotationSymbolicAlias.source RotationSymbolicAlias.target (aliasEnvironment true) =
      false := by decide +kernel

def forgedFlag : File :=
  { RotationSymbolicAlias.target with body := match RotationSymbolicAlias.target.body with
    | .stmt (.ppmRot r) => .stmt (.ppmRot { r with rcommuting := true })
    | p => p }

theorem forged_flag_refused :
    check RotationSymbolicAlias.source forgedFlag (aliasEnvironment true) = false := by
  decide +kernel

theorem distinct_logical_ports_accepted :
    check RotationLogicalPorts.source RotationLogicalPorts.target
      { vars := [("e", 7)] } = true := by decide +kernel

theorem high_rate_axis :
    (GuardedTargetExecution.expand RotationLogicalPorts.target.gadgets 256 8
      (CheckedExecution.targetContext { vars := [("e", 7)] })
      RotationLogicalPorts.target.body.spine).map GuardedTargetExecution.atoms =
      .ok [.rotation ⟨false, 7, 5, (0, 2), (0, 4), 2, true,
        [("LogicData", 0, 0, .x), ("LogicData", 0, 1, .y), ("LogicData", 1, 0, .z)]⟩] := by
  rfl

#verify_clean distinct_symbolic_accepted
#verify_clean aliased_symbolic_refused
#verify_clean forged_flag_refused
#verify_clean distinct_logical_ports_accepted
#verify_clean high_rate_axis

end FormalRV.CompilerExportTests.RotationPortControls
