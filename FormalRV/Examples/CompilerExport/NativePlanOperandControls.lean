import FormalRV.Compile.NativePlan.NativePlanOperands
import FormalRV.Examples.CompilerExport.ReservationLoopPlanFixture

/-! Corrupt real emitted operands without changing the surgery resource budget. -/
namespace FormalRV.CompilerExportTests.NativePlanOperandControls
open FormalRV.Compile NativeLoweringPlan
open FormalRV.QParamQEC.Syntax
open TranslationValidation CanonicalProtocolNormalization
open ReservationLoopPlanFixture (normalizedSource target plans)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def code : CodeBlock := target.codes[0]
def root : Plan := plans[0].2

noncomputable def measurement : Plan := ((NativePlanCoverage.nodes root).reverse.find? fun p ↦
  match p.step.source with | .meas _ _ | .measP _ _ => true | _ => false).getD root

noncomputable def actual : Protocol := (read measurement.step.target).getD
  (SurgeryEmission.emit code [] "" "" (.lit 0) (.lit 0) (.lit 0) (.lit 0))

noncomputable def change (f : LFactor → LFactor) : Plan :=
  let d := { data actual with factors := actual.target.map f }
  let body := d.protocol.instructions.foldl NativePlanCoverage.sequence .skip
  .node { measurement.step with target := body } []

noncomputable def mutations : List Plan :=
  [change (fun f ↦ { f with patch := .add f.patch (.lit 1) }),
   change (fun f ↦ { f with logical := .lit 1 }),
   change (fun f ↦ { f with lkind := .x }),
   change (fun f ↦ { f with lfam := "wrongFamily" }),
   change (fun f ↦ { f with boundDepth := f.boundDepth + 1 })]

noncomputable def rotation : Plan := ((NativePlanCoverage.nodes root).find? fun p ↦
  match p.step.source with | .ppmRot _ _ _ _ _ _ _ _ => true | _ => false).getD root

noncomputable def wrongRotation : Plan :=
  let body := match rotation.step.target with
    | .stmt (.ppmRot r) => .stmt (.ppmRot { r with
        raxis := r.raxis.map (fun f ↦ { f with patch := .add f.patch (.lit 1) }) })
    | body => body
  .node { rotation.step with target := body } []

noncomputable def preparation : Plan := ((NativePlanCoverage.nodes root).find? fun p ↦
  match p.step.source with | .prepMagic .cczState _ => true | _ => false).getD root

noncomputable def wrongPorts : Plan :=
  .node { preparation.step with after := { preparation.step.after with
    ports := preparation.step.after.ports.reverse } } []

noncomputable def wrongDepth : Plan :=
  .node { measurement.step with after := { measurement.step.after with
    depth := measurement.step.after.depth + 1 } } []

theorem actual_operands :
    NativePlanOperands.checkFile normalizedSource target plans = true := by decide +kernel

theorem previous_checks_miss_operand_errors :
    ∀ p ∈ mutations ++ [wrongRotation, wrongPorts, wrongDepth],
      NativePlanCoverage.check p = true ∧ NativePlanReservations.check p = true ∧
        NativePlanMeasurements.check code target.mergedDecls p = true := by decide +kernel

theorem operand_errors_refused :
    ∀ p ∈ mutations ++ [wrongRotation, wrongPorts, wrongDepth],
      NativePlanOperands.check code "LogicData" "LogicalAncilla" plans p = false := by
  decide +kernel

theorem uncertain_writer_blocks_lookup :
    NativePlanOperands.lookup (.var "i")
      [.uncertain (some (.var "j")) "conditional preparation",
       .prepared (.var "i") (.lit 3) 0] = none := by decide +kernel

theorem distinct_writer_preserves_lookup :
    NativePlanOperands.lookup (.var "i")
      [.uncertain (some (.add (.var "i") (.lit 1))) "conditional preparation",
       .prepared (.var "i") (.lit 3) 0] = some (.lit 3, 0) := by decide +kernel

#verify_clean actual_operands
#verify_clean previous_checks_miss_operand_errors
#verify_clean operand_errors_refused
#verify_clean uncertain_writer_blocks_lookup
#verify_clean distinct_writer_preserves_lookup
end FormalRV.CompilerExportTests.NativePlanOperandControls
