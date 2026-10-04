import FormalRV.Compile.NativePlan.NativePlanMeasurements
import FormalRV.Examples.CompilerExport.ReservationLoopPlanFixture

/-! Corrupt real surface-d3 measurement emission while retaining its instruction structure. -/
namespace FormalRV.CompilerExportTests.NativePlanMeasurementControls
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

noncomputable def change (f : Data → Data) : Plan :=
  let body := ((f (data actual)).protocol.instructions).foldl NativePlanCoverage.sequence .skip
  .node { measurement.step with target := body } []

noncomputable def lostSyndrome : Plan :=
  let stop := measurement.step.after
  let resources := { stop.resources with syndrome := measurement.step.before.resources.syndrome }
  .node { measurement.step with after := { stop with resources := resources } } []

noncomputable def rotation : Plan := ((NativePlanCoverage.nodes root).find? fun p ↦
  match p.step.source with | .ppmRot _ _ _ _ _ _ _ _ => true | _ => false).getD root

noncomputable def shiftedRotation : Plan :=
  let body := match rotation.step.target with
    | .stmt (.ppmRot r) => .stmt (.ppmRot { r with ranc := { r.ranc with lo := .lit 0 } })
    | body => body
  .node { rotation.step with target := body } []

noncomputable def lostRotationCursor : Plan :=
  let stop := rotation.step.after
  let resources := { stop.resources with physical := rotation.step.before.resources.physical }
  .node { rotation.step with after := { stop with resources := resources } } []

noncomputable def mutations : List Plan :=
  [change (fun d ↦ { d with helper := { d.helper with hi := d.helper.lo } }),
   change (fun d ↦ { d with checks := { d.checks with hi := d.checks.lo } }),
   change (fun d ↦ { d with outcome := { d.outcome with hi := d.outcome.lo } }),
   change (fun d ↦ { d with syndrome := { d.syndrome with hi := d.syndrome.lo } }),
   change (fun d ↦ { d with parent := none }),
   change (fun d ↦ { d with parent := d.parent.map (fun b ↦ { b with lo := d.helper.lo }) }),
   change (fun d ↦ { d with typeName := "undeclaredMerged" }), lostSyndrome,
   shiftedRotation, lostRotationCursor]

theorem actual_measurements :
    NativePlanMeasurements.checkFile normalizedSource target plans = true := by decide +kernel

theorem previous_checks_miss_measurement_errors :
    ∀ p ∈ mutations, NativePlanCoverage.check p = true ∧
      NativePlanReservations.check p = true := by decide +kernel

theorem measurement_errors_refused :
    ∀ p ∈ mutations, NativePlanMeasurements.check code target.mergedDecls p = false := by
  decide +kernel

#verify_clean actual_measurements
#verify_clean previous_checks_miss_measurement_errors
#verify_clean measurement_errors_refused
end FormalRV.CompilerExportTests.NativePlanMeasurementControls
