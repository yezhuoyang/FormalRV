import FormalRV.Compile.NativePlan.Resource.NativeResourceComposition
import FormalRV.Examples.ResourceComposition.Uniform

/-!
# Constructed resource evidence for the native loop body

This module builds both decoder and allocation evidence for the actual native loop body (`body`,
`actual_body`) using only its admitted leaf checks and recorded cursor seams. No decoded tree or band
proof is authored here. Parameters, synthesis arrays, enclosing frames and the call environment remain
arbitrary.
-/

namespace FormalRV.Examples.ResourceComposition.Constructed
open FormalRV.Compile NativePlanWindows TranslationValidation
open FormalRV.QParamQEC.Syntax

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

noncomputable def body (gadgets : List Gadget) (fuel : Nat) (ctx : TargetExecution.Context) :
    NativeResourceComposition.Certificate gadgets 4 fuel ctx Uniform.body.step.target.spine
      (bases ctx.environment ctx.frame Uniform.body.step.before.resources)
      (bases ctx.environment ctx.frame Uniform.body.step.after.resources) := by
  have first : Uniform.preparation.step.after.resources =
      Uniform.measurement.step.before.resources := by decide +kernel
  have second : Uniform.measurement.step.after.resources =
      Uniform.rotation.step.before.resources := by decide +kernel
  have start : Uniform.body.step.before.resources =
      Uniform.preparation.step.before.resources := by decide +kernel
  have finish : Uniform.body.step.after.resources =
      Uniform.rotation.step.after.resources := by decide +kernel
  have emitted : Uniform.body.step.target.spine =
      Uniform.preparation.step.target.spine ++ Uniform.measurement.step.target.spine ++
        Uniform.rotation.step.target.spine := by decide +kernel
  let tail := NativeResourceComposition.empty gadgets 0 fuel ctx
    (bases ctx.environment ctx.frame Uniform.rotation.step.after.resources)
  let rotated := NativeResourceComposition.rotation Uniform.rotation.step Uniform.rotationSpec
    (by decide +kernel) (by decide +kernel) tail
  let measured := NativeResourceComposition.measurement (code := Uniform.code)
    (decls := Loop.target.mergedDecls) (s := Uniform.measurement.step)
    (body := Uniform.measurement.step.target) (by decide +kernel)
    (by simpa only [second] using! rotated)
  let prepared := NativeResourceComposition.preparation .cczState
    (s := Uniform.preparation.step) (by decide +kernel) (by decide +kernel)
    (by simpa only [first] using! measured)
  simpa only [emitted, start, finish, List.append_nil, List.append_assoc] using! prepared

theorem actual_body (gadgets : List Gadget) (fuel : Nat) (ctx : TargetExecution.Context) :
    ∃ tree, GuardedTargetExecution.expand gadgets 4 fuel ctx Uniform.body.step.target.spine =
        .ok tree ∧
      ∃ result, ReservationProducer.certify
        (bases ctx.environment ctx.frame Uniform.body.step.before.resources) tree = some result ∧
        ReservationTraversal.Ordered result.after
          (bases ctx.environment ctx.frame Uniform.body.step.after.resources) :=
  ⟨(body gadgets fuel ctx).tree, (body gadgets fuel ctx).expanded,
    (body gadgets fuel ctx).produced⟩

#verify_clean body
#verify_clean actual_body
end FormalRV.Examples.ResourceComposition.Constructed
