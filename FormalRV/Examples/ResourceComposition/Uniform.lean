import FormalRV.Compile.NativePlan.NativePlanLoopWindows
import FormalRV.Examples.ResourceComposition.Loop

/-!
# Symbolic resource composition for the variable-workspace native loop

This module gives symbolic resource composition for the actual variable-workspace native loop. The body
contains CCZ preparation, lattice surgery and symbolic rotation (`preparation`, `measurement`,
`rotation`), and `body_derivation`, `body_decoded`, `body_windows`, `native_pitch`, `loop_windows` and
`body_producer` compose them. All parameter/array values and gadget frames are quantified. The final
theorem bounds the schedule checked by the native loop-placement pass. The companion module `Emitted`
proves whole-file interpreter admission for this example.
-/

namespace FormalRV.Examples.ResourceComposition.Uniform
open FormalRV.Compile NativeLoweringPlan NativePlanReservations NativePlanWindows
open TranslationValidation FormalRV.QParamQEC.Syntax
open ReservationTraversal (Windows Derivation Ordered)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def root : Plan := Loop.plans[0].2
noncomputable def loop : Plan := ((NativePlanCoverage.nodes root).find? fun p ↦
  match p.step.source with | .forRange _ _ _ _ => true | _ => false).getD root
noncomputable def body : Plan := loop.children[0]?.getD root
noncomputable def preparation : Plan := ((NativePlanCoverage.nodes body).find? fun p ↦
  match p.step.source with | .prepMagic _ _ => true | _ => false).getD root
noncomputable def measurement : Plan := ((NativePlanCoverage.nodes body).find? fun p ↦
  match p.step.source with | .measP _ _ => true | _ => false).getD root
noncomputable def rotation : Plan := ((NativePlanCoverage.nodes body).find? fun p ↦
  match p.step.source with | .ppmRot _ _ _ _ _ _ _ _ => true | _ => false).getD root

def code : CodeBlock := Loop.target.codes[0]'(by decide +kernel)
noncomputable def protocol : Protocol := (read measurement.step.target).get (by decide +kernel)
noncomputable def prepBand : Band := (match preparation.step.target.spine with
  | .stmt (.alloc .logical b) :: _ => some b | _ => none).get (by decide +kernel)
noncomputable def rotationSpec : PpmRotSpec := (match rotation.step.target with
  | .stmt (.ppmRot r) => some r | _ => none).get (by decide +kernel)
noncomputable def pitch : Resources := loop.step.loopPitch.get (by decide +kernel)

noncomputable def measurementCertificate : NativePlanMeasurements.Certificate code
    Loop.target.mergedDecls measurement.step.before.resources measurement.step.after.resources
    protocol := (NativePlanMeasurements.generate code Loop.target.mergedDecls
      measurement.step.before.resources measurement.step.after.resources protocol).get
        (by decide +kernel)

def rotationAction (r : PpmRotSpec) (env : Environment) (frame : ValidationTraversal.CallFrame) :
    TargetExecution.Action := .rotation {
  negative := r.rneg, exponent := env.eval r.rexp, magic := env.eval r.rmagic,
  ancilla := (ValidationTraversal.offsetBand frame.physical r.ranc).at env,
  records := (ValidationTraversal.offsetBand frame.record r.rbits).at env,
  rounds := env.eval r.rrounds, commuting := r.rcommuting,
  factors := groundTarget env (frame.target "LogicalAncilla" r.raxis) }

noncomputable def tree (env : Environment) (frame : ValidationTraversal.CallFrame) :
    GuardedTargetExecution.Action :=
  .seq (.atom (.preparation .cczState "LogicalAncilla"
    ((ValidationTraversal.offsetBand frame.logical prepBand).at env)))
    (.seq (.atom (.measurement env (frame.protocol "LogicalAncilla" protocol)))
      (.seq (.atom (rotationAction rotationSpec env frame)) .skip))

theorem body_spine : body.step.target.spine =
    [.stmt (.alloc .logical prepBand), .stmt (.magic .cczState (.lit 1) (some prepBand))] ++
      protocol.instructions ++ [.stmt (.ppmRot rotationSpec)] := by decide +kernel

theorem body_derivation (env : Environment) (frame : ValidationTraversal.CallFrame) :
    Derivation (bases env frame body.step.before.resources) (tree env frame)
      (bases env frame body.step.after.resources) := by
  have prep := preparation_windows 3
    (s := preparation.step) (by decide +kernel)
    (band := prepBand) (rest := preparation.step.target.spine.tail) (by decide +kernel)
    env frame .cczState "LogicalAncilla"
  have meas := measurement_derivation measurementCertificate env frame "LogicalAncilla"
  have rot := rotation_windows rotationSpec
    (start := rotation.step.before.resources) (stop := rotation.step.after.resources)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) env frame "LogicalAncilla"
  have first : preparation.step.after.resources = measurement.step.before.resources := by
    decide +kernel
  have second : measurement.step.after.resources = rotation.step.before.resources := by
    decide +kernel
  have entry : body.step.before.resources = preparation.step.before.resources := by decide +kernel
  have exitState : body.step.after.resources = rotation.step.after.resources := by decide +kernel
  rw [entry, exitState]
  exact Derivation.seq (first ▸ Derivation.atom prep)
    (Derivation.seq (second ▸ meas) (Derivation.seq (Derivation.atom rot) (.skip _)))

theorem body_decoded (env : Environment) (frame : ValidationTraversal.CallFrame)
    (gadgets : List Gadget) (fuel : Nat) :
    GuardedTargetExecution.expand gadgets 4 fuel
      { environment := env, frame := frame } body.step.target.spine = .ok (tree env frame) := by
  rw [body_spine]
  apply TargetComposition.Derivation.expands
  refine TargetComposition.Derivation.preparation ?_
    (TargetComposition.Derivation.protocol protocol
      (TargetComposition.Derivation.primitive (.rotation _) ?_ .nil))
  · simp [GuardedTargetExecution.atomic, TargetExecution.expand, readPrefix,
      Environment.eval, nexpr_eval,
      Except.bind, Bind.bind, Except.pure, Pure.pure]
    rfl
  · simp [GuardedTargetExecution.atomic, TargetExecution.expand, readPrefix, rotationAction,
      TargetExecution.Context.target, Except.bind, Bind.bind, Except.pure, Pure.pure]

theorem body_windows (env : Environment) :
    Windows {} (bases env {} body.step.after.resources)
      (DynamicFileScope.collect (GuardedTargetExecution.atoms (tree env {}))) := by
  have start : body.step.before.resources = zero := by decide +kernel
  simpa only [start, bases, zero, Environment.eval, nexpr_eval,
    Nat.add_zero, Nat.zero_add] using! (body_derivation env {}).windows

theorem native_pitch : pitches "i" (.lit 0) (.var "n") body.step.after.resources pitch = true := by
  decide +kernel

theorem loop_windows (env : Environment) (base : ReservationTraversal.Bases) :
    Windows base
      (NativePlanLoopWindows.advance base (bases env {} pitch) (env.eval (.var "n")))
      (NativePlanLoopWindows.schedule base (bases env {} pitch) (env.eval (.var "n"))
        (fun i ↦ DynamicFileScope.collect (GuardedTargetExecution.atoms
          (tree (EnvironmentTransport.bind env "i" i) {})))) := by
  simpa only [Environment.eval, nexpr_eval, Nat.sub_zero, Nat.zero_add]
    using! NativePlanLoopWindows.windows native_pitch env base
      (fun i ↦ DynamicFileScope.collect (GuardedTargetExecution.atoms
        (tree (EnvironmentTransport.bind env "i" i) {}))) (fun i _ ↦ by
          simpa only [Environment.eval, nexpr_eval, Nat.zero_add]
            using! body_windows (EnvironmentTransport.bind env "i" i))

theorem body_producer (env : Environment) (frame : ValidationTraversal.CallFrame) :
    ∃ result : ReservationProducer.Certificate (bases env frame body.step.before.resources)
        (tree env frame),
      ReservationProducer.certify (bases env frame body.step.before.resources) (tree env frame) =
        some result ∧ Ordered result.after (bases env frame body.step.after.resources) :=
  ReservationProducer.complete (body_derivation env frame) (Ordered.refl _)

#verify_clean measurementCertificate
#verify_clean body_spine
#verify_clean body_derivation
#verify_clean body_decoded
#verify_clean body_windows
#verify_clean native_pitch
#verify_clean loop_windows
#verify_clean body_producer
end FormalRV.Examples.ResourceComposition.Uniform
