import FormalRV.Compile.NativePlan.Resource.NativeResourceLoops
import FormalRV.Compile.NativePlan.Resource.NativeResourceConstruction
import FormalRV.Examples.ResourceComposition.Uniform
import FormalRV.Examples.ResourceComposition.Emitted

/-!
# Native loop body constructed after scoped relocation

This module constructs the actual native CCZ/surgery/rotation body after arbitrary scoped relocation
(`body`, `emitted`, `actual_placement`, `actual_body`) and the loop and file built from it (`loop`,
`file`, `accepted`, `certificate`). All four offsets, parameters, tables and outer gadget frames remain
symbolic.
-/

namespace FormalRV.Examples.ResourceComposition.Relocated
open FormalRV.Compile NativePlanWindows TranslationValidation
open FormalRV.QParamQEC.Syntax
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

noncomputable def body (gadgets : List Gadget) (fuel : Nat) (ctx : TargetExecution.Context)
    (offset : ProgramRelocation.Offsets) (above : Nat) :
    NativeResourceComposition.Certificate gadgets 4 fuel ctx
      (ProgramRelocation.program offset above Uniform.body.step.target).spine
      (bases ctx.environment (NativeResourceRelocation.frame ctx.environment ctx.frame offset)
        Uniform.body.step.before.resources)
      (bases ctx.environment (NativeResourceRelocation.frame ctx.environment ctx.frame offset)
        Uniform.body.step.after.resources) := by
  let built := (NativeResourceConstruction.generate Uniform.code Loop.target.mergedDecls
    Uniform.body).get (by decide +kernel)
  have budget : 1 + built.cost = 4 := by decide +kernel
  simpa only [budget] using built.certificate gadgets fuel ctx offset above

noncomputable def emittedBody : Prog := (match Uniform.loop.step.target with
  | .forRange _ _ _ b => some b | _ => none).get (by decide +kernel)

noncomputable def offset : ProgramRelocation.Offsets := NativePlanReservations.offsets
  (NativePlanReservations.advance Uniform.loop.step.before.resources Uniform.pitch (.var "i"))

theorem actual_placement : emittedBody =
    ProgramRelocation.program offset Uniform.loop.step.before.depth Uniform.body.step.target := by
  decide +kernel

noncomputable def emitted (gadgets : List Gadget) (fuel : Nat) (ctx : TargetExecution.Context) :
    NativeResourceComposition.Certificate gadgets 4 fuel ctx emittedBody.spine
      (bases ctx.environment (NativeResourceRelocation.frame ctx.environment ctx.frame offset)
        Uniform.body.step.before.resources)
      (bases ctx.environment (NativeResourceRelocation.frame ctx.environment ctx.frame offset)
        Uniform.body.step.after.resources) := by
  rw [actual_placement]
  exact body gadgets fuel ctx offset Uniform.loop.step.before.depth

theorem actual_body (gadgets : List Gadget) (fuel : Nat) (ctx : TargetExecution.Context) :
    ∃ tree, GuardedTargetExecution.expand gadgets 4 fuel ctx emittedBody.spine = .ok tree ∧
      ∃ result, ReservationProducer.certify
        (bases ctx.environment (NativeResourceRelocation.frame ctx.environment ctx.frame offset)
          Uniform.body.step.before.resources) tree = some result ∧
        ReservationTraversal.Ordered result.after
          (bases ctx.environment (NativeResourceRelocation.frame ctx.environment ctx.frame offset)
            Uniform.body.step.after.resources) :=
  ⟨(emitted gadgets fuel ctx).tree, (emitted gadgets fuel ctx).expanded,
    (emitted gadgets fuel ctx).produced⟩

noncomputable def cursor (env : Environment) (i : Nat) : ReservationTraversal.Bases :=
  NativePlanLoopWindows.advance (bases env {} Uniform.loop.step.before.resources)
    (bases env {} Uniform.pitch) i

def iteration (env : Environment) (i : Nat) : Environment := EnvironmentTransport.bind env "i" i

theorem iteration_start (env : Environment) (i : Nat) :
    bases (iteration env i) (NativeResourceRelocation.frame (iteration env i) {} offset)
      Uniform.body.step.before.resources = cursor env i := by
  have start : Uniform.body.step.before.resources = NativePlanReservations.zero := by
    decide +kernel
  rw [start]
  simpa [iteration, cursor, NativeResourceLoops.cursor, NativeResourceLoops.placement,
    offset, NativePlanReservations.advance, ArtifactSurface.foldIndex,
    Environment.eval, nexpr_eval] using
    NativeResourceLoops.placement_eval (start := Uniform.loop.step.before.resources)
      (by decide +kernel) (by decide +kernel) Uniform.native_pitch env {} i

theorem iteration_room (env : Environment) (i : Nat) (inside : i < env.eval (.var "n")) :
    ReservationTraversal.Ordered
      (bases (iteration env i) (NativeResourceRelocation.frame (iteration env i) {} offset)
        Uniform.body.step.after.resources) (cursor env (i + 1)) := by
  simpa [iteration, cursor, NativeResourceLoops.cursor, NativeResourceLoops.placement,
    offset, NativePlanReservations.advance, ArtifactSurface.foldIndex,
    Environment.eval, nexpr_eval] using
    NativeResourceLoops.placement_room (start := Uniform.loop.step.before.resources)
      (by decide +kernel) (by decide +kernel) Uniform.native_pitch env {} i
      (by simpa [Environment.eval, nexpr_eval] using inside)

noncomputable def loop (gadgets : List Gadget) (fuel : Nat) (env : Environment) :
    NativeResourceComposition.Certificate gadgets 5 fuel { environment := env }
      [.forRange "i" (.lit 0) (.var "n") emittedBody]
      (cursor env 0) (cursor env (env.eval (.var "n"))) := by
  have finish : NativePlanReservations.sameResources Uniform.loop.step.after.resources
      (NativePlanReservations.advance Uniform.loop.step.before.resources Uniform.pitch
        (.var "n")) = true := by decide +kernel
  have ending := NativePlanWindows.same_bases finish env {}
  let result := NativeResourceLoops.range Uniform.loop.step Uniform.body "i" (.lit 0)
    (.var "n") emittedBody Uniform.pitch (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (fun i _ ↦ body gadgets fuel
      { environment := EnvironmentTransport.bind env "i" (env.eval (.lit 0) + i) }
      _ Uniform.loop.step.before.depth)
    (NativeResourceComposition.empty gadgets 3 fuel { environment := env }
      (bases env {} Uniform.loop.step.after.resources))
  simpa only [ending, cursor, NativePlanLoopWindows.advance, bases,
    NativePlanReservations.advance, Environment.eval, ArtifactSurface.foldIndex_correct,
    nexpr_eval, Nat.zero_mul, Nat.add_zero,
    Nat.zero_add, List.cons_append, List.nil_append] using result

noncomputable def initial : NativeLoweringPlan.Plan :=
  ((NativePlanCoverage.nodes Uniform.root).find? fun p ↦
    match p.step.source with | .measP _ _ => true | _ => false).getD Uniform.root

noncomputable def initialPreparation : NativeLoweringPlan.Plan :=
  ((NativePlanCoverage.nodes Uniform.root).find? fun p ↦
    match p.step.source with | .prepMagic _ _ => true | _ => false).getD Uniform.root

noncomputable def file (env : Environment) (fuel : Nat) :
    NativeResourceComposition.Certificate Loop.target.gadgets 7 fuel { environment := env }
      Loop.target.body.spine {} (cursor env (env.eval (.var "n"))) := by
  have first : initial.step.after.resources = initialPreparation.step.before.resources := by
    decide +kernel
  have second : initialPreparation.step.after.resources = Uniform.loop.step.before.resources := by
    decide +kernel
  have start : initial.step.before.resources = NativePlanReservations.zero := by decide +kernel
  have actual : Loop.target.body.spine = initial.step.target.spine ++
      initialPreparation.step.target.spine ++ [.forRange "i" (.lit 0) (.var "n") emittedBody] := by
    decide +kernel
  let looping := loop Loop.target.gadgets fuel env
  let prepared := NativeResourceComposition.preparation .tState
    (s := initialPreparation.step) (by decide +kernel) (by decide +kernel)
    (by simpa [second, cursor, NativePlanLoopWindows.advance] using looping)
  let measured := NativeResourceComposition.measurement (code := Uniform.code)
    (decls := Loop.target.mergedDecls) (s := initial.step) (body := initial.step.target)
    (by decide +kernel) (by simpa only [first] using prepared)
  simpa only [actual, start, bases, NativePlanReservations.zero, Environment.eval,
    nexpr_eval, Nat.add_zero, List.append_assoc] using measured

theorem declared_cursor (env : Environment) (i : Nat) : cursor env i = Emitted.cursor env i := by
  simp [cursor, NativePlanLoopWindows.advance, bases, Uniform.loop, Uniform.root,
    Uniform.pitch, Loop.plans, NativePlanCoverage.nodes, NativeLoweringPlan.Plan.step,
    Environment.eval, nexpr_eval, Emitted.cursor, Emitted.n]

theorem accepted (count exponent : Nat) (tables : FormalRV.QEC.Parametric.IdxExpr.IdxArrEnv)
    (fuel : Nat) :
    (NativeResourceAudit.certify Loop.source Loop.target
      (Emitted.parameters count exponent tables) 7 fuel).isOk = true := by
  let env := Emitted.parameters count exponent tables
  apply (file env fuel).file_checked (Emitted.header_checked count exponent tables)
    (by rfl) (by rfl)
  apply NativeResourceAudit.within_complete
  rw [declared_cursor]
  exact Emitted.capacity env

noncomputable def certificate (count exponent : Nat)
    (tables : FormalRV.QEC.Parametric.IdxExpr.IdxArrEnv) (fuel : Nat) :
    NativeResourceAudit.ArtifactCertificate Loop.actualSource Loop.actualTarget
      Loop.source Loop.target Loop.plans (Emitted.parameters count exponent tables) 7 fuel :=
  ⟨Loop.data_files_checked, NativeResourceAudit.ofAccepted (accepted count exponent tables fuel)⟩

#verify_clean body
#verify_clean actual_placement
#verify_clean emitted
#verify_clean actual_body
#verify_clean iteration_start
#verify_clean iteration_room
#verify_clean loop
#verify_clean file
#verify_clean declared_cursor
#verify_clean accepted
#verify_clean certificate
end FormalRV.Examples.ResourceComposition.Relocated
