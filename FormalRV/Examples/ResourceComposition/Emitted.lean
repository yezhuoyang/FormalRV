import FormalRV.Examples.ResourceComposition.Uniform
import FormalRV.Compile.NativePlan.Resource.NativeResourceAudit

/-!
# Whole-file resource admission of the emitted ReservationLoop program

This module proves that the independently decoded, emitted ReservationLoop program has disjoint, bounded
allocations for every natural parameter value. This includes its `initialProtocol`, rebased loop body
(`loopBody`, `body_spine`, `decoded`), variable rotation workspace and zero-trip case; `capacity`,
`checked`, `allocation_admitted`, `header_checked` and `accepted` give the admission, and `certificate`
the resulting certificate. No sampled environment is an assumption.
-/

namespace FormalRV.Examples.ResourceComposition.Emitted
open FormalRV.Compile TranslationValidation FormalRV.QParamQEC.Syntax
open ReservationTraversal (Bases Ordered Window Windows Derivation)
open GuardedTargetExecution (Action atoms)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

noncomputable def loopBody : Prog := (match Uniform.loop.step.target with
  | .forRange _ _ _ body => some body | _ => none).get (by decide +kernel)
noncomputable def prep : Band := (match loopBody.spine with
  | .stmt (.alloc .logical b) :: _ => some b | _ => none).get (by decide +kernel)
noncomputable def protocol : Protocol := (readPrefix (loopBody.spine.drop 2)).get
  (by decide +kernel) |>.1
noncomputable def rotation : PpmRotSpec := (match loopBody.spine.getLast? with
  | some (.stmt (.ppmRot r)) => some r | _ => none).get (by decide +kernel)
noncomputable def initialProtocol : Protocol := (readPrefix Loop.target.body.spine).get
  (by decide +kernel) |>.1

def n (env : Environment) : Nat := env.eval (.var "n")
def iteration (env : Environment) (i : Nat) : Environment := EnvironmentTransport.bind env "i" i
def cursor (env : Environment) (i : Nat) : Bases :=
  ⟨31 + i * (n env - 1 + 33), 6 + i * (n env - 1 + 9), 24 + i * 24, 1 + i * 3⟩
noncomputable def bodyTree (env : Environment) : Action :=
  .seq (.atom (.preparation .cczState "LogicalAncilla"
    ((ValidationTraversal.offsetBand 0 prep).at env)))
    (.seq (.atom (.measurement env (({} : ValidationTraversal.CallFrame).protocol
      "LogicalAncilla" protocol)))
      (.seq (.atom (Uniform.rotationAction rotation env {})) .skip))
noncomputable def tree (env : Environment) : Action :=
  .seq (.atom (.measurement env (({} : ValidationTraversal.CallFrame).protocol
    "LogicalAncilla" initialProtocol)))
    (.seq (.atom (.preparation .tState "LogicalAncilla" (0, 1)))
      (.seq (GuardedTargetExecution.sequence
        ((List.range (n env)).map fun i ↦ bodyTree (iteration env i))) .skip))

theorem body_spine : loopBody.spine =
    [.stmt (.alloc .logical prep), .stmt (.magic .cczState (.lit 1) (some prep))] ++
      protocol.instructions ++ [.stmt (.ppmRot rotation)] := by decide +kernel

theorem file_spine : Loop.target.body.spine = initialProtocol.instructions ++
    [.stmt (.alloc .logical ⟨.lit 0, .lit 1⟩),
      .stmt (.magic .tState (.lit 1) (some ⟨.lit 0, .lit 1⟩)),
      .forRange "i" (.lit 0) (.var "n") loopBody] := by decide +kernel

noncomputable def body_decoding (env : Environment) (gadgets : List Gadget) (fuel : Nat) :
    TargetComposition.Derivation gadgets 4 fuel { environment := env }
      loopBody.spine (bodyTree env) := by
  rw [body_spine]
  refine TargetComposition.Derivation.preparation ?_
    (TargetComposition.Derivation.protocol protocol
      (TargetComposition.Derivation.primitive (.rotation _) ?_ .nil))
  · simp [GuardedTargetExecution.atomic, TargetExecution.expand, readPrefix,
      Environment.eval, nexpr_eval,
      Except.bind, Bind.bind, Except.pure, Pure.pure]
    rfl
  · simp [GuardedTargetExecution.atomic, TargetExecution.expand, readPrefix,
      Uniform.rotationAction, TargetExecution.Context.target,
      Except.bind, Bind.bind, Except.pure, Pure.pure]

theorem decoded (env : Environment) (fuel : Nat) :
    GuardedTargetExecution.expand Loop.target.gadgets 7 fuel { environment := env }
      Loop.target.body.spine = .ok (tree env) := by
  rw [file_spine]
  apply TargetComposition.Derivation.expands
  refine TargetComposition.Derivation.protocol initialProtocol
    (TargetComposition.Derivation.preparation ?_
      (TargetComposition.Derivation.range (fun i ↦ bodyTree (iteration env i)) ?_ .nil))
  · rfl
  · intro i _
    simpa [iteration, EnvironmentTransport.bind, Environment.eval,
      nexpr_eval] using body_decoding (iteration env i) Loop.target.gadgets fuel

theorem body_resources (env : Environment) (i : Nat) (inside : i < n env) :
    Derivation (cursor env i) (bodyTree (iteration env i)) (cursor env (i + 1)) := by
  refine Derivation.seq (finish := cursor env (i + 1))
    (middle := { cursor env i with logical := 1 + i * 3 + 3 }) (.atom ?_)
    (Derivation.seq (middle :=
      ⟨31 + i * (n env - 1 + 33) + 31, 6 + i * (n env - 1 + 9) + 6,
        24 + i * 24 + 24, 1 + i * 3 + 3⟩) (.atom ?_)
      (Derivation.seq (.atom ?_) (.skip _)))
  all_goals refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp [Ordered, Window, cursor, DynamicFileScope.collect,
      Uniform.rotationAction, ValidationTraversal.CallFrame.protocol,
      ValidationTraversal.offsetBand, prep, protocol, rotation, loopBody,
      Uniform.loop, Uniform.root, Loop.plans, NativePlanCoverage.nodes, readPrefix, List.lookup,
      NativeLoweringPlan.Plan.step, Prog.spine, Band.at, iteration, EnvironmentTransport.bind,
      Environment.eval, nexpr_eval, n, disjoint,
      Nat.add_mul, Nat.add_assoc] at * <;> omega

theorem file_resources (env : Environment) :
    Derivation {} (tree env) (cursor env (n env)) := by
  refine Derivation.seq (middle := ⟨31, 6, 24, 0⟩) (.atom ?_)
    (Derivation.seq (middle := cursor env 0) (.atom ?_)
      (Derivation.seq (ReservationTraversal.sequence (cursor env)
        (fun i ↦ bodyTree (iteration env i)) (n env) (body_resources env)) (.skip _)))
  all_goals refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp [Ordered, Window, cursor, DynamicFileScope.collect,
      ValidationTraversal.CallFrame.protocol, ValidationTraversal.offsetBand,
      initialProtocol, Loop.target, Prog.spine, readPrefix, Band.at, Environment.eval,
      nexpr_eval, disjoint]

noncomputable def declared (env : Environment) : Bases :=
  ⟨env.eval (Loop.target.progAnc.get (by decide +kernel)),
    env.eval (Loop.target.progC.get (by decide +kernel)),
    env.eval (Loop.target.progC.get (by decide +kernel)),
    env.eval ((match Loop.target.progFormals[1]? with
      | some (Formal.fam _ count _) => some count | _ => none).get (by decide +kernel))⟩

theorem capacity (env : Environment) : Ordered (cursor env (n env)) (declared env) := by
  simp [Ordered, cursor, declared, Loop.target, n, Environment.eval,
    nexpr_eval]
  omega

/-- Every allocation of the actual decoded file fits its actual declared address spaces. -/
theorem checked (env : Environment) :
    let bands := DynamicFileScope.collect (atoms (tree env))
    DynamicFileScope.checkBands (declared env).physical bands.physical = true ∧
      DynamicFileScope.checkBands (declared env).record bands.records = true ∧
      DynamicFileScope.checkBands (declared env).syndrome bands.syndrome = true ∧
      DynamicFileScope.checkBands (declared env).logical bands.logical = true := by
  have windows := (file_resources env).windows
  have room := capacity env
  exact ⟨windows.physical.checked room.1, windows.records.checked room.2.1,
    windows.syndrome.checked room.2.2.1, windows.logical.checked room.2.2.2⟩

/-- Success of the independent expansion and automatic allocation producer is uniform. -/
theorem allocation_admitted (env : Environment) (fuel : Nat) :
    ∃ actual, GuardedTargetExecution.expand Loop.target.gadgets 7 fuel
        { environment := env } Loop.target.body.spine = .ok actual ∧
      ∃ result : ReservationProducer.Certificate {} actual,
        ReservationProducer.certify {} actual = some result ∧
          Ordered result.after (declared env) := by
  obtain ⟨result, accepted, bounds⟩ :=
    ReservationProducer.complete (file_resources env) (Ordered.refl _)
  exact ⟨tree env, decoded env fuel, result, accepted, bounds.trans (capacity env)⟩

def parameters (count exponent : Nat) (tables : FormalRV.QEC.Parametric.IdxExpr.IdxArrEnv) :
    Environment := { vars := [("n", count), ("e", exponent)], arrays := tables }

theorem header_checked (count exponent : Nat) (tables : FormalRV.QEC.Parametric.IdxExpr.IdxArrEnv) :
    ValidationTraversal.validateHeader Loop.source Loop.target (parameters count exponent tables) =
      .ok ⟨Uniform.code, Loop.source.progBody.get (by decide +kernel),
        1, 1 + count * 3⟩ := by
  have namespaceChecked : ValidationTraversal.sourceNamespaceValid Loop.source = true := by
    decide +kernel
  have selectionChecked : ValidationTraversal.codeSelectionMatches "surface" 3 Uniform.code = true := by
    decide +kernel
  simp only [ValidationTraversal.validateHeader, namespaceChecked]
  simp [parameters, Loop.source, Loop.target, Uniform.code, Environment.eval, selectionChecked,
    nexpr_eval,
    List.lookup, Except.bind, Bind.bind, Except.pure, Pure.pure] at *
  rfl

/-- The public whole-file checker accepts all parameter values, not just the regression points. -/
theorem accepted (count exponent : Nat) (tables : FormalRV.QEC.Parametric.IdxExpr.IdxArrEnv)
    (fuel : Nat) :
    (NativeResourceAudit.certify Loop.source Loop.target
      (parameters count exponent tables) 7 fuel).isOk = true := by
  apply NativeResourceAudit.complete (header_checked count exponent tables)
    (by rfl) (by rfl) (decoded _ _) (file_resources _)
  exact capacity (parameters count exponent tables)

noncomputable def certificate (count exponent : Nat)
    (tables : FormalRV.QEC.Parametric.IdxExpr.IdxArrEnv) (fuel : Nat) :
    NativeResourceAudit.ArtifactCertificate Loop.actualSource Loop.actualTarget
      Loop.source Loop.target Loop.plans (parameters count exponent tables) 7 fuel :=
  ⟨Loop.data_files_checked, NativeResourceAudit.ofAccepted (accepted count exponent tables fuel)⟩

#verify_clean body_spine
#verify_clean file_spine
#verify_clean decoded
#verify_clean body_resources
#verify_clean file_resources
#verify_clean capacity
#verify_clean checked
#verify_clean allocation_admitted
#verify_clean header_checked
#verify_clean accepted
#verify_clean certificate
end FormalRV.Examples.ResourceComposition.Emitted

