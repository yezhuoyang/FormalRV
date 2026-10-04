import FormalRV.Compile.NativeResourceAudit
import FormalRV.Compile.NativeResourceConstruction
import FormalRV.Compile.ReplayAllocationTransport
import FormalRV.Examples.ResourceComposition.Loop
import FormalRV.Examples.ResourceComposition.Nested
import FormalRV.Examples.ResourceComposition.Recursive
import FormalRV.Examples.ResourceComposition.Guarded

/-! Fresh native files with whole-program allocation derivations. Parameter points are
explicit; these checks do not assert universal acceptance of the source families. The generic
certificate theorem supplies containment/disjointness in all four QEC address spaces. -/
namespace FormalRV.Examples.ResourceComposition.Audit
open FormalRV.Compile NativeResourceAudit TranslationValidation
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def environment (n : Nat) : Environment := { vars := [("n", n), ("e", 3)] }

theorem loop_instances : ([0, 1, 3].all fun n ↦
    (certify Loop.source Loop.target (environment n) 128 32).isOk) = true := by
  decide +kernel

theorem recursive_instances : ([0, 1, 3].all fun n ↦
    (certify Recursive.source Recursive.target (environment n) 128 32).isOk) = true := by
  decide +kernel

theorem nested_instance : (certify Nested.source Nested.target {} 128 32).isOk = true := by
  decide +kernel

def guardedEnvironment : Environment := { vars := [("i", 0), ("n", 2)] }

theorem guarded_instance :
    (certify Guarded.source Guarded.target guardedEnvironment 128 32).isOk = true := by
  decide +kernel

def guardedCertificate : ArtifactCertificate Guarded.actualSource Guarded.actualTarget
    Guarded.source Guarded.target Guarded.plans guardedEnvironment 128 32 :=
  ⟨Guarded.data_files_checked, ofAccepted guarded_instance⟩

def guardedRoot : NativeLoweringPlan.Plan := Guarded.plans[0].2

def guardedCode : FormalRV.QParamQEC.Syntax.CodeBlock := Guarded.target.codes[0]

def zeroOffset : ProgramRelocation.Offsets := ⟨.lit 0, .lit 0, .lit 0, .lit 0⟩

noncomputable def guardedSegment : NativeResourceConstruction.Segment guardedRoot :=
  (NativeResourceConstruction.generate guardedCode Guarded.target.mergedDecls guardedRoot).get
    (by decide +kernel)

noncomputable def guardedPlaced (env : Environment) :
    NativeResourceComposition.Certificate Guarded.target.gadgets 14 0 { environment := env }
      (ProgramRelocation.program zeroOffset 0 guardedRoot.step.target).spine
      {} ⟨12, 8, 0, 6⟩ := by
  have budget : 1 + guardedSegment.cost = 14 := by decide +kernel
  have start : guardedRoot.step.before.resources = NativePlanReservations.zero := by decide +kernel
  have finish : guardedRoot.step.after.resources =
      ⟨.lit 0, .lit 12, .lit 6, .lit 8⟩ := by decide +kernel
  simpa only [budget, start, finish, zeroOffset, NativeResourceRelocation.frame,
    NativePlanWindows.bases, NativePlanReservations.zero, Environment.eval,
    nexpr_eval, Nat.zero_add, Nat.add_zero] using
    guardedSegment.certificate Guarded.target.gadgets 0 { environment := env } zeroOffset 0

noncomputable def guardedComparison : EmittedSyntaxComparison.Compared
    (ProgramRelocation.program zeroOffset 0 guardedRoot.step.target).spine
    Guarded.target.body.spine :=
  (EmittedSyntaxComparison.generate 64 _ _).get (by decide +kernel)

/-- The actual saved target has bounded, disjoint allocations for every parameter environment.
The derivation is generated from its native plan, including nested runtime guards. -/
theorem guarded_all_parameters (env : Environment) :
    ∃ tree, GuardedTargetExecution.expand Guarded.target.gadgets 14 0
        { environment := env } Guarded.target.body.spine = .ok tree ∧
      ReservationTraversal.Windows {} ⟨12, 8, 0, 6⟩
        (DynamicFileScope.collect (GuardedTargetExecution.atoms tree)) := by
  let c := guardedPlaced env
  let result := guardedComparison.construct c.decoded guardedCode Guarded.target.mergedDecls
  refine ⟨result.tree, result.decoding.expands, ?_⟩
  rw [← ReplayAllocationTransport.emitted guardedComparison c.decoded
    guardedCode Guarded.target.mergedDecls]
  exact c.resources.windows

def loopCertificate : ArtifactCertificate Loop.actualSource Loop.actualTarget
    Loop.source Loop.target Loop.plans (environment 3) 128 32 :=
  ⟨Loop.data_files_checked, ofAccepted (List.all_eq_true.mp loop_instances 3 (by simp))⟩

def recursiveCertificate : ArtifactCertificate Recursive.actualSource Recursive.actualTarget
    Recursive.source Recursive.target Recursive.plans (environment 3) 128 32 :=
  ⟨Recursive.data_files_checked,
    ofAccepted (List.all_eq_true.mp recursive_instances 3 (by simp))⟩

def nestedCertificate : ArtifactCertificate Nested.actualSource Nested.actualTarget
    Nested.source Nested.target Nested.plans {} 128 32 :=
  ⟨Nested.data_files_checked, ofAccepted nested_instance⟩

theorem loop_endpoints :
    (certify Loop.source Loop.target (environment 3) 128 32).toOption.map
      (fun c ↦ (c.resources.after.physical, c.resources.after.record,
        c.resources.after.syndrome, c.resources.after.logical)) = some (136, 39, 96, 10) := by
  decide +kernel

theorem physical_understatement_refused :
    (certify Loop.source { Loop.target with progAnc := some (.lit 135) }
      (environment 3) 128 32).isOk = false := by
  decide +kernel

theorem classical_understatement_refused :
    (certify Loop.source { Loop.target with progC := some (.lit 95) }
      (environment 3) 128 32).isOk = false := by
  decide +kernel

theorem duplicate_body_refused :
    (certify Nested.source { Nested.target with body := .seq Nested.target.body Nested.target.body }
      {} 128 32).isOk = false := by
  decide +kernel

theorem omitted_parameter_refused :
    (certify Loop.source Loop.target {} 128 32).isOk = false := by
  decide +kernel

theorem exhausted_recursion_refused :
    (certify Recursive.source Recursive.target (environment 3) 128 1).isOk = false := by
  decide +kernel

theorem exhausted_syntax_refused :
    (certify Nested.source Nested.target {} 1 32).isOk = false := by
  decide +kernel

#verify_clean loop_instances
#verify_clean recursive_instances
#verify_clean nested_instance
#verify_clean guarded_instance
#verify_clean guardedCertificate
#verify_clean guardedSegment
#verify_clean guardedPlaced
#verify_clean guardedComparison
#verify_clean guarded_all_parameters
#verify_clean loopCertificate
#verify_clean recursiveCertificate
#verify_clean nestedCertificate
#verify_clean loop_endpoints
#verify_clean physical_understatement_refused
#verify_clean classical_understatement_refused
#verify_clean duplicate_body_refused
#verify_clean omitted_parameter_refused
#verify_clean exhausted_recursion_refused
#verify_clean exhausted_syntax_refused
end FormalRV.Examples.ResourceComposition.Audit
