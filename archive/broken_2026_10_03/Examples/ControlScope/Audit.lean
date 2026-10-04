import FormalRV.Compile.NativePlanControlScope
import FormalRV.Compile.NativeResourceAudit
import FormalRV.Examples.ControlScope.Rotation
import FormalRV.Examples.ControlScope.Before.Unbound

/-! A control-name mutation changes the actual decoded magic requirement from five to
zero, although all node-local coverage checks still pass. The mandatory file gate now
rejects it. The frozen undeclared-scalar file was emitted by the old public R1 entry. -/
namespace FormalRV.Examples.ControlScope.Audit
open FormalRV.Compile NativeLoweringPlan FormalRV.QParamQEC.Syntax
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def capture : Prog → Prog
  | .seq (.forRange _ lo hi yes) no => .seq (.forRange "n" lo hi yes) no
  | p => p

def bad : File := { Rotation.target with body := capture Rotation.target.body }
def badPlans := Rotation.plans.map fun entry ↦ (entry.1,
  Plan.node {entry.2.step with target := capture entry.2.step.target} entry.2.children)

theorem local_coverage_misses_capture :
    badPlans.all (fun entry ↦ NativePlanCoverage.check entry.2) = true := by decide +kernel

theorem capture_refused : NativePlanPortBounds.checkFile Rotation.source bad badPlans = false := by
  decide +kernel

def magic (f : File) (n : Nat) : Option (List Nat) :=
  (GuardedTargetExecution.expand f.gadgets 10 5
    {environment := {vars := [("n", n)]}} f.body.spine).toOption.map fun tree ↦
      (GuardedTargetExecution.atoms tree).filterMap fun a ↦ match a with
      | .rotation r => some r.magic | _ => none

theorem changed_service_count : magic Rotation.target 5 = some [5] ∧ magic bad 5 = some [0] := by
  decide +kernel

theorem zero_branch : magic Rotation.target 0 = some [] := by decide +kernel

theorem current_scoped : QecScalarScope.checkFile Rotation.target = true := by decide +kernel

theorem unbound_refused : QecScalarScope.checkFile Before.Unbound.target = false := by decide +kernel

theorem unbound_source_read : ArtifactRead.source (Before.Unbound.sourceText.getD "") =
    some Before.Unbound.source := by
  unfold Before.Unbound.sourceText ArtifactRead.source ArtifactRead.lines
    ArtifactSurface.significantChars
  simp only [Option.getD_some, String.toList_ofList]
  rfl

theorem renamed_parameter_interface_refused : NativePlanPortBounds.checkFile Rotation.source
    { Rotation.target with params := ["other"] } Rotation.plans = false := by decide +kernel

theorem unused_extra_parameter_refused : NativePlanPortBounds.checkFile Rotation.source
    { Rotation.target with params := ["n", "other"] } Rotation.plans = false := by decide +kernel

def environment (n : Nat) : TranslationValidation.Environment := {vars := [("n", n)]}

theorem allocation_instances : ([0, 1, 5].all fun n ↦
    (NativeResourceAudit.certify Rotation.source Rotation.target (environment n) 10 5).isOk) = true := by
  decide +kernel

#verify_clean local_coverage_misses_capture
#verify_clean capture_refused
#verify_clean changed_service_count
#verify_clean zero_branch
#verify_clean current_scoped
#verify_clean unbound_refused
#verify_clean unbound_source_read
#verify_clean renamed_parameter_interface_refused
#verify_clean unused_extra_parameter_refused
#verify_clean allocation_instances
end FormalRV.Examples.ControlScope.Audit
