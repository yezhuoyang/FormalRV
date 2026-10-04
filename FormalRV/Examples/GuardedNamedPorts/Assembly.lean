import FormalRV.Examples.GuardedNamedPorts.Opaque
import FormalRV.QParamSpecSys.Guarded.GuardedNamedBoundary

/-! Register the proved batch family under its actual named source contract. The source
planner builds the caller directly from the parsed file, keeping the callee as one call leaf.
The same actual paths have canonical opaque admission and physical upper/lower certificates.
-/
namespace FormalRV.Examples.GuardedNamedPorts.Assembly
open List FormalRV.System.SysProg FormalRV.QParamSpecSys
open Materialize SystemInstrumentPaths SystemInstrumentTrace GuardedBoundaryAssembly
open Opaque
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

theorem resolved_parent (slow : Bool) :
    (parent slow).gadget = (file slow).gadgets[1]'(by cases slow <;> decide +kernel) := by
  cases slow <;> decide +kernel

theorem parent_choices (slow : Bool) (trace : List Event)
    (allowed : (parent slow).allowed trace) : ∃ a b, trace = localEvents slow a b := by
  unfold GuardedNamedInterface.Certificate.allowed at allowed
  rw [resolved_parent] at allowed
  cases slow
  all_goals
    rcases allowed with ⟨first, _, left, tail, rfl⟩
    rcases tail with ⟨second, _, right, rfl, rfl⟩
    rcases left with ⟨_, _, rfl, (rfl | rfl), rfl⟩
  all_goals rcases right with ⟨_, _, rfl, (rfl | rfl), rfl⟩
  all_goals first
    | exact ⟨false, false, rfl⟩
    | exact ⟨false, true, rfl⟩
    | exact ⟨true, false, rfl⟩
    | exact ⟨true, true, rfl⟩

def family (slow : Bool) : Callee (timing slow) (env slow)
    (VerifiedResources.factoryDemand [])
    (GuardedNamedBoundary.callLanguages (file slow).gadgets (file slow).witness 1
      "batch" [1, 0, 2] (startNs slow)) := by
  have localProof : ∀ trace, (parent slow).allowed trace →
      ∃ protocol, ∃ impl : GuardedCallInterface.Implementation (timing slow) (env slow)
        (VerifiedResources.factoryDemand []) (parent slow).inferred.interface protocol trace,
          impl.summary.outputs.length = (parent slow).returned := by
    intro trace allowed
    obtain ⟨a, b, rfl⟩ := parent_choices slow trace allowed
    exact ⟨entryProtocol slow, implementation slow a b,
      by cases slow <;> cases a <;> cases b <;> decide +kernel⟩
  simpa only [SourceCompletion.start, Time.toNs,
    nexpr_eval, List.map_cons, List.map_nil, Nat.zero_add]
    using GuardedNamedBoundary.named_call (parent slow) localProof

def resolver (slow : Bool) : GuardedBoundarySource.Calls (timing slow) (env slow)
    (VerifiedResources.factoryDemand [])
    (GuardedNamedBoundary.callLanguages (file slow).gadgets (file slow).witness 1) :=
  fun name args time ↦
    if keyOK : name = "batch" ∧ args = [1, 0, 2] ∧ time = startNs slow then
      some (by rcases keyOK with ⟨rfl, rfl, rfl⟩; exact family slow)
    else none

def sourcePlan (slow : Bool) := (GuardedBoundarySource.build (resolver slow)
  (file slow).witness 0 (file slow).body).get (by cases slow <;> decide +kernel)

theorem automatic_boundaries (slow : Bool) : Contract (timing slow) (env slow)
    (VerifiedResources.factoryDemand [])
    (SystemExecutionPaths.language (file slow).gadgets (file slow).witness 2
      (env slow) 0 (file slow).body) := GuardedNamedBoundary.actual_source (sourcePlan slow)

theorem missing_family_refused (slow : Bool) :
    (GuardedBoundarySource.build (timing := timing slow) (env := env slow)
      (extra := VerifiedResources.factoryDemand [])
      (calls := GuardedNamedBoundary.callLanguages (file slow).gadgets (file slow).witness 1)
      (fun _ _ _ ↦ none) (file slow).witness 0 (file slow).body).isNone = true :=
  by cases slow <;> decide +kernel

/-- Every actual source path has both full-window opaque admission and the canonical
physical resource certificate, with the independently quantified retiming lower bound. -/
theorem source_certificates (slow : Bool) (trace : List Event)
    (allowed : SystemExecutionPaths.language (file slow).gadgets (file slow).witness 2
      (env slow) 0 (file slow).body trace) :
    ∃ boundary : Block (timing slow) (env slow) (VerifiedResources.factoryDemand []) trace,
      Nonempty (Admission boundary (VerifiedResources.dataInputs 4) (supply slow) 4 (upperNs slow)) ∧
      ∃ checked : VerifiedResources.Certificate (timing slow) (env slow) (supply slow) [] 4
          (asProgram boundary.ops), checked.ops = boundary.ops ∧
        AuthoredResourceSpec.Budget.check ⟨4, upperNs slow⟩ checked = true ∧
        ∀ (body : SysProg) (candidate : VerifiedResources.Certificate (timing slow) (env slow)
            (supply slow) [] 4 body), ProgramResourceBounds.SameInstructions boundary.ops candidate.ops →
          4 ≤ candidate.ledger.peak ∧ (timing slow).decoderLatencyNs ≤
            TextResourceAudit.completionNs (timing slow) (env slow) candidate.ops := by
  obtain ⟨a, b, rfl⟩ := source_choices slow trace allowed
  obtain ⟨checked, exactOps, upper⟩ := (admitted slow a b).certified_block (state slow a b)
    (by cases slow <;> cases a <;> cases b <;> decide +kernel)
    (by cases slow <;> cases a <;> cases b <;> decide +kernel)
    (by cases slow <;> cases a <;> cases b <;> decide +kernel)
    (by cases slow <;> cases a <;> cases b <;> decide +kernel)
    (by cases slow <;> cases a <;> cases b <;> decide +kernel)
  refine ⟨block slow a b, ⟨admitted slow a b⟩, checked, exactOps, upper, ?_⟩
  intro body candidate same
  have image := SystemPathReification.unique (reified slow a b) (block slow a b).exact
  exact (lowerEvidence slow a b).every_schedule candidate (image ▸ same)

#verify_clean parent_choices
#verify_clean resolved_parent
#verify_clean family
#verify_clean resolver
#verify_clean sourcePlan
#verify_clean automatic_boundaries
#verify_clean missing_family_refused
#verify_clean source_certificates
end FormalRV.Examples.GuardedNamedPorts.Assembly
