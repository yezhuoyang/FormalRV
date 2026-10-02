import FormalRV.Examples.CompactGuardedFrames.FastState
import FormalRV.Examples.CompactGuardedFrames.SourceChoices

/-! Canonical physical resource admission for every path and loop count of the actual fast
source. The saved lane runs and whole-window service profiles are composed without a caller
interpreter. This joins the written upper bound to the existing every-schedule lower theorem.
Opaque call-memory/source-dependency admission and quantum equivalence remain separate checks.
-/
namespace FormalRV.Examples.CompactGuardedFrames.FastResources
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open SystemInstrumentPaths SystemInstrumentTrace CellResources
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem exact_occurrences (n : Nat) (choices : Nat → Bool × Bool) :
    (FastState.merged n (fun i ↦ (choices i).1) (fun i ↦ (choices i).2)).Perm
      (SourceChoices.raw .fast n choices) := by
  exact (InterleavingMerge.merge_permutation env _ _).trans
    (SourceChoices.separated .fast n choices)

theorem every_path (n : Nat) (trace : List Event)
    (permitted : SystemExecutionPaths.language (SourceSSA.output .fast).gadgets
      (SourceSSA.globals n) 1 (SourceSSA.scope n) 0 (SourceSSA.output .fast).body trace) :
    ∃ raw actual, Reifies trace raw ∧ actual.Perm raw ∧ WholeTraceSSA.check env actual = true ∧
      ∃ checked : VerifiedResources.Certificate timing env (Specifications.supply .fast) [] 2
          (Materialize.asProgram actual),
        checked.ops = actual ∧
          AuthoredResourceSpec.Budget.check ⟨4, 3500 * n⟩ checked = true ∧
          ∀ (program : SysProg) (candidate : VerifiedResources.Certificate timing env
            (Specifications.supply .fast) [] 2 program),
            ProgramResourceBounds.SameInstructions raw candidate.ops →
              2 ≤ candidate.ledger.peak ∧
                700 * n ≤ TextResourceAudit.completionNs timing env candidate.ops := by
  obtain ⟨choices, choiceTrace⟩ := SourceChoices.every_path .fast n trace permitted
  have reified : Reifies trace (SourceChoices.raw .fast n choices) := by
    rw [choiceTrace]
    exact SourceChoices.reified .fast n choices
  obtain ⟨state, closed, complete⟩ := FastState.execution n
    (fun i ↦ (choices i).1) (fun i ↦ (choices i).2)
  obtain ⟨service, _, finish⟩ := Services.source_service .fast n trace permitted
  have same := SystemPathReification.unique reified service.reifies
  have accounted : (FastState.merged n (fun i ↦ (choices i).1) (fun i ↦ (choices i).2)).Perm
      service.ops := by
    rw [← same]
    exact exact_occurrences n choices
  have transport (test : SysOp → Bool) (accepted : service.ops.all test = true) :
      (FastState.merged n (fun i ↦ (choices i).1) (fun i ↦ (choices i).2)).all test = true := by
    exact List.all_eq_true.mpr fun op member ↦
      List.all_eq_true.mp accepted op (accounted.mem_iff.mp member)
  have capacity : MachineContract.check timing env (Specifications.supply .fast) 4
      (FastState.merged n (fun i ↦ (choices i).1) (fun i ↦ (choices i).2))
      (VerifiedResources.factoryDemand []) = true := by
    apply GadgetServices.machine_check_of_reservations [service.group]
      (by simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
          GuardedServiceAssembly.Implementation.group] using accounted)
      (Specifications.supply .fast) ?_ 4 (by decide +kernel) (transport _ service.timed)
    intro axis time
    simp only [GadgetServices.load, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, GuardedServiceAssembly.Implementation.group, GadgetServices.Reservation.load]
    split
    · exact Services.machine_profile .fast axis
    · exact Nat.zero_le _
  let checked := ExecutionComposition.verified state (transport _ service.supported)
    (transport _ service.factoryFits) closed complete capacity
  refine ⟨SourceChoices.raw .fast n choices, _, reified, exact_occurrences n choices,
    ?_, checked, rfl, ?_, ?_⟩
  · obtain ⟨ssaOps, ssaReifies, accepted, _, _⟩ := Specifications.path_ssa .fast n trace permitted
    have sameSSA := SystemPathReification.unique reified ssaReifies
    apply WholeTraceSSA.reordered_checked (exact_occurrences n choices).symm
    rw [sameSSA]
    exact accepted
  · simp only [AuthoredResourceSpec.Budget.check, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨state.peakBound, ?_⟩
    apply List.all_eq_true.mpr
    intro window member
    obtain ⟨op, present, rfl⟩ := List.mem_map.mp member
    exact decide_eq_true ((TextResourceAudit.completion_le_iff _ _ _ _).mp finish _
      (List.mem_map.mpr ⟨op, accounted.mem_iff.mp present, rfl⟩))
  · intro program candidate matching
    exact (Specifications.written_lower .fast n trace permitted _ reified candidate matching).2.2

theorem written_inputs (n : Nat) :
    AuthoredResourceSpec.machineBinds (Specifications.machine .fast) (SourceSSA.output .fast)
      timing (Specifications.supply .fast) = true ∧
      AuthoredResourceSpec.readBudget (Specifications.fields .fast n) = some ⟨4, 3500 * n⟩ ∧
      DeclaredLowerBounds.readLower (Specifications.fields .fast n) = some ⟨2, 700 * n⟩ :=
  ⟨Specifications.machine_bound .fast, (Specifications.written_bounds .fast n).1,
    (Specifications.written_bounds .fast n).2⟩

theorem admitted_for_every_count (n : Nat) :
    ∃ program : SysProg,
      ∃ checked : VerifiedResources.Certificate timing env (Specifications.supply .fast) [] 2
          program, AuthoredResourceSpec.Budget.check ⟨4, 3500 * n⟩ checked = true := by
  obtain ⟨_, actual, _, _, _, checked, _, budget, _⟩ := every_path n _
    (SourceChoices.permitted .fast n (fun _ ↦ (false, false)))
  exact ⟨Materialize.asProgram actual, checked, budget⟩

#verify_clean exact_occurrences
#verify_clean every_path
#verify_clean written_inputs
#verify_clean admitted_for_every_count
end FormalRV.Examples.CompactGuardedFrames.FastResources
