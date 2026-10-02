import FormalRV.Examples.CompactGuardedFrames.SerialState
import FormalRV.Examples.CompactGuardedFrames.FastResources

/-! Join the serial source's saved gadget executions to its actual machine, services, SSA and
written upper/lower bounds. The physical peak is three, including the retained spectator qubit;
the written four-qubit budget is deliberately looser. Full opaque source admission and compiler
quantum correctness remain separate obligations.
-/
namespace FormalRV.Examples.CompactGuardedFrames.SerialResources
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open SystemInstrumentPaths SystemInstrumentTrace CellResources
open SourceSSA (Variant period)
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem every_path (variant : Variant) (serial : variant ≠ .fast) (n : Nat)
    (trace : List Event)
    (permitted : SystemExecutionPaths.language (SourceSSA.output variant).gadgets
      (SourceSSA.globals n) 1 (SourceSSA.scope n) 0 (SourceSSA.output variant).body trace) :
    ∃ raw, Reifies trace raw ∧ WholeTraceSSA.check env raw = true ∧
      ∃ checked : VerifiedResources.Certificate timing env (Specifications.supply variant) [] 2
          (Materialize.asProgram raw),
        checked.ops = raw ∧ checked.ledger.peak ≤ 3 ∧
          AuthoredResourceSpec.Budget.check ⟨4, period variant * n⟩ checked = true ∧
          ∀ (program : SysProg) (candidate : VerifiedResources.Certificate timing env
            (Specifications.supply variant) [] 2 program),
            ProgramResourceBounds.SameInstructions raw candidate.ops →
              2 ≤ candidate.ledger.peak ∧
                700 * n ≤ TextResourceAudit.completionNs timing env candidate.ops := by
  obtain ⟨choices, choiceTrace⟩ := SourceChoices.every_path variant n trace permitted
  have reified : Reifies trace (SourceChoices.raw variant n choices) := by
    rw [choiceTrace]
    exact SourceChoices.reified variant n choices
  obtain ⟨state, closed, complete⟩ := SerialState.execution variant serial n choices
  obtain ⟨service, _, finish⟩ := Services.source_service variant n trace permitted
  have same := SystemPathReification.unique reified service.reifies
  have accounted : (SourceChoices.raw variant n choices).Perm service.ops := by
    rw [← same]
  have transport (test : SysOp → Bool) (accepted : service.ops.all test = true) :
      (SourceChoices.raw variant n choices).all test = true := by
    rw [same]
    exact accepted
  have capacity : MachineContract.check timing env (Specifications.supply variant) 3
      (SourceChoices.raw variant n choices) (VerifiedResources.factoryDemand []) = true := by
    apply GadgetServices.machine_check_of_reservations [service.group]
      (by simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
          GuardedServiceAssembly.Implementation.group] using accounted)
      (Specifications.supply variant) ?_ 3 (by cases variant <;> decide +kernel)
      (transport _ service.timed)
    intro axis time
    simp only [GadgetServices.load, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, GuardedServiceAssembly.Implementation.group, GadgetServices.Reservation.load]
    split
    · exact Services.machine_profile variant axis
    · exact Nat.zero_le _
  let checked := ExecutionComposition.verified state (transport _ service.supported)
    (transport _ service.factoryFits) closed complete capacity
  refine ⟨SourceChoices.raw variant n choices, reified, ?_, checked, rfl,
    state.peakBound, ?_, ?_⟩
  · obtain ⟨ssaOps, ssaReifies, accepted, _, _⟩ := Specifications.path_ssa variant n trace permitted
    rw [SystemPathReification.unique reified ssaReifies]
    exact accepted
  · simp only [AuthoredResourceSpec.Budget.check, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨state.peakBound.trans (by decide +kernel), ?_⟩
    apply List.all_eq_true.mpr
    intro window member
    obtain ⟨op, present, rfl⟩ := List.mem_map.mp member
    exact decide_eq_true ((TextResourceAudit.completion_le_iff _ _ _ _).mp finish _
      (List.mem_map.mpr ⟨op, accounted.mem_iff.mp present, rfl⟩))
  · intro program candidate matching
    exact (Specifications.written_lower variant n trace permitted _ reified candidate matching).2.2

theorem written_inputs (variant : Variant) (n : Nat) :
    AuthoredResourceSpec.machineBinds (Specifications.machine variant) (SourceSSA.output variant)
      timing (Specifications.supply variant) = true ∧
      AuthoredResourceSpec.readBudget (Specifications.fields variant n) =
        some ⟨4, period variant * n⟩ ∧
      DeclaredLowerBounds.readLower (Specifications.fields variant n) = some ⟨2, 700 * n⟩ :=
  ⟨Specifications.machine_bound variant, (Specifications.written_bounds variant n).1,
    (Specifications.written_bounds variant n).2⟩

theorem admitted_for_every_count (variant : Variant) (serial : variant ≠ .fast) (n : Nat) :
    ∃ program : SysProg,
      ∃ checked : VerifiedResources.Certificate timing env (Specifications.supply variant) [] 2
          program, checked.ledger.peak ≤ 3 ∧
        AuthoredResourceSpec.Budget.check ⟨4, period variant * n⟩ checked = true := by
  obtain ⟨raw, _, _, checked, _, peak, budget, _⟩ := every_path variant serial n _
    (SourceChoices.permitted variant n (fun _ ↦ (false, false)))
  exact ⟨Materialize.asProgram raw, checked, peak, budget⟩

theorem six_machines (variant : Variant) (n : Nat) :
    ∃ program : SysProg,
      ∃ checked : VerifiedResources.Certificate timing env (Specifications.supply variant) [] 2
          program, AuthoredResourceSpec.Budget.check ⟨4, period variant * n⟩ checked = true := by
  by_cases fast : variant = .fast
  · subst variant
    exact FastResources.admitted_for_every_count n
  · obtain ⟨program, checked, _, accepted⟩ := admitted_for_every_count variant fast n
    exact ⟨program, checked, accepted⟩

#verify_clean every_path
#verify_clean written_inputs
#verify_clean admitted_for_every_count
#verify_clean six_machines
end FormalRV.Examples.CompactGuardedFrames.SerialResources
