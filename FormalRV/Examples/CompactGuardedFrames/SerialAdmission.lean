import FormalRV.Examples.CompactGuardedFrames.SerialBoundaries
import FormalRV.Examples.CompactGuardedFrames.GuardPlans

/-! One source path connects canonical opaque admission, selector fences, physical execution
and the written lower/upper bounds. All call windows remain explicit, even on skipped branches.
This theorem reuses the existing admission and execution constructors; it adds no interpreter.
Universal QEC lowering and recursive named-source receipts are not conclusions of this file.
-/
namespace FormalRV.Examples.CompactGuardedFrames.SerialAdmission
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open SystemInstrumentPaths SystemInstrumentTrace GuardedBoundaryAssembly
open CellResources
open SourceSSA (Variant period)
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem every_path (variant : Variant) (serial : variant ≠ .fast) (n : Nat)
    (trace : List Event)
    (permitted : SystemExecutionPaths.language (SourceSSA.output variant).gadgets
      (SourceSSA.globals n) 1 (SourceSSA.scope n) 0 (SourceSSA.output variant).body trace) :
    Nonempty (SystemGuardProgram.Plan timing
      (SystemGuardRegistry.Admitted timing (SourceSSA.output variant).gadgets
        (SourceSSA.globals n) 1) (SourceSSA.scope n) 0 [] (SourceSSA.output variant).body []) ∧
    ∃ block : Block timing env (VerifiedResources.factoryDemand []) trace,
      List.Forall₂ (GuardedCallContracts.CallEvidence timing env
        (VerifiedResources.factoryDemand []) SerialBoundaries.interfaces
        (fun _ ↦ Protocol.initial []) (SerialBoundaries.languages n)
        (GuardedClosedCallAssembly.summaries SerialBoundaries.interfaces))
        (List.range (2 * n)) block.groups ∧
      block.actions = GuardedClosedCallAssembly.actions SerialBoundaries.interfaces (2 * n) ∧
      WholeTraceSSA.check env block.ops = true ∧
      ∃ admitted : Admission block (VerifiedResources.dataInputs 2)
          (Specifications.supply variant) 3 (period variant * n),
        ∃ checked : VerifiedResources.Certificate timing env (Specifications.supply variant) [] 2
            (Materialize.asProgram block.ops),
          checked.ops = block.ops ∧
          max checked.ledger.peak admitted.memory.final.peak ≤ 3 ∧
          AuthoredResourceSpec.Budget.check ⟨4, period variant * n⟩ checked = true ∧
          ∀ (program : SysProg) (candidate : VerifiedResources.Certificate timing env
            (Specifications.supply variant) [] 2 program),
            ProgramResourceBounds.SameInstructions block.ops candidate.ops →
              2 ≤ candidate.ledger.peak ∧
                700 * n ≤ TextResourceAudit.completionNs timing env candidate.ops := by
  obtain ⟨block, evidence, actions, admitted, _⟩ :=
    SerialBoundaries.admission variant serial n trace permitted
  obtain ⟨choices, chosen⟩ := SourceChoices.every_path variant n trace permitted
  have reified : Reifies trace (SourceChoices.raw variant n choices) := by
    rw [chosen]
    exact SourceChoices.reified variant n choices
  obtain ⟨state, closed, complete⟩ := SerialState.execution variant serial n choices
  let localState : LocalImplementation timing env
      (Lifetimes.initial (VerifiedResources.dataInputs 2)) (Protocol.initial []) 3 trace :=
    ⟨SourceChoices.raw variant n choices, reified, state⟩
  obtain ⟨service, _, _⟩ := Services.source_service variant n trace permitted
  have same := SystemPathReification.unique localState.reifies service.reifies
  have transport (test : SysOp → Bool) (accepted : service.ops.all test = true) :
      localState.ops.all test = true := by rw [same]; exact accepted
  obtain ⟨checked, exactOps, stronger⟩ := admitted.certified_block localState
    (transport _ service.supported) (transport _ service.factoryFits) (transport _ service.timed)
    closed complete
  have parts := stronger
  simp only [AuthoredResourceSpec.Budget.check, Bool.and_eq_true, decide_eq_true_eq] at parts
  refine ⟨⟨GuardPlans.caller variant n⟩, block, evidence, actions, ?_, admitted, checked,
    exactOps, max_le parts.1 admitted.peak, ?_, ?_⟩
  · obtain ⟨raw, actual, ssa, _, _⟩ := Specifications.path_ssa variant n trace permitted
    rw [SystemPathReification.unique block.exact actual]
    exact ssa
  · simp only [AuthoredResourceSpec.Budget.check, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨parts.1.trans (by decide +kernel), parts.2⟩
  · intro program candidate matching
    exact (Specifications.written_lower variant n trace permitted block.ops block.exact
      candidate matching).2.2

theorem written_contracts (variant : Variant) (n : Nat) :
    AuthoredResourceSpec.machineBinds (Specifications.machine variant) (SourceSSA.output variant)
      timing (Specifications.supply variant) = true ∧
    AuthoredResourceSpec.readBudget (Specifications.fields variant n) =
      some ⟨4, period variant * n⟩ ∧
    DeclaredLowerBounds.readLower (Specifications.fields variant n) = some ⟨2, 700 * n⟩ ∧
    GadgetServiceSpec.readProfile (Specifications.fields variant n) "guardedCell" = some profile ∧
    AuthoredResourceSpec.readBudget (Specifications.fields variant n) "guardedCell_" =
      some ⟨2, 3500⟩ ∧
    CallLifetimeContract.returnCount (Specifications.fields variant n) "guardedCell" = some 0 :=
  ⟨Specifications.machine_bound variant, (Specifications.written_bounds variant n).1,
    (Specifications.written_bounds variant n).2, written_fields variant n⟩

theorem admitted_for_every_count (variant : Variant) (serial : variant ≠ .fast) (n : Nat) :
    ∃ trace, SystemExecutionPaths.language (SourceSSA.output variant).gadgets
      (SourceSSA.globals n) 1 (SourceSSA.scope n) 0 (SourceSSA.output variant).body trace ∧
      ∃ block : Block timing env (VerifiedResources.factoryDemand []) trace,
        ∃ admitted : Admission block (VerifiedResources.dataInputs 2)
            (Specifications.supply variant) 3 (period variant * n),
          ∃ checked : VerifiedResources.Certificate timing env (Specifications.supply variant) [] 2
              (Materialize.asProgram block.ops),
            checked.ops = block.ops ∧ max checked.ledger.peak admitted.memory.final.peak ≤ 3 ∧
              AuthoredResourceSpec.Budget.check ⟨4, period variant * n⟩ checked = true := by
  have permitted := SourceChoices.permitted variant n (fun _ ↦ (false, false))
  obtain ⟨_, block, _, _, _, admitted, checked, exactOps, peak, budget, _⟩ :=
    every_path variant serial n _ permitted
  exact ⟨_, permitted, block, admitted, checked, exactOps, peak, budget⟩

#verify_clean every_path
#verify_clean written_contracts
#verify_clean admitted_for_every_count
end FormalRV.Examples.CompactGuardedFrames.SerialAdmission
