import FormalRV.Examples.CompactGuardedFrames.FastBoundaryAdmission
import FormalRV.Examples.CompactGuardedFrames.FastResources
import FormalRV.Examples.CompactGuardedFrames.GuardPlans

/-! Join recursive named-source receipts and full overlapping call admission to the fast
physical schedule. The schedule retains exact source operation occurrences, operands and
timestamps through a permutation. Quantum commutation is not inferred from resource admission.
-/
namespace FormalRV.Examples.CompactGuardedFrames.FastNamedAdmission
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open SystemInstrumentTrace SystemInstrumentPaths GuardedBoundaryAssembly
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem every_path (n : Nat) (trace : List Event)
    (permitted : SystemExecutionPaths.language (SourceSSA.output .fast).gadgets
      (SourceSSA.globals n) 1 (SourceSSA.scope n) 0 (SourceSSA.output .fast).body trace) :
    Nonempty (SystemGuardProgram.Plan CellResources.timing
      (SystemGuardRegistry.Admitted CellResources.timing (SourceSSA.output .fast).gadgets
        (SourceSSA.globals n) 1) (SourceSSA.scope n) 0 [] (SourceSSA.output .fast).body []) ∧
    ∃ block : Block CellResources.timing (SourceSSA.scope n)
        (VerifiedResources.factoryDemand []) trace,
      GuardedBoundaryHierarchy.Layout CellResources.timing (SourceSSA.output .fast).gadgets
        (SourceSSA.globals n) (NamedCell.specs .fast) (VerifiedResources.factoryDemand [])
        1 [] 0 (SourceSSA.output .fast).body trace block.entries ∧
      ∃ admitted : Admission block (VerifiedResources.dataInputs 2)
          (Specifications.supply .fast) 4 (3500 * n),
        ∃ actual, actual.Perm block.ops ∧ WholeTraceSSA.check CellResources.env actual = true ∧
        ∃ checked : VerifiedResources.Certificate CellResources.timing CellResources.env
            (Specifications.supply .fast) [] 2 (Materialize.asProgram actual),
          checked.ops = actual ∧ max checked.ledger.peak admitted.memory.final.peak ≤ 4 ∧
          AuthoredResourceSpec.Budget.check ⟨4, 3500 * n⟩ checked = true ∧
          ∀ (program : SysProg) (candidate : VerifiedResources.Certificate CellResources.timing
            CellResources.env (Specifications.supply .fast) [] 2 program),
            ProgramResourceBounds.SameInstructions block.ops candidate.ops →
              2 ≤ candidate.ledger.peak ∧
                700 * n ≤ TextResourceAudit.completionNs CellResources.timing
                  CellResources.env candidate.ops := by
  obtain ⟨choices, rfl⟩ := SourceChoices.every_path .fast n trace permitted
  obtain ⟨raw, actual, reified, permutation, ssa, checked, exactOps, budget, lower⟩ :=
    FastResources.every_path n _ permitted
  let block := NamedCaller.block .fast n choices
  have same : raw = block.ops := SystemPathReification.unique reified block.exact
  obtain ⟨admitted, peak⟩ := FastBoundaryAdmission.admission n choices
  have physicalPeak : checked.ledger.peak ≤ 4 := by
    have bounds := budget
    simp only [AuthoredResourceSpec.Budget.check, Bool.and_eq_true, decide_eq_true_eq] at bounds
    exact bounds.1
  refine ⟨⟨GuardPlans.caller .fast n⟩, block, NamedCaller.selected .fast n choices,
    admitted, actual, same ▸ permutation, ssa, checked, exactOps,
    max_le physicalPeak peak, budget, ?_⟩
  rw [← same]
  exact lower

theorem admitted_for_every_count (n : Nat) :
    ∃ trace, SystemExecutionPaths.language (SourceSSA.output .fast).gadgets
      (SourceSSA.globals n) 1 (SourceSSA.scope n) 0 (SourceSSA.output .fast).body trace ∧
      ∃ block : Block CellResources.timing (SourceSSA.scope n)
          (VerifiedResources.factoryDemand []) trace,
        GuardedBoundaryHierarchy.Layout CellResources.timing (SourceSSA.output .fast).gadgets
          (SourceSSA.globals n) (NamedCell.specs .fast) (VerifiedResources.factoryDemand [])
          1 [] 0 (SourceSSA.output .fast).body trace block.entries ∧
        ∃ admitted : Admission block (VerifiedResources.dataInputs 2)
            (Specifications.supply .fast) 4 (3500 * n),
          ∃ actual, actual.Perm block.ops ∧ WholeTraceSSA.check CellResources.env actual = true ∧
            ∃ checked : VerifiedResources.Certificate CellResources.timing CellResources.env
                (Specifications.supply .fast) [] 2 (Materialize.asProgram actual),
              checked.ops = actual ∧ max checked.ledger.peak admitted.memory.final.peak ≤ 4 ∧
                AuthoredResourceSpec.Budget.check ⟨4, 3500 * n⟩ checked = true := by
  have permitted := SourceChoices.permitted .fast n (fun _ ↦ (false, false))
  obtain ⟨_, block, source, admitted, actual, permutation, ssa,
      checked, exactOps, peak, budget, _⟩ := every_path n _ permitted
  exact ⟨_, permitted, block, source, admitted, actual, permutation, ssa,
    checked, exactOps, peak, budget⟩

#verify_clean every_path
#verify_clean admitted_for_every_count
end FormalRV.Examples.CompactGuardedFrames.FastNamedAdmission
