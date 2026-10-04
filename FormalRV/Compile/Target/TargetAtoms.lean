import FormalRV.Compile.Execution.DynamicPreparationMatch

/-! Structural atom collection, independent of physical encoding and cursor reachability. -/
namespace FormalRV.Compile.TargetAtoms

theorem spine (tree : GuardedTargetExecution.Action) :
    (DynamicPreparationMatch.spine tree).flatMap GuardedTargetExecution.atoms =
      GuardedTargetExecution.atoms tree := by
  induction tree <;>
    simp_all [DynamicPreparationMatch.spine, GuardedTargetExecution.atoms]

#verify_clean spine
end FormalRV.Compile.TargetAtoms
