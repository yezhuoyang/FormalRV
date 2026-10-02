import FormalRV.Compile.TargetReplayTransport
import FormalRV.Compile.ReservationTraversal
import FormalRV.Compile.TargetAtoms
import FormalRV.Compile.TargetReplayComplete
import FormalRV.Compile.EmittedSyntaxComparison

/-! Replay comparison preserves every allocated band, including parent syndrome ancillas.
This lets an established reservation window survive a checked change of target syntax. -/
namespace FormalRV.Compile.ReplayAllocationTransport

open TargetReplayTransport GuardedTargetExecution DynamicFileScope

theorem bounded (same : List.Forall₂ (Relates code decls) left right)
    (enough : TargetReplayComplete.mass left < fuel) :
    collect (left.flatMap atoms) = collect (right.flatMap atoms) := by
  induction fuel generalizing left right with
  | zero => omega
  | succ fuel ih =>
      cases same with
      | nil => rfl
      | cons first rest =>
          cases first with
          | atom same =>
              simp only [TargetReplayComplete.mass, List.map_cons, List.sum_cons,
                TargetReplayComplete.weight] at enough
              have tail := ih rest (by unfold TargetReplayComplete.mass; omega)
              simp only [List.flatMap_cons, atoms, ReservationTraversal.collect_append,
                same.allocations, tail]
          | guard inside reserved =>
              simp only [TargetReplayComplete.mass, List.map_cons, List.sum_cons,
                TargetReplayComplete.weight] at enough
              have body := ih inside (by rw [TargetReplayComplete.mass_spine]; omega)
              have tail := ih rest (by unfold TargetReplayComplete.mass; omega)
              simp only [TargetAtoms.spine] at body
              simp only [List.flatMap_cons, atoms, ReservationTraversal.collect_append, body, tail]

theorem spines (same : List.Forall₂ (Relates code decls) left right) :
    collect (left.flatMap atoms) = collect (right.flatMap atoms) :=
  bounded same (fuel := TargetReplayComplete.mass left + 1) (by omega)

theorem tree (same : Relates code decls left right) :
    collect (atoms left) = collect (atoms right) := by
  simpa using spines (List.Forall₂.cons same .nil)

theorem checked (accepted : TargetReplayTransport.check code decls fuel
    (DynamicPreparationMatch.spine left) (DynamicPreparationMatch.spine right) = true) :
    collect (atoms left) = collect (atoms right) := by
  simpa only [TargetAtoms.spine] using spines (check_sound accepted)

theorem windows (accepted : TargetReplayTransport.check code decls fuel
    (DynamicPreparationMatch.spine left) (DynamicPreparationMatch.spine right) = true)
    (valid : ReservationTraversal.Windows start finish (collect (atoms left))) :
    ReservationTraversal.Windows start finish (collect (atoms right)) := by
  rw [← checked accepted]
  exact valid

theorem emitted (comparison : EmittedSyntaxComparison.Compared left right)
    (decoded : TargetComposition.Derivation gadgets budget fuel ctx left inputTree)
    (code : FormalRV.QParamQEC.Syntax.CodeBlock) (decls : List (String × String × Nat)) :
    let result := comparison.construct decoded code decls
    collect (atoms inputTree) = collect (atoms result.tree) := by
  simpa only [TargetAtoms.spine] using
    spines (comparison.construct decoded code decls).compatible

theorem emitted_file_check (comparison : EmittedSyntaxComparison.Compared left right)
    (decoded : TargetComposition.Derivation gadgets budget fuel ctx left inputTree)
    (code : FormalRV.QParamQEC.Syntax.CodeBlock) (decls : List (String × String × Nat))
    (source : FormalRV.QParamQEC.Syntax.SourceFile) (target : FormalRV.QParamQEC.Syntax.File)
    (env : TranslationValidation.Environment) (program : SourceExecution.Action) :
    let result := comparison.construct decoded code decls
    DynamicFileScope.check source target env program inputTree =
      DynamicFileScope.check source target env program result.tree := by
  dsimp only
  unfold DynamicFileScope.check
  rw [emitted comparison decoded code decls]

#verify_clean bounded
#verify_clean tree
#verify_clean spines
#verify_clean checked
#verify_clean windows
#verify_clean emitted
#verify_clean emitted_file_check

end FormalRV.Compile.ReplayAllocationTransport
