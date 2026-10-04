import FormalRV.Compile.SyntaxComparison.TargetReplayEquivalence
import FormalRV.Compile.SyntaxComparison.TargetReplayComplete

/-! Compose replay correspondence through arbitrarily nested runtime guards. -/
namespace FormalRV.Compile.NestedReplayEquivalence

open TargetReplayTransport (Relates)
open TargetReplayComplete (mass weight mass_spine)

theorem bounded_trans (ab : List.Forall₂ (Relates code decls) left middle)
    (bc : List.Forall₂ (Relates code decls) middle right) (enough : mass middle < fuel) :
    List.Forall₂ (Relates code decls) left right := by
  induction fuel generalizing left middle right with
  | zero => omega
  | succ fuel ih =>
      cases ab with
      | nil => cases bc; exact .nil
      | cons first rest =>
          cases bc with
          | cons second tail =>
              cases first with
              | atom a =>
                  cases second with
                  | atom b =>
                      refine .cons (.atom (TargetReplayEquivalence.atom_trans a b))
                        (ih rest tail ?_)
                      simp only [mass, List.map_cons, List.sum_cons, weight] at enough
                      unfold mass
                      omega
              | guard a reserved =>
                  cases second with
                  | guard b other =>
                      simp only [mass, List.map_cons, List.sum_cons, weight] at enough
                      refine .cons (.guard (ih a b ?_) (reserved.trans other)) (ih rest tail ?_)
                      · rw [mass_spine]; omega
                      · unfold mass; omega

theorem trans (ab : List.Forall₂ (Relates code decls) left middle)
    (bc : List.Forall₂ (Relates code decls) middle right) :
    List.Forall₂ (Relates code decls) left right :=
  bounded_trans ab bc (fuel := mass middle + 1) (by omega)

#verify_clean bounded_trans
#verify_clean trans

end FormalRV.Compile.NestedReplayEquivalence
