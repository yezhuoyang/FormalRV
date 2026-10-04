import FormalRV.Compile.Lowering.Scoped.TargetReplayTransport

/-! A structural budget makes the exact replay-compatibility checker complete. The budget
counts nested guarded bodies as well as sequence tails, including untaken reservations. -/
namespace FormalRV.Compile.TargetReplayComplete

open GuardedTargetExecution (Action)
open DynamicPreparationMatch (spine)
open TargetReplayTransport (Relates check)

def weight : Action → Nat
  | .skip => 0
  | .atom _ => 1
  | .seq a b => weight a + weight b
  | .guard _ body => weight body + 1

def mass (actions : List Action) : Nat := (actions.map weight).sum

theorem mass_spine (action : Action) : mass (spine action) = weight action := by
  induction action with
  | skip => rfl
  | atom => simp [spine, mass]
  | seq a b ia ib =>
      simpa [spine, mass, List.map_append, List.sum_append] using congrArg₂ (· + ·) ia ib
  | guard => simp [spine, mass]

theorem accepted (same : List.Forall₂ (Relates code decls) left right)
    (enough : mass left < fuel) : check code decls fuel left right = true := by
  induction fuel generalizing left right with
  | zero => omega
  | succ fuel ih =>
      cases same with
      | nil => rfl
      | cons head tail =>
          cases head with
          | atom compatible =>
              simp only [mass, List.map_cons, List.sum_cons, weight] at enough
              simp only [check, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨compatible, ih tail (by unfold mass; omega)⟩
          | guard inside reserved =>
              simp only [mass, List.map_cons, List.sum_cons, weight] at enough
              simp only [check, Bool.and_eq_true, decide_eq_true_eq]
              refine ⟨⟨⟨trivial, reserved⟩, ih inside ?_⟩, ih tail ?_⟩
              · rw [mass_spine]
                omega
              · unfold mass
                omega

def budget (left : List Action) : Nat := mass left + 1

theorem check_iff : check code decls (budget left) left right = true ↔
    List.Forall₂ (Relates code decls) left right :=
  ⟨TargetReplayTransport.check_sound, fun same ↦ accepted same (by unfold budget; omega)⟩

#verify_clean mass_spine
#verify_clean accepted
#verify_clean check_iff

end FormalRV.Compile.TargetReplayComplete
