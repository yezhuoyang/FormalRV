import FormalRV.Compile.Execution.SourceExecution

/-!
# Source expansion stable under additional call fuel

This module proves that successful static source expansion is stable under additional call fuel
(`expand_add`, `expand_le`, `eval_le`, with `body_stable`). The condition `ready` checks every retained
runtime branch (`ready_sequence`); an unvisited exhausted call is not silently certified.
-/

namespace FormalRV.Compile.SourceFuel

open FormalRV.QParamPPM Instrument SourceExecution

def ready : Action → Bool
  | .skip | .leaf _ _ => true
  | .seq a b => ready a && ready b
  | .guard _ _ a => ready a
  | .guardNot _ _ a => ready a
  | .error _ => false

theorem ready_sequence (xs : List Action) :
    ready (sequence xs) = true ↔ ∀ a ∈ xs, ready a = true := by
  induction xs with
  | nil => simp [SourceExecution.sequence, ready]
  | cons a xs ih => simp [SourceExecution.sequence, ready, ih]

theorem body_stable (first second : CallExpansion)
    (calls : ∀ ctx name args placement, ready (first ctx name args placement) = true →
      second ctx name args placement = first ctx name args placement)
    (ctx : Context) (program : QParamPPMAST)
    (h : ready (expandBody first ctx program) = true) :
    expandBody second ctx program = expandBody first ctx program := by
  induction program generalizing ctx with
  | app a b ia ib =>
      simp only [expandBody, ready, Bool.and_eq_true] at h
      simp only [expandBody, ia _ h.1, ib _ h.2]
  | cond site body ih => exact congrArg (Action.guard ctx site) (ih ctx h)
  | condNot site body ih => exact congrArg (Action.guardNot ctx site) (ih ctx h)
  | embed offset body ih => exact ih _ h
  | ite pred a b ia ib =>
      simp only [expandBody] at h ⊢
      split at h <;> simp_all
  | forRange name lo hi body ih | forRangeH name lo hi body ih =>
      simp only [expandBody, ready_sequence, List.mem_map, forall_exists_index,
        and_imp, forall_apply_eq_imp_iff₂] at h
      apply congrArg sequence
      apply List.map_congr_left
      intro i hi
      exact ih _ (h i hi)
  | forRangeDown name hi body ih =>
      simp only [expandBody, ready_sequence, List.mem_map, forall_exists_index,
        and_imp, forall_apply_eq_imp_iff₂] at h
      apply congrArg sequence
      apply List.map_congr_left
      intro i hi
      exact ih _ (h i hi)
  | call name args placement => exact calls ctx name args placement h
  | _ => rfl

theorem expand_add (gadgets : PPMGadgetEnv) (fuel extra : Nat)
    (ctx : Context) (program : QParamPPMAST)
    (h : ready (expand gadgets fuel ctx program) = true) :
    expand gadgets (fuel + extra) ctx program = expand gadgets fuel ctx program := by
  induction fuel generalizing ctx program with
  | zero =>
      cases extra with
      | zero => rfl
      | succ extra =>
          apply body_stable _ _ (fun _ _ _ _ h ↦ by cases h) ctx program h
  | succ fuel ih =>
      simp only [Nat.succ_add, expand] at h ⊢
      apply body_stable _ _ ?_ ctx program h
      intro caller name args placement hc
      cases hg : gadgets.find? (fun g ↦ g.name == name) with
      | none => simp only [hg] at hc ⊢
      | some g =>
          simp only [hg] at hc ⊢
          split at hc
          · rename_i arity
            simp only [arity, ↓reduceIte]
            exact ih _ _ hc
          · rename_i arity
            simp only [arity, ↓reduceIte]

theorem expand_le (gadgets : PPMGadgetEnv) (ctx : Context) (program : QParamPPMAST)
    (h : ready (expand gadgets fuel ctx program) = true) (le : fuel ≤ larger) :
    expand gadgets larger ctx program = expand gadgets fuel ctx program := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le le
  exact expand_add gadgets fuel extra ctx program h

theorem eval_le (leaf : LeafAlgebra α) (gadgets : PPMGadgetEnv) (ctx : Context)
    (program : QParamPPMAST) (h : ready (expand gadgets fuel ctx program) = true)
    (le : fuel ≤ larger) :
    eval leaf gadgets larger ctx program = eval leaf gadgets fuel ctx program := by
  rw [← run_expand, ← run_expand, expand_le gadgets ctx program h le]

#verify_clean ready_sequence
#verify_clean body_stable
#verify_clean expand_add
#verify_clean expand_le
#verify_clean eval_le

end FormalRV.Compile.SourceFuel
