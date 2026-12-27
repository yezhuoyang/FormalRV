import FormalRV.Compile.Source.SourceFuel

/-!
# Static source call-depth check

This module defines a static source call-depth check. `body` and `check` inspect all retained branches
and loop bodies once; trip counts, scalar actuals, arrays and placement do not consume fuel. The bounded
search `generate` constructs sufficient fuel from the actual gadget table, without an expanded execution
tree, and `generated`, `ready`, `stable` and `eval_stable` show that the fuel it returns is sufficient
and stable. Failure includes unresolved calls, arity errors, and call chains beyond the search limit.
-/

namespace FormalRV.Compile.SourceCallBudget

open FormalRV.QParamPPM Instrument SourceExecution

/-- Inspect both parameter branches, including those not selected in a particular environment. -/
def body (calls : String → Nat → Bool) : QParamPPMAST → Bool
  | .app a b | .ite _ a b => body calls a && body calls b
  | .cond _ inside | .condNot _ inside | .embed _ inside
  | .forRange _ _ _ inside | .forRangeH _ _ _ inside
  | .forRangeDown _ _ inside => body calls inside
  | .call name args _ => calls name args.length
  | _ => true

def check (gadgets : PPMGadgetEnv) : Nat → QParamPPMAST → Bool
  | 0, program => body (fun _ _ ↦ false) program
  | fuel + 1, program => body (fun name arity ↦
      match gadgets.find? (fun g ↦ g.name == name) with
      | none => false
      | some g => decide (g.params.length = arity) && check gadgets fuel g.body) program

/-- The least accepted depth within a finite search. No execution parameter is sampled. -/
def generate (gadgets : PPMGadgetEnv) (limit : Nat) (program : QParamPPMAST) : Option Nat :=
  (List.range (limit + 1)).find? (fun fuel ↦ check gadgets fuel program)

theorem body_ready (costs : String → Nat → Bool) (calls : CallExpansion)
    (resolved : ∀ ctx name args placement, costs name args.length = true →
      SourceFuel.ready (calls ctx name args placement) = true)
    (ctx : Context) (program : QParamPPMAST) (accepted : body costs program = true) :
    SourceFuel.ready (expandBody calls ctx program) = true := by
  induction program generalizing ctx with
  | app a b ia ib =>
      simp only [body, Bool.and_eq_true] at accepted
      simp only [expandBody, SourceFuel.ready, ia ctx accepted.1, ib ctx accepted.2,
        Bool.and_self]
  | ite predicate a b ia ib =>
      simp only [body, Bool.and_eq_true] at accepted
      simp only [expandBody]
      split
      · exact ia ctx accepted.1
      · exact ib ctx accepted.2
  | cond site inside ih | condNot site inside ih => exact ih ctx accepted
  | embed offset inside ih => exact ih _ accepted
  | forRange name lo hi inside ih | forRangeH name lo hi inside ih
  | forRangeDown name hi inside ih =>
      apply (SourceFuel.ready_sequence _).mpr
      intro action member
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
      exact ih _ accepted
  | call name args placement => exact resolved ctx name args placement accepted
  | _ => rfl

theorem check_ready (gadgets : PPMGadgetEnv) (fuel : Nat) (ctx : Context)
    (program : QParamPPMAST) (accepted : check gadgets fuel program = true) :
    SourceFuel.ready (expand gadgets fuel ctx program) = true := by
  induction fuel generalizing ctx program with
  | zero => exact body_ready _ _ (by intros; contradiction) ctx program accepted
  | succ fuel ih =>
      apply body_ready _ _ ?_ ctx program accepted
      intro caller name args placement checked
      cases found : gadgets.find? (fun g ↦ g.name == name) with
      | none => simp [found] at checked
      | some gadget =>
          simp only [found, Bool.and_eq_true, decide_eq_true_eq] at checked
          simp only [checked.1, ↓reduceIte]
          exact ih _ _ checked.2

theorem generated (accepted : generate gadgets limit program = some fuel) :
    fuel ≤ limit ∧ check gadgets fuel program = true := by
  have member := List.mem_of_find?_eq_some accepted
  have checked := List.find?_some accepted
  exact ⟨by simpa [generate] using! Nat.le_of_lt_succ (List.mem_range.mp member), checked⟩

theorem ready (accepted : generate gadgets limit program = some fuel) (ctx : Context)
    (larger : Nat) (enough : fuel ≤ larger) :
    SourceFuel.ready (expand gadgets larger ctx program) = true := by
  have base := check_ready gadgets fuel ctx program (generated accepted).2
  rw [SourceFuel.expand_le gadgets ctx program base enough]
  exact base

theorem stable (accepted : generate gadgets limit program = some fuel) (ctx : Context)
    (larger : Nat) (enough : fuel ≤ larger) :
    expand gadgets larger ctx program = expand gadgets fuel ctx program :=
  SourceFuel.expand_le gadgets ctx program (check_ready gadgets fuel ctx program
    (generated accepted).2) enough

theorem eval_stable (accepted : generate gadgets limit program = some fuel) (ctx : Context)
    (leaf : LeafAlgebra α) (larger : Nat) (enough : fuel ≤ larger) :
    eval leaf gadgets larger ctx program = eval leaf gadgets fuel ctx program :=
  SourceFuel.eval_le leaf gadgets ctx program (check_ready gadgets fuel ctx program
    (generated accepted).2) enough

#verify_clean body_ready
#verify_clean check_ready
#verify_clean generated
#verify_clean ready
#verify_clean stable
#verify_clean eval_stable

end FormalRV.Compile.SourceCallBudget
