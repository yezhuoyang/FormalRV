import FormalRV.Compile.Execution.Guarded.GuardedTargetExecution

/-!
# Target expansion stable under additional budgets

This module proves that additional syntax and call budgets preserve every successful independent QEC
expansion. `Refines` relates two results (`refl`, `bind`, `mapM`), and `expand_add`, `expand_le` and
`denote_le` state the stability of expansion and its denotation.
-/

namespace FormalRV.Compile.TargetFuel

open FormalRV.QParamQEC.Syntax GuardedTargetExecution

def Refines (first second : Except String α) : Prop :=
  ∀ result, first = .ok result → second = .ok result

theorem refl (first : Except String α) : Refines first first := fun _ h ↦ h

theorem bind {first second : Except String α}
    (h : Refines first second) (a b : α → Except String β)
    (hb : ∀ x, Refines (a x) (b x)) :
    Refines (first >>= a) (second >>= b) := by
  intro result hr
  cases he : first with
  | error e => simp [he, Bind.bind, Except.bind] at hr
  | ok x =>
      have hs := h x he
      simpa [hs, Except.bind] using! hb x result (by simpa [he, Except.bind] using! hr)

theorem mapM (xs : List α) (f g : α → Except String β)
    (h : ∀ x ∈ xs, Refines (f x) (g x)) : Refines (xs.mapM f) (xs.mapM g) := by
  induction xs with
  | nil => exact refl _
  | cons x xs ih =>
      simp only [List.mapM_cons]
      apply bind (h x List.mem_cons_self)
      intro head
      apply bind (ih (fun x hx ↦ h x (List.mem_cons_of_mem _ hx)))
      intro tail
      exact refl _

theorem expand_add (gadgets : List Gadget) (budget fuel extraBudget extraFuel : Nat)
    (ctx : TargetExecution.Context) (input : List Prog) :
    Refines (expand gadgets budget fuel ctx input)
      (expand gadgets (budget + extraBudget) (fuel + extraFuel) ctx input) := by
  induction budget generalizing fuel ctx input with
  | zero => intro result h; cases h
  | succ budget ih =>
      simp only [Nat.succ_add, expand]
      split
      · exact refl _
      · split
        · apply bind (refl _)
          intro head
          apply bind (ih _ _ _)
          intro rest
          exact refl _
        · split
          · apply bind (refl _)
            intro pairs
            apply bind (ih _ _ _)
            intro inside
            apply bind (ih _ _ _)
            intro rest
            exact refl _
          · apply bind (mapM _ _ _ (fun _ _ ↦ ih _ _ _))
            intro bodies
            apply bind (ih _ _ _)
            intro rest
            exact refl _
          · rename_i name args rest
            cases fuel with
            | zero => intro result h; cases h
            | succ fuel =>
                simp only [Nat.succ_add]
                apply bind (refl _)
                intro called
                apply bind (ih _ _ _)
                intro body
                rw [Nat.add_right_comm fuel extraFuel 1]
                apply bind (ih _ _ _)
                intro rest
                exact refl _
          · apply bind (refl _)
            intro head
            apply bind (ih _ _ _)
            intro rest
            exact refl _
          · apply bind (refl _)
            intro head
            apply bind (ih _ _ _)
            intro rest
            exact refl _
          · intro result h
            cases h

theorem expand_le (gadgets : List Gadget) (ctx : TargetExecution.Context) (input : List Prog)
    (hb : budget ≤ largerBudget) (hf : fuel ≤ largerFuel)
    (h : expand gadgets budget fuel ctx input = .ok tree) :
    expand gadgets largerBudget largerFuel ctx input = .ok tree := by
  obtain ⟨extraBudget, rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨extraFuel, rfl⟩ := Nat.exists_eq_add_of_le hf
  exact expand_add gadgets budget fuel extraBudget extraFuel ctx input tree h

theorem denote_le (leaf : TargetExecution.Action → TargetExecution.Step α)
    (gadgets : List Gadget) (ctx : TargetExecution.Context) (program : Prog)
    (hb : budget ≤ largerBudget) (hf : fuel ≤ largerFuel)
    (h : expand gadgets budget fuel ctx program.spine = .ok tree)
    (state : TargetExecution.State α) :
    denote leaf gadgets largerBudget largerFuel ctx program state =
      denote leaf gadgets budget fuel ctx program state := by
  simp only [denote, h, expand_le gadgets ctx program.spine hb hf h]

#verify_clean refl
#verify_clean bind
#verify_clean mapM
#verify_clean expand_add
#verify_clean expand_le
#verify_clean denote_le

end FormalRV.Compile.TargetFuel
