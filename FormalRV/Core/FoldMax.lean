import Mathlib.Data.List.Basic
import Mathlib.Order.Basic

/-!
# Bounds on `foldl max` over a list

This module holds the single shared copy of `foldl_max_le`: folding `max` over a list, starting under a bound
`m` and never exceeding it at any element, stays under `m`; it is polymorphic in the element type and
assumes the membership-bounded hypothesis, and `foldl_max_le_of_forall` derives the form for a global
element bound. It also proves `foldl_max_replicate_one`, the congruence `foldl_congr_fn` for pointwise-equal
step functions, `foldl_max_ge_init` and `le_foldl_max` (the fold is at least its seed and each
element), and the anti-vacuity checks `foldl_max_le_is_tight` and
`foldl_max_le_needs_the_hypothesis`. The statements mention only `List`, `Nat` and `max` and the file imports
only Mathlib, so it sits below its consumers in `Arithmetic/`, `QParam/` and `QParamSpecSys/`.

Mathlib has no such lemma. The membership-bounded hypothesis is implied by a global bound, so this
form covers the global-bound callers too. `foldl_max_mono_offset` in `QParam/ExA_Reversible.lean` is a
different statement, monotonicity with an offset
(`(∀ w, st₁ w ≤ st₂ w + c) → foldl max st₁ m₁ ≤ foldl max st₂ m₂ + c`), and is not a copy of this one.
-/

namespace FormalRV.Core

/-- **FOLDING `max` OVER A LIST STAYS UNDER A BOUND.**  Start under `m`, keep every element's value
under `m`, and the fold never escapes.  Polymorphic in the element type. -/
theorem foldl_max_le {α : Type _} (f : α → Nat) :
    ∀ (l : List α) (i m : Nat), i ≤ m → (∀ a ∈ l, f a ≤ m) →
      l.foldl (fun acc x => max acc (f x)) i ≤ m := by
  intro l
  induction l with
  | nil => intro i m hi _; exact hi
  | cons a l ih =>
      intro i m hi h
      rw [List.foldl_cons]
      -- NOT `max_le`: the goal's `⊔` is `Nat.instMax`, not `LinearOrder.toMax`, and the
      --   generic lemma will not unify against it.
      refine ih _ m ?_ (fun b hb => h b (by simp [hb]))
      exact Nat.max_le.mpr ⟨hi, h a (by simp)⟩

/-- THE GLOBALLY-BOUNDED CALLER'S FORM, derived — so `DepthOne`/`ExG`-shaped call sites do not
each re-thread `fun a _ => h a`. -/
theorem foldl_max_le_of_forall {α : Type _} (f : α → Nat) (m : Nat) (h : ∀ a, f a ≤ m) :
    ∀ (l : List α) (i : Nat), i ≤ m → l.foldl (fun acc x => max acc (f x)) i ≤ m :=
  fun l i hi => foldl_max_le f l i m hi (fun a _ => h a)

/-- A `max`-fold over a list of `1`s, seeded at most `1`, stays at most `1`. -/
theorem foldl_max_replicate_one : ∀ (m acc : Nat), acc ≤ 1 →
    (List.replicate m 1).foldl max acc ≤ 1 := by
  intro m
  induction m with
  | zero => intro acc h; exact h
  | succ j ih =>
      intro acc h
      rw [List.replicate_succ, List.foldl_cons]
      exact ih _ (Nat.max_le.mpr ⟨h, Nat.le_refl 1⟩)

/-- Pointwise-equal step functions fold to the same value (the one copy; `QParam/EmbedIsAMap`,
`ArrEnvIrrelevance` and `CircGround` use it).  Stated as a lemma rather than inlined: restating the
`match` of `costN?`/`toBaseCom` in a `have` elaborates to a different auxiliary matcher, so a `rw`
on the restated lambda does not fire. -/
theorem foldl_congr_fn {α β : Type} (f g : α → β → α) (h : ∀ a b, f a b = g a b) :
    ∀ (l : List β) (a : α), l.foldl f a = l.foldl g a := by
  intro l
  induction l with
  | nil => intro a; rfl
  | cons x xs ih => intro a; simp only [List.foldl_cons, h, ih]

/-! ## Anti-vacuity — the bound is real, and the hypotheses are load-bearing. -/

/-- THE FOLD ACTUALLY REACHES THE BOUND, so the `≤` is not slack in disguise. -/
theorem foldl_max_le_is_tight :
    [1, 5, 3].foldl (fun acc x => max acc (id x)) 0 = 5 := by decide

/-- AND IT EXCEEDS ANY SMALLER BOUND — so a weaker element hypothesis would not suffice. -/
theorem foldl_max_le_needs_the_hypothesis :
    ¬ ([1, 5, 3].foldl (fun acc x => max acc (id x)) 0 ≤ 4) := by decide

/-- A `foldl max` never drops below its seed. -/
theorem foldl_max_ge_init : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl max a := by
  intro l
  induction l with
  | nil => intro a; exact Nat.le_refl a
  | cons y ys ih => intro a; exact Nat.le_trans (Nat.le_max_left a y) (ih (max a y))

/-- A `foldl max` is at least each element it folds over. -/
theorem le_foldl_max : ∀ (l : List Nat) (a x : Nat), x ∈ l → x ≤ l.foldl max a := by
  intro l
  induction l with
  | nil => intro a x hx; cases hx
  | cons y ys ih =>
      intro a x hx
      rcases List.mem_cons.mp hx with h | h
      · subst h
        exact Nat.le_trans (Nat.le_max_right a x) (foldl_max_ge_init ys (max a x))
      · exact ih (max a y) x h

end FormalRV.Core
