/-
  FormalRV.Core.FoldMax
  ══════════════════════════════════════════════════════════════════════════════════════════════
  **`foldl max` STAYS UNDER A BOUND — the one copy.**

  ## ⚠⚠⚠ WHY THIS FILE EXISTS

  `foldl_max_le` was proved in **SEVEN** files:

      Arithmetic/ObliviousRunwayAdder/ParallelDepth/Scheduler.lean   QParam/DepthOne.lean
      QParam/ExA_Reversible.lean   QParam/ExG_NestedShape.lean   QParam/ExH_QFT.lean
      QParam/ExI_Adder.lean        QParamSpecSys/BoundsProofs.lean

  Six of the seven prove the same thing — *folding `max` over a list, starting under a bound and
  never exceeding it at any element, stays under the bound* — in four slightly different shapes:

  | shape | hypothesis on the element bound | quantifiers |
  |---|---|---|
  | `Scheduler`             | `∀ q ∈ qs, s q ≤ B` | list fixed first |
  | `DepthOne`, `ExG`       | `∀ q, r q ≤ B` (GLOBAL) | list quantified after |
  | `ExH`, `ExI`            | `∀ q ∈ s, g q ≤ B` | list quantified after |
  | `BoundsProofs`          | `∀ a ∈ l, f a ≤ m` | POLYMORPHIC in the element type |

  ★ `BoundsProofs`' shape subsumes all the others: it is polymorphic, and the membership-bounded
  hypothesis is implied by the global one.  That is the shape kept here, plus one derived
  convenience for the global-bound callers so they do not each write `fun a _ => h a`.

  ⚠⚠ THE SEVENTH IS A DIFFERENT THEOREM WEARING THE SAME NAME.  `QParam/ExA_Reversible.lean`'s
  `foldl_max_le` is a MONOTONICITY statement with an offset —

      (∀ w, st₁ w ≤ st₂ w + c) → foldl max st₁ m₁ ≤ foldl max st₂ m₂ + c

  — which is not this lemma at all.  It is renamed `foldl_max_mono_offset` at its own site rather
  than merged: a name shared with a different proposition is its own hazard, and merging would have
  been wrong.

  ## ★ WHY IT LIVES IN `Core/`

  The statement mentions `List`, `Nat` and `max` and nothing else — no gate, no circuit, no
  semantics.  Its consumers sit in three unrelated subtrees (`Arithmetic/`, `QParam/`,
  `QParamSpecSys/`), so the home has to be below all of them.  This file imports Mathlib and
  nothing from `FormalRV`, so it can never create a cycle.

  ⚠ MATHLIB DOES NOT HAVE IT.  `exact?` on the statement fails; this is not a re-export.
-/
import Mathlib.Data.List.Basic
import Mathlib.Order.Basic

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
      -- ⚠ NOT `max_le`: the goal's `⊔` is `Nat.instMax`, not `LinearOrder.toMax`, and the
      --   generic lemma will not unify against it.
      refine ih _ m ?_ (fun b hb => h b (by simp [hb]))
      exact Nat.max_le.mpr ⟨hi, h a (by simp)⟩

/-- ★ THE GLOBALLY-BOUNDED CALLER'S FORM, derived — so `DepthOne`/`ExG`-shaped call sites do not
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

/-! ## ⚠ ANTI-VACUITY — the bound is real, and the hypotheses are load-bearing. -/

/-- ★ THE FOLD ACTUALLY REACHES THE BOUND, so the `≤` is not slack in disguise. -/
theorem foldl_max_le_is_tight :
    [1, 5, 3].foldl (fun acc x => max acc (id x)) 0 = 5 := by decide

/-- ⚠ AND IT EXCEEDS ANY SMALLER BOUND — so a weaker element hypothesis would not suffice. -/
theorem foldl_max_le_needs_the_hypothesis :
    ¬ ([1, 5, 3].foldl (fun acc x => max acc (id x)) 0 ≤ 4) := by decide

end FormalRV.Core
