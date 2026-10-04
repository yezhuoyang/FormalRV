/-
  FormalRV.QParamSpecPPM.FoldInduction
  ────────────────────────────────────
  **THE TWO INDUCTIONS EVERY PARAMETRIC LOOP LOWERING NEEDS.**

  `toBaseCom`'s `forRange` arm folds in the `Option`, so a loop's lowering is an `Option`-valued
  fold while the `.prog`-side theorems are stated about a plain one.  These two are the whole
  reconciliation: one strips the `Option` when every trip lowers, one moves a per-trip CHANNEL
  equality through the fold.

  ⚠ NEITHER IS ABOUT ANY EXAMPLE.  They were written for the Pauli ladder's parametric rungs and
  lived in that sweep file; they are facts about `List.foldl` and `c_equiv`, so they belong here.
-/

import FormalRV.QParamSpecPPM.Semantics.Obligation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.QParamSpecPPM.FoldInduction

open FormalRV.Framework
open FormalRV.Framework.BaseCom

/-! ## §3 THE TWO INDUCTIONS EVERY PARAMETRIC RUNG NEEDS

⚠ `toBaseCom`'s `forRange` arm folds in the `Option`, so a loop's lowering is an `Option`-valued
fold and the `.prog`-side theorems are stated about a plain one.  §3 is the whole reconciliation:
one lemma to strip the `Option` when every trip lowers, one to move a per-trip CHANNEL equality
through the fold. -/

/-- ★ **AN `Option`-ACCUMULATING FOLD WHOSE BODY ALWAYS SUCCEEDS IS `some` OF THE PLAIN FOLD.** -/
theorem foldl_option_some {dim : Nat} (F : Nat → BaseCom dim) :
    ∀ (l : List Nat) (A : BaseCom dim),
      l.foldl (fun acc k =>
        match acc, (some (F k) : Option (BaseCom dim)) with
        | some x, some y => some (Com.useq x y)
        | _, _ => none) (some A)
      = some (l.foldl (fun acc k => Com.useq acc (F k)) A)
  | [],     _ => rfl
  | a :: t, A => by simpa using foldl_option_some F t (Com.useq A (F a))

/-- ★★ **A PER-TRIP CHANNEL EQUALITY LIFTS TO THE WHOLE FOLD.**  ⚠ The accumulator is generalised —
the induction is false with it fixed, because each step changes it. -/
theorem c_equiv_foldl {dim : Nat} (F G : Nat → BaseCom dim) (h : ∀ k, c_equiv (F k) (G k)) :
    ∀ (l : List Nat) (A B : BaseCom dim), c_equiv A B →
      c_equiv (l.foldl (fun acc k => Com.useq acc (F k)) A)
              (l.foldl (fun acc k => Com.useq acc (G k)) B)
  | [],     _, _, hAB => hAB
  | a :: t, A, B, hAB => by
      simpa using c_equiv_foldl F G h t (Com.useq A (F a)) (Com.useq B (G a))
        (c_useq_congr _ _ _ _ hAB (h a))

end FormalRV.QParamSpecPPM.FoldInduction
