import FormalRV.QParamSpecPPM.Semantics.Obligation

/-!
# Fold inductions for parametric loop lowerings

This module proves the two inductions that reconcile a loop's `Option`-valued lowering with plain folds:
`foldl_option_some` strips the `Option` when every trip lowers, and `c_equiv_foldl` moves a per-trip
channel equality through the fold.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.QParamSpecPPM.FoldInduction

open FormalRV.Framework
open FormalRV.Framework.BaseCom

/-! ## §3 The two inductions every parametric rung needs

`toBaseCom`'s `forRange` arm folds in the `Option`, so a loop's lowering is an `Option`-valued
fold and the `.prog`-side theorems are stated about a plain one.  §3 is the whole reconciliation:
one lemma to strip the `Option` when every trip lowers, one to move a per-trip channel equality
through the fold. -/

/-- **An `Option`-accumulating fold whose body always succeeds is `some` of the plain fold.** -/
theorem foldl_option_some {dim : Nat} (F : Nat → BaseCom dim) :
    ∀ (l : List Nat) (A : BaseCom dim),
      l.foldl (fun acc k =>
        match acc, (some (F k) : Option (BaseCom dim)) with
        | some x, some y => some (Com.useq x y)
        | _, _ => none) (some A)
      = some (l.foldl (fun acc k => Com.useq acc (F k)) A)
  | [],     _ => rfl
  | a :: t, A => by simpa using! foldl_option_some F t (Com.useq A (F a))

/-- **A per-trip channel equality lifts to the whole fold.**  The accumulator is generalised —
the induction is false with it fixed, because each step changes it. -/
theorem c_equiv_foldl {dim : Nat} (F G : Nat → BaseCom dim) (h : ∀ k, c_equiv (F k) (G k)) :
    ∀ (l : List Nat) (A B : BaseCom dim), c_equiv A B →
      c_equiv (l.foldl (fun acc k => Com.useq acc (F k)) A)
              (l.foldl (fun acc k => Com.useq acc (G k)) B)
  | [],     _, _, hAB => hAB
  | a :: t, A, B, hAB => by
      simpa using! c_equiv_foldl F G h t (Com.useq A (F a)) (Com.useq B (G a))
        (c_useq_congr _ _ _ _ hAB (h a))

end FormalRV.QParamSpecPPM.FoldInduction
