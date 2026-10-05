/-
  FormalRV.Core.Symbolic.Canon — **THE CANONICAL RE-SPELLING, ONCE.**

  `docs/design/SYMBOLIC_ARITHMETIC_PLAN.md` §3.4 and §9.  Before the one-carrier migration each
  layer had a bridge module (`QParamQEC/NExprOfGExpr.lean`, `QParamQEC/NExprOfIdxExpr.lean`)
  embedding its expressions into `NExpr`, normalising, and coming back.  With `GExpr = IdxExpr =
  NExpr` the two were byte-for-byte twins of this one definition and three theorems, so they are
  gone and every consumer (`QParamPPM/CanonExprs.lean`, `scripts/lean_checks/CheckNatPolyAgreement.lean`, the
  tactics' pins) names these.

  ★ `canon` is total; the `Option` is kept because every consumer was written against it (a
  `none` was the refused record band of the former embeddings).
-/
import FormalRV.Core.Symbolic.Poly

namespace FormalRV.Symbolic

/-- The canonical re-spelling of an expression: its normal form printed back as a tree. -/
def NExpr.canon (e : NExpr) : Option NExpr := some (Poly.toExpr (norm e))

/-- ★★ It means the same thing in every environment, list-shaped or function-shaped. -/
theorem NExpr.canon_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) (e e' : NExpr)
    (h : NExpr.canon e = some e') : NExpr.eval env aenv e' = NExpr.eval env aenv e := by
  simp only [NExpr.canon, Option.some.injEq] at h
  subst h
  exact FormalRV.Symbolic.canon_eval e env aenv

/-- Equal normal forms are equal values, everywhere. -/
theorem NExpr.eval_eq_of_norm_eq (a b : NExpr) (h : norm a = norm b)
    {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) :
    NExpr.eval env aenv a = NExpr.eval env aenv b :=
  eq_of_norm_eq h env aenv

/-- A decided `≤` between normal forms holds everywhere. -/
theorem NExpr.eval_le_of_norm_le (a b : NExpr) (h : Poly.le? (norm a) (norm b) = true)
    {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) :
    NExpr.eval env aenv a ≤ NExpr.eval env aenv b :=
  le_of_norm_le h env aenv

end FormalRV.Symbolic
