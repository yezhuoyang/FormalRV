import FormalRV.Core.Symbolic.Poly

/-!
# Canonical re-spelling of an `NExpr`

This module defines `NExpr.canon`, the canonical re-spelling of an index expression: its normal form `norm`
printed back as a tree by `Poly.toExpr` (total, wrapped in `Option` for its consumers). It proves
`NExpr.canon_eval` (the re-spelling has the same value in every environment, list-shaped or function-shaped),
`NExpr.eval_eq_of_norm_eq` (equal normal forms give equal values) and `NExpr.eval_le_of_norm_le` (a decided
`Poly.le?` between normal forms gives `≤` everywhere). Its consumers include `QParamPPM/CanonExprs.lean`,
`scripts/lean_checks/CheckNatPolyAgreement.lean` and the symbolic tactics' pins.
-/

namespace FormalRV.Symbolic

/-- The canonical re-spelling of an expression: its normal form printed back as a tree. -/
def NExpr.canon (e : NExpr) : Option NExpr := some (Poly.toExpr (norm e))

/-- It means the same thing in every environment, list-shaped or function-shaped. -/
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
