/-
  FormalRV.QParamQEC.NExprOfIdxExpr — **THE `.qec`/`.sysprog` LAYER'S NAMES FOR THE NORMAL FORM.**

  `docs/design/SYMBOLIC_ARITHMETIC_PLAN.md` §3.4 and §9.  Since the one-carrier migration
  `IdxExpr` IS `NExpr`, so the embedding this module used to define (`toN`/`ofN`, refusing `ifLt`)
  is the identity and is gone with its round-trip pins.  What remains is the index layer's spelling
  of the normaliser's API, instances of `Poly.lean`'s generic statements at the function
  environment.  ⚠ This module may not import `FormalRV.Shor.*` (`check_layering.py` R2); it does
  not.
-/
import FormalRV.QParamQEC.IdxExpr
import FormalRV.Core.Symbolic.Poly

namespace FormalRV.Symbolic

open FormalRV.QEC.Parametric (IdxExpr)

/-- The canonical re-spelling.  Total now; the `Option` is kept because every consumer was
    written against it. -/
def IdxExpr.canon (e : IdxExpr) : Option IdxExpr := some (Poly.toExpr (norm e))

/-- ★★ It means the same thing in every environment. -/
theorem IdxExpr.canon_eval (env : Env) (aenv : ArrEnv) (e e' : IdxExpr)
    (h : IdxExpr.canon e = some e') : e'.eval env aenv = e.eval env aenv := by
  simp only [IdxExpr.canon, Option.some.injEq] at h
  subst h
  exact FormalRV.Symbolic.canon_eval e env aenv

/-- Equal normal forms are equal values, everywhere. -/
theorem IdxExpr.eval_eq_of_norm_eq (a b : IdxExpr) (h : norm a = norm b)
    (env : Env) (aenv : ArrEnv) : a.eval env aenv = b.eval env aenv :=
  eq_of_norm_eq h env aenv

/-- A decided `≤` between normal forms holds everywhere. -/
theorem IdxExpr.eval_le_of_norm_le (a b : IdxExpr) (h : Poly.le? (norm a) (norm b) = true)
    (env : Env) (aenv : ArrEnv) : a.eval env aenv ≤ b.eval env aenv :=
  le_of_norm_le h env aenv

end FormalRV.Symbolic
