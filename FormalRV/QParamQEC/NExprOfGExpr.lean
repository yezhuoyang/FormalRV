/-
  FormalRV.QParamQEC.NExprOfGExpr — **THE `.prog`/`.qppm` LAYER'S NAMES FOR THE NORMAL FORM.**

  `docs/design/SYMBOLIC_ARITHMETIC_PLAN.md` §3.4 and §9.  Since the one-carrier migration `GExpr`
  IS `NExpr`, so the embedding this module used to define (`toN`/`ofN`, refusing `recBand`) is
  the identity and is gone with its round-trip pins.  What remains is the program layer's spelling
  of the normaliser's API: `GExpr.canon` and the three theorems its consumers cite
  (`CanonExprs.lean`, the tactics' pins, `scripts/CheckNatPolyAgreement.lean`), all instances of
  `Poly.lean`'s generic statements at the association-list environment.
-/
import FormalRV.QParam.GateLang
import FormalRV.Core.Symbolic.Poly

namespace FormalRV.Symbolic

open FormalRV.Shor.Program.GateLang (GExpr VarEnv)

/-- The canonical re-spelling.  Total now; the `Option` is kept because every consumer was
    written against it (a `none` was the refused record band). -/
def GExpr.canon (e : GExpr) : Option GExpr := some (Poly.toExpr (norm e))

/-- ★★ It means the same thing in every environment. -/
theorem GExpr.canon_eval (env : VarEnv) (aenv : ArrEnv) (e e' : GExpr)
    (h : GExpr.canon e = some e') : e'.eval env aenv = e.eval env aenv := by
  simp only [GExpr.canon, Option.some.injEq] at h
  subst h
  exact FormalRV.Symbolic.canon_eval e env aenv

/-- Equal normal forms are equal values, everywhere. -/
theorem GExpr.eval_eq_of_norm_eq (a b : GExpr) (h : norm a = norm b)
    (env : VarEnv) (aenv : ArrEnv) : a.eval env aenv = b.eval env aenv :=
  eq_of_norm_eq h env aenv

/-- A decided `≤` between normal forms holds everywhere. -/
theorem GExpr.eval_le_of_norm_le (a b : GExpr) (h : Poly.le? (norm a) (norm b) = true)
    (env : VarEnv) (aenv : ArrEnv) : a.eval env aenv ≤ b.eval env aenv :=
  le_of_norm_le h env aenv

end FormalRV.Symbolic
