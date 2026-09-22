/-
  FormalRV.QParamSpec.Core.Normalise — `normE`, the ℕ-SOUND wire-expression normaliser, and its soundness.

  ⚠ THIS IS ALL THAT SURVIVES OF `FormalRV/QParamSpec/Core/Syntax.lean`.  That module defined `SCirc`, a
  SECOND surface AST with its own elaborator (`Core/Elab.lean`), sitting beside the `.qprog`
  parser — two concrete syntaxes for one circuit language, which is the shape
  `one-canonical-proof-path-no-second-rail` forbids.  `FormalRV/QParamSpec/Parser.lean` is now the ONE
  grammar and it targets `Circ` directly, so the whole `SCirc` column is deleted.

  `normE` is kept because it is not about `SCirc` at all: it is a `GExpr → GExpr` fact, and it is
  the load-bearing lemma of `FormalRV/QParamSpec/Core/PlacementLimit.lean` — the compiled REFUTATION of the
  recorded plan to remove the 68 `hsep`/`hdim` side conditions with a normaliser.  Deleting it
  would delete the evidence, not the scaffolding.
-/
import FormalRV.QParam.GateLang

namespace FormalRV.QParamSpec.Core

open FormalRV.Shor.Program.GateLang

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-- Constant-fold and apply unit/zero laws to a wire expression.

    ⚠ EVERY RULE HERE IS ℕ-SOUND, and `sub` is where that matters: `0 - b = 0` and `a - 0 = a` both
    hold in ℕ, but `a - b + b = a` does NOT, so no such rule appears.  ℕ truncation is the same trap
    `affineOf` refuses `sub` for. -/
def normE : GExpr → GExpr
  | .var s   => .var s
  | .lit n   => .lit n
  | .add a b =>
      match normE a, normE b with
      | .lit 0, b' => b'
      | a', .lit 0 => a'
      | .lit x, .lit y => .lit (x + y)
      | a', b' => .add a' b'
  | .sub a b =>
      match normE a, normE b with
      | .lit 0, _ => .lit 0            -- ℕ: `0 - b = 0`
      | a', .lit 0 => a'
      | .lit x, .lit y => .lit (x - y)
      | a', b' => .sub a' b'
  | .mul a b =>
      match normE a, normE b with
      | .lit 0, _ => .lit 0
      | _, .lit 0 => .lit 0
      | .lit 1, b' => b'
      | a', .lit 1 => a'
      | .lit x, .lit y => .lit (x * y)
      | a', b' => .mul a' b'
  | .div a b =>
      match normE a, normE b with
      | a', .lit 1 => a'
      | .lit x, .lit y => .lit (x / y)
      | a', b' => .div a' b'
  | .pow a b =>
      match normE a, normE b with
      | _, .lit 0 => .lit 1
      | a', .lit 1 => a'
      | .lit x, .lit y => .lit (x ^ y)
      | a', b' => .pow a' b'
  | .mod a b =>
      match normE a, normE b with
      | .lit x, .lit y => .lit (x % y)
      | a', b' => .mod a' b'
  | .idx n i => .idx n (normE i)
  | .tableMax n b => .tableMax n (normE b)
  -- ★ THE CONDITIONAL FOLDS ONLY WHEN THE COMPARISON IS CLOSED — the honest half of
  -- `Core/PlacementLimit.lean` §1: at a symbolic band width it CANNOT fold, and pretending
  -- otherwise is what that file refutes.  Both sides literal ⇒ the branch is decided.
  | .ifLt x y a b =>
      match normE x, normE y with
      | .lit p, .lit q => if p < q then normE a else normE b
      | x', y'         => .ifLt x' y' (normE a) (normE b)
  -- ★ A RECORD BAND NORMALISES ITS THREE INDEX EXPRESSIONS AND NOTHING ELSE.  There is no fold to
  -- do at the node: the VALUE depends on the register contents, which no environment here fixes,
  -- so folding one would be inventing a reading of a record this pass cannot see.
  | .recBand lo hi st => .recBand (normE lo) (normE hi) (normE st)

/-- ★★★ **SOUNDNESS — `normE` CHANGES NO VALUE, IN ANY ENVIRONMENT.**  This is what lets the
    elaborator normalise a placed wire without changing what the circuit means. -/
theorem normE_eval : ∀ (e : GExpr) (env : VarEnv) (aenv : ArrEnv),
    (normE e).eval env aenv = e.eval env aenv := by
  intro e
  induction e with
  | var s => intro _ _; rfl
  | lit n => intro _ _; rfl
  | idx n i ih => intro env aenv; simp [normE, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, ih]
  | tableMax n i ih => intro env aenv; simp [normE, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, ih]
  | add a b iha ihb =>
      intro env aenv
      show (normE (a.add b)).eval env aenv = a.eval env aenv + b.eval env aenv
      rw [← iha env aenv, ← ihb env aenv]
      simp only [normE]
      split <;> simp_all [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  | sub a b iha ihb =>
      intro env aenv
      show (normE (a.sub b)).eval env aenv = a.eval env aenv - b.eval env aenv
      rw [← iha env aenv, ← ihb env aenv]
      simp only [normE]
      split <;> simp_all [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  | mul a b iha ihb =>
      intro env aenv
      show (normE (a.mul b)).eval env aenv = a.eval env aenv * b.eval env aenv
      rw [← iha env aenv, ← ihb env aenv]
      simp only [normE]
      split <;> simp_all [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  | div a b iha ihb =>
      intro env aenv
      show (normE (a.div b)).eval env aenv = a.eval env aenv / b.eval env aenv
      rw [← iha env aenv, ← ihb env aenv]
      simp only [normE]
      split <;> simp_all [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  | pow a b iha ihb =>
      intro env aenv
      show (normE (a.pow b)).eval env aenv = a.eval env aenv ^ b.eval env aenv
      rw [← iha env aenv, ← ihb env aenv]
      simp only [normE]
      split <;> simp_all [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  | mod a b iha ihb =>
      intro env aenv
      show (normE (a.mod b)).eval env aenv = a.eval env aenv % b.eval env aenv
      rw [← iha env aenv, ← ihb env aenv]
      simp only [normE]
      split <;> simp_all [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  | recBand lo hi st ihlo ihhi ihst =>
      intro env aenv
      simp only [normE, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, ihlo, ihhi, ihst]
  | ifLt x y a b ihx ihy iha ihb =>
      intro env aenv
      show (normE (GExpr.ifLt x y a b)).eval env aenv
            = (if x.eval env aenv < y.eval env aenv then a.eval env aenv else b.eval env aenv)
      rw [← ihx env aenv, ← ihy env aenv, ← iha env aenv, ← ihb env aenv]
      simp only [normE]
      split
      · next p q hx hy => simp only [hx, hy, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]; split <;> rfl
      · simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]

end FormalRV.QParamSpec.Core
