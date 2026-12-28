import FormalRV.QParam.GateLang

/-!
# The wire-expression normaliser `normE`

This module defines `normE`, a normaliser of `GExpr` wire expressions that is sound over the natural
numbers, and proves its soundness `normE_eval`. It is the lemma on which
`FormalRV/QParamSpec/Core/PlacementLimit.lean` rests.
-/

namespace FormalRV.QParamSpec.Core

open FormalRV.Shor.Program.GateLang

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-- Constant-fold a wire expression and apply the unit and zero laws.

Every rule holds in ℕ. `0 - b = 0` and `a - 0 = a` do, but `a - b + b = a` does not, so there is no
such rule. -/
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
  -- The conditional folds only when both sides of the comparison are literals. At a symbolic band
  -- width it does not fold (`Core/PlacementLimit.lean` §1).
  | .ifLt x y a b =>
      match normE x, normE y with
      | .lit p, .lit q => if p < q then normE a else normE b
      | x', y'         => .ifLt x' y' (normE a) (normE b)
  -- A record band normalises its three index expressions and nothing else.  The node itself does
  -- not fold, because its value depends on the contents of the record.
  | .recBand lo hi st => .recBand (normE lo) (normE hi) (normE st)

/-- **Soundness — `normE` changes no value, in any environment.**  This is what lets the
    elaborator normalise a placed wire without changing what the circuit means. -/
theorem normE_eval : ∀ (e : GExpr) (env : VarEnv) (aenv : ArrEnv),
    (normE e).eval env aenv = e.eval env aenv := by
  intro e
  induction e with
  | var s => intro _ _; rfl
  | lit n => intro _ _; rfl
  | idx n i ih => intro env aenv; simp [normE, nexpr_eval, ih]
  | tableMax n i ih => intro env aenv; simp [normE, nexpr_eval, ih]
  | add a b iha ihb =>
      intro env aenv
      show (normE (a.add b)).eval env aenv = a.eval env aenv + b.eval env aenv
      rw [← iha env aenv, ← ihb env aenv]
      simp only [normE]
      split <;> simp_all [nexpr_eval]
  | sub a b iha ihb =>
      intro env aenv
      show (normE (a.sub b)).eval env aenv = a.eval env aenv - b.eval env aenv
      rw [← iha env aenv, ← ihb env aenv]
      simp only [normE]
      split <;> simp_all [nexpr_eval]
  | mul a b iha ihb =>
      intro env aenv
      show (normE (a.mul b)).eval env aenv = a.eval env aenv * b.eval env aenv
      rw [← iha env aenv, ← ihb env aenv]
      simp only [normE]
      split <;> simp_all [nexpr_eval]
  | div a b iha ihb =>
      intro env aenv
      show (normE (a.div b)).eval env aenv = a.eval env aenv / b.eval env aenv
      rw [← iha env aenv, ← ihb env aenv]
      simp only [normE]
      split <;> simp_all [nexpr_eval]
  | pow a b iha ihb =>
      intro env aenv
      show (normE (a.pow b)).eval env aenv = a.eval env aenv ^ b.eval env aenv
      rw [← iha env aenv, ← ihb env aenv]
      simp only [normE]
      split <;> simp_all [nexpr_eval]
  | mod a b iha ihb =>
      intro env aenv
      show (normE (a.mod b)).eval env aenv = a.eval env aenv % b.eval env aenv
      rw [← iha env aenv, ← ihb env aenv]
      simp only [normE]
      split <;> simp_all [nexpr_eval]
  | recBand lo hi st ihlo ihhi ihst =>
      intro env aenv
      simp only [normE, nexpr_eval, ihlo, ihhi, ihst]
  | ifLt x y a b ihx ihy iha ihb =>
      intro env aenv
      show (normE (GExpr.ifLt x y a b)).eval env aenv
            = (if x.eval env aenv < y.eval env aenv then a.eval env aenv else b.eval env aenv)
      rw [← ihx env aenv, ← ihy env aenv, ← iha env aenv, ← ihb env aenv]
      simp only [normE]
      split
      · next p q hx hy => simp only [hx, hy, nexpr_eval]; split <;> rfl
      · simp [nexpr_eval]

end FormalRV.QParamSpec.Core
