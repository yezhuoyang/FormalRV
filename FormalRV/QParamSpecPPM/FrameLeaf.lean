/-
  FormalRV.QParamSpecPPM.FrameLeaf
  ────────────────────────────────
  **THE LEAF SHAPE THE COMPILER EMITS FOR AN `X`, AND ITS CHANNEL EQUALITY.**

  A source `X(i)` does NOT come back as `X i`.  `frameCirc`'s `foldl` seeds with `Circ.skip` and
  `wireOf` adds the placement offset, so it returns as `skip ; X(0 + i)` and `toBaseCom` reads the
  index at `off + (0 + i)`.  Every frame-only lowering proof lands on that shape, and every one
  then has to discharge the seed `skip`, which is not a channel.

  ⚠ NOT ABOUT ANY EXAMPLE.  These four were written for the Pauli ladder and lived in that sweep
  file; they are facts about what the compiler emits, so they belong here.
-/

import FormalRV.QParamSpecPPM.Obligation
import FormalRV.QParamSpecPPM.FromQppm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.QParamSpecPPM.FrameLeaf

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM.ToCirc

/-- ★ THE ONE LEAF SHAPE THE COMPILER EMITS FOR AN `X`, AT AN ARBITRARY LOOP INDEX.

`frameCirc`'s `foldl` seeds with `Circ.skip` and `wireOf` adds the placement offset, so a source
`X(i)` comes back as `skip ; X(0 + i)` — and `toBaseCom` then reads the index at `off + (0 + i)`. -/
theorem leaf_frameX (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (k : Nat) :
    Circ.toBaseCom aenv dim
        (Circ.seq Circ.skip (Circ.X (GExpr.add (GExpr.lit 0) (GExpr.var "i"))))
        (("i", 0 + k) :: env) 0
      = some (Com.useq Com.cskip (Com.embedU (BaseUCom.X k))) := by
  simp [Circ.toBaseCom, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]

/-- ★ …and the same leaf under the conditional.  ⚠ THE CONSTANT IS READ OUT OF `env` RATHER THAN
PASSED IN: `cst` is a PROGRAM parameter, so its value at trip `k` is whatever the environment the
loop was entered in says, and naming it as an evaluation keeps the statement about that environment
instead of about a number someone chose. -/
theorem leaf_frameX_ite (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (k : Nat) :
    Circ.toBaseCom aenv dim
        (Circ.ite (GPred.testBit (GExpr.var "cst") (GExpr.var "i"))
          (Circ.seq Circ.skip (Circ.X (GExpr.add (GExpr.lit 0) (GExpr.var "i")))) Circ.skip)
        (("i", 0 + k) :: env) 0
      = some (if Nat.testBit ((GExpr.var "cst").eval env aenv) k
              then Com.useq Com.cskip (Com.embedU (BaseUCom.X k)) else Com.cskip) := by
  -- ⚠ the `if` is on the OUTSIDE on the left and INSIDE the `some` on the right; `apply_ite`
  --   is the whole difference.  A `by_cases` does not help: `simp` has already normalised both
  --   sides to the same test.
  simp [Circ.toBaseCom, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, GPred.eval, apply_ite]

/-- ★ `c_equiv` for the leaf the compiler emits: the seed `skip` is not a channel. -/
theorem cskip_leaf {dim : Nat} (C : BaseCom dim) : c_equiv (Com.useq Com.cskip C) C :=
  c_cskip_useq C

/-- ★ THE PER-TRIP CHANNEL EQUALITY UNDER THE CONDITIONAL — the `else` arm is already `cskip`, so
only the `then` arm has a seed to drop.  ⚠ BOTH ARMS ARE DISCHARGED: a proof of one asserted for
both would be sound on half the constants, and the two halves are not symmetric. -/
theorem cskip_leaf_ite {dim : Nat} (cst k : Nat) :
    c_equiv (if Nat.testBit cst k then Com.useq Com.cskip (Com.embedU (BaseUCom.X k))
             else (Com.cskip : BaseCom dim))
            (if Nat.testBit cst k then Com.embedU (BaseUCom.X k) else Com.cskip) := by
  by_cases hb : Nat.testBit cst k
  · simp only [hb, if_true]; exact cskip_leaf _
  · simp only [hb, Bool.false_eq_true, if_false]; exact c_equiv_refl _

end FormalRV.QParamSpecPPM.FrameLeaf
