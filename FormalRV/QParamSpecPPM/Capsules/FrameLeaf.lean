import FormalRV.QParamSpecPPM.Semantics.Obligation
import FormalRV.QParamSpecPPM.Surface.FromQppm

/-!
# Channel of the compiled frame leaf for `X`

This module proves the channel equalities for the leaf shape the compiler emits for a source `X(i)`,
which comes back as `skip ; X(0 + i)` read at the placement offset. `leaf_frameX` and `leaf_frameX_ite`
discharge that shape, and `BaseCom.c_cskip_useq` and `cskip_leaf_ite` discharge the seed `skip`, so that frame-only
lowering proofs need not repeat them.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.QParamSpecPPM.FrameLeaf

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM.ToCirc

/-- The one leaf shape the compiler emits for an `X`, at an arbitrary loop index.

`frameCirc`'s `foldl` seeds with `Circ.skip` and `wireOf` adds the placement offset, so a source
`X(i)` comes back as `skip ; X(0 + i)` — and `toBaseCom` then reads the index at `off + (0 + i)`. -/
theorem leaf_frameX (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (k : Nat) :
    Circ.toBaseCom aenv dim
        (Circ.seq Circ.skip (Circ.X (GExpr.add (GExpr.lit 0) (GExpr.var "i"))))
        (("i", 0 + k) :: env) 0
      = some (Com.useq Com.cskip (Com.embedU (BaseUCom.X k))) := by
  simp [Circ.toBaseCom, nexpr_eval]

/-- …and the same leaf under the conditional.  The constant is read out of `env` rather than
passed in: `cst` is a program parameter, so its value at trip `k` is whatever the environment the
loop was entered in says, and naming it as an evaluation keeps the statement about that environment
instead of about a number someone chose. -/
theorem leaf_frameX_ite (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (k : Nat) :
    Circ.toBaseCom aenv dim
        (Circ.ite (GPred.testBit (GExpr.var "cst") (GExpr.var "i"))
          (Circ.seq Circ.skip (Circ.X (GExpr.add (GExpr.lit 0) (GExpr.var "i")))) Circ.skip)
        (("i", 0 + k) :: env) 0
      = some (if Nat.testBit ((GExpr.var "cst").eval env aenv) k
              then Com.useq Com.cskip (Com.embedU (BaseUCom.X k)) else Com.cskip) := by
  -- the `if` is on the outside on the left and inside the `some` on the right; `apply_ite`
  --   is the whole difference.  A `by_cases` does not help: `simp` has already normalised both
  --   sides to the same test.
  simp [Circ.toBaseCom, nexpr_eval, GPred.eval, apply_ite]
  split <;> simp_all

/-- The per-trip channel equality under the conditional — the `else` arm is already `cskip`, so
only the `then` arm has a seed to drop.  Both arms are discharged: a proof of one asserted for
both would be sound on half the constants, and the two halves are not symmetric. -/
theorem cskip_leaf_ite {dim : Nat} (cst k : Nat) :
    c_equiv (if Nat.testBit cst k then Com.useq Com.cskip (Com.embedU (BaseUCom.X k))
             else (Com.cskip : BaseCom dim))
            (if Nat.testBit cst k then Com.embedU (BaseUCom.X k) else Com.cskip) := by
  by_cases hb : Nat.testBit cst k
  · simp only [hb, ite_true]; exact BaseCom.c_cskip_useq _
  · simp only [hb, Bool.false_eq_true, ite_false]; exact c_equiv_refl _

end FormalRV.QParamSpecPPM.FrameLeaf
