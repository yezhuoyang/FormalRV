/-
  FormalRV.Examples.PauliCond.PPMSpecSat
  ──────────────────────────────────────
  **`93_PauliCond` — THE CONDITIONAL SATISFIES ITS `.qppm` SPEC — `ppmSpecSat`, not a restatement.**

  | program | the arm it forces |
  |---|---|
  | `for 0≤i<n: if bit(cst,i): X(i)` | `ite` |

  This is one rung of the five-rung Pauli ladder.  The ladder's shared reasoning — why these five
  are provable at all, what they do NOT depend on, and the three things a reader should check — is
  in `FormalRV/Examples/PauliLadder.lean`, which also conjoins all five in one statement.

  ★ THE OBLIGATION IS THE PARSE.  The `SpecBlock` below is `qppm_spec_def`, the elaborator reading
  the `.qppm` off disk.  Nothing is hand-written.

  ★ THE `.prog` SIDE IS PROVED, NOT ASSUMED — `Proof.lean`'s `_correct` in this same folder.

  ⚠ THE TRANSPORT IS AT THE CHANNEL, AND IT HAS TO BE.  `ppmSpecSat_of_denote_eq` wants
  `ppmDenote … = src.toBaseCom …`, which is FALSE here for a structural reason: the compiled
  program carries a seed `skip` and a placement offset the source does not.  `specTriple` reads the
  command only through `c_eval C ρin`, so the honest hypothesis is `c_equiv`.

  ⚠ NON-VACUITY.  The `ppmSpecSat` below is paired with a satisfiable-precondition witness.  An
  unsatisfiable `requires` makes the obligation TRUE and empty.
-/

import FormalRV.QParamSpecPPM.Obligation
import FormalRV.QParamSpecPPM.SpecParse
import FormalRV.QParamSpecPPM.FromQppm
import FormalRV.QParamSpecPPM.PPMCompileNorm
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpecPPM.FoldInduction
import FormalRV.QParamSpecPPM.FrameLeaf
import FormalRV.Examples.PauliCond.Proof

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Examples.PauliCond.PPMSpecSat

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.Obligation
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpecPPM.DJTransport (compilePPM railNorm)
open FormalRV.QParamSpecPPM.FoldInduction
open FormalRV.QParamSpecPPM.FrameLeaf
open FormalRV.Examples.PauliCond

qppm_file_def condQppm  from "FormalRV/Examples/PauliCond/93_PauliCond.qppm"

qppm_spec_def condSpec  from "FormalRV/Examples/PauliCond/93_PauliCond.qppm" for "program"

theorem cond_columns :
    condSpec.binders = condReq.binders ∧ condSpec.requires = condReq.requires
  ∧ condSpec.assumes = condReq.assumes ∧ condSpec.ensures = condReq.ensures :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## §7 ★★★★★ RUNG 4 — `93_PauliCond`, A PARAMETRIC CONDITIONAL

★ `toBaseCom`'s `ite` arm takes the branch that RUNS, so the compiled fold's body is an `if` over
the same `testBit` the source tests.  `93` is the general form of the four pure-frame constant-load
gadgets already in the corpus. -/

theorem cond_pre_gives_le (de : DefEnv) (fuel : Nat) (dim : Nat) (env : VarEnv) (aenv : ArrEnv)
    (h : condSpec.pre de fuel (ctxOfEnv dim env)) :
    (GExpr.var "n").eval env aenv ≤ dim := by
  set N := (GExpr.var "n").eval env aenv with hN
  have hlk : (ctxOfEnv dim env).lookupVar "n" = ((N : ℕ) : ℂ) :=
    ctxOfEnv_lookupVar dim env aenv "n" (by decide)
  unfold SpecBlock.pre at h
  rw [show condSpec.binders = [("v", some ((SExpr.lit 2).pow (.var "n")))] from rfl] at h
  have hbound : toN (SExpr.evalF de fuel (ctxOfEnv dim env) ((SExpr.lit 2).pow (.var "n")))
      = 2 ^ N :=
    valN_toN (valN_pow de fuel _ _ _ 2 N (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hlk))
  have h0 : SProp'.holds de fuel ((ctxOfEnv dim env).withVar "v" ((0:Nat):ℂ))
      (SProp'.and (.cmp .lt (.lit 0) (.var "n"))
        (SProp'.and (.cmp .le (.var "n") (.var "dim"))
          (.cmp .lt (.var "cst") ((SExpr.lit 2).pow (.var "n"))))) :=
    h 0 (by rw [hbound]; exact Nat.two_pow_pos N)
  obtain ⟨-, hle, -⟩ := h0
  have hlk2 : Ctx.lookupVar ((ctxOfEnv dim env).withVar "v" ((0:Nat):ℂ)) "n" = ((N : ℕ) : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hlk
  have hd2 : Ctx.lookupVar ((ctxOfEnv dim env).withVar "v" ((0:Nat):ℂ)) "dim"
      = ((dim : ℕ) : ℂ) := rfl
  simp only [SProp'.holds, CmpOp.rel, SExpr.evalF, hlk2, hd2, toI_natCast] at hle
  omega

theorem cond_lowers (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (ab mb ma : GExpr) :
    ppmDenote [] 8 aenv dim ab mb ma env condQppm.prog
      = some ((List.range ((GExpr.var "n").eval env aenv)).foldl
                (fun acc k => Com.useq acc
                  (if Nat.testBit ((GExpr.var "cst").eval env aenv) k
                   then Com.useq Com.cskip (Com.embedU (BaseUCom.X k)) else Com.cskip))
                Com.cskip) := by
  unfold ppmDenote
  rw [show toCircFreshInlined [] 8 ab mb ma condQppm.prog
        = some (Circ.forRange "i" (.lit 0) (.var "n")
                  (Circ.ite (GPred.testBit (GExpr.var "cst") (GExpr.var "i"))
                    (Circ.seq Circ.skip (Circ.X (GExpr.add (GExpr.lit 0) (GExpr.var "i"))))
                    Circ.skip))
        from rfl]
  show (Circ.forRange "i" (.lit 0) (.var "n")
          (Circ.ite (GPred.testBit (GExpr.var "cst") (GExpr.var "i"))
            (Circ.seq Circ.skip (Circ.X (GExpr.add (GExpr.lit 0) (GExpr.var "i"))))
            Circ.skip)).toBaseCom aenv dim env 0 = _
  rw [Circ.toBaseCom]
  simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, Nat.sub_zero, leaf_frameX_ite aenv dim env]
  exact foldl_option_some _ _ _

/-- ★★★★★★ **`93_PauliCond` SATISFIES ITS `.qppm` SPEC, AT EVERY `n` AND EVERY `cst`.** -/
theorem cond_ppmSpecSat (de : DefEnv) (fuel : Nat) (aenv : ArrEnv) (ab mb ma : GExpr) :
    ppmSpecSat condSpec de fuel [] 8 aenv ab mb ma condQppm.prog := by
  refine ppmSpecSat_of_denote_cEquiv (fun dim env hpre => ?_)
  refine ⟨_, (List.range ((GExpr.var "n").eval env aenv)).foldl
              (fun acc k => Com.useq acc
                (if Nat.testBit ((GExpr.var "cst").eval env aenv) k
                 then Com.embedU (BaseUCom.X k) else Com.cskip)) Com.cskip,
    cond_lowers aenv dim env ab mb ma,
    c_equiv_foldl _ _ (fun k => cskip_leaf_ite _ k) _ _ _ (c_equiv_refl _), ?_⟩
  exact specTriple_congr_fields cond_columns.1.symm cond_columns.2.2.1.symm
    cond_columns.2.2.2.symm
    (cond_correct de fuel _ dim ((GExpr.var "n").eval env aenv)
      ((GExpr.var "cst").eval env aenv)
      (ctxOfEnv_lookupVar dim env aenv "n" (by decide))
      (ctxOfEnv_lookupVar dim env aenv "cst" (by decide))
      (cond_pre_gives_le de fuel dim env aenv hpre))

theorem cond_is_satisfiable (de : DefEnv) (fuel : Nat) :
    ppmSpecSat_nonvacuous condSpec de fuel :=
  ⟨2, [("n", 2), ("cst", 2)],
    pre_congr_fields cond_columns.1 cond_columns.2.1 (cond_pre_is_satisfiable de fuel)⟩

prog_def condProgC  from "FormalRV/Examples/PauliCond/93_PauliCond.prog"

theorem cond_artifact_is_the_compilation :
    (compilePPM condProgC).map railNorm = some condQppm.prog := by decide

qppm_file_def badPolQppm   from "FormalRV/Examples/PauliCond/93_PauliCondBadPolarity.qppm"

end FormalRV.Examples.PauliCond.PPMSpecSat
