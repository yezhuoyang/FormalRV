/-
  FormalRV.Examples.PauliLoop.PPMSpecSat
  ──────────────────────────────────────
  **`PauliLoop` — A PARAMETRIC LOOP SATISFIES ITS `.qppm` SPEC — `ppmSpecSat`, not a restatement.**

  | program | the arm it forces |
  |---|---|
  | `for 0≤i<n: X(i)` | `forRange` — the first PARAMETRIC rung |

  This is one rung of the five-rung Pauli ladder.  The ladder's shared reasoning — why these five
  are provable at all, what they do NOT depend on, and the three things a reader should check — is
  in `FormalRV/Examples/PauliLadder.lean`, which also conjoins all five in one statement.

  ★ THE OBLIGATION IS THE PARSE.  The `SpecBlock` below is `qppm_source_row_def` (P8 v3,
  2026-10-03): the source's exact row read in the `.qppm`'s own definitions, beside the row the
  `.qppm` prints (`…Spec_artifact`, its own `within ||Tr_anc(.)||_1` bound); §T proves in the kernel
  that the printed row is the exact row transported.  Nothing is hand-written.

  ★ THE `.prog` SIDE IS PROVED, NOT ASSUMED — `Proof.lean`'s `_correct` in this same folder.

  ⚠ THE TRANSPORT IS AT THE CHANNEL, AND IT HAS TO BE.  `ppmSpecSat_of_denote_eq` wants
  `ppmDenote … = src.toBaseCom …`, which is FALSE here for a structural reason: the compiled
  program carries a seed `skip` and a placement offset the source does not.  `specTriple` reads the
  command only through `c_eval C ρin`, so the honest hypothesis is `c_equiv`.

  ⚠ NON-VACUITY.  The `ppmSpecSat` below is paired with a satisfiable-precondition witness.  An
  unsatisfiable `requires` makes the obligation TRUE and empty.
-/

import FormalRV.QParamSpecPPM.Semantics.Obligation
import FormalRV.QParamSpecPPM.Surface.SpecParse
import FormalRV.QParamSpecPPM.Surface.SourceRowSurface
import FormalRV.QParamSpecPPM.Surface.FromQppm
import FormalRV.QParamSpecPPM.Surface.PPMCompileNorm
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpecPPM.Semantics.FoldInduction
import FormalRV.QParamSpecPPM.Capsules.FrameLeaf
import FormalRV.Examples.PauliLoop.Proof

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Examples.PauliLoop.PPMSpecSat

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
open FormalRV.Examples.PauliLoop

qppm_file_def loopQppm  from "FormalRV/Examples/PauliLoop/PauliLoop.qppm"

qppm_source_row_def loopSpec from "FormalRV/Examples/PauliLoop/PauliLoop.qppm"
  source_prog "FormalRV/Examples/PauliLoop/PauliLoop.prog" for "program"

theorem loop_columns :
    loopSpec.binders = loopReq.binders ∧ loopSpec.requires = loopReq.requires
  ∧ loopSpec.assumes = loopReq.assumes ∧ loopSpec.ensures = loopReq.ensures :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## §6 ★★★★★ RUNG 3 — `PauliLoop`, A PARAMETRIC LOOP

★ THE FIRST RUNG THAT IS NOT A FIXED CIRCUIT.  `n` is symbolic, so the lowering is a fold over
`List.range n` and the theorem holds at every `n` at once — §3's two inductions are what carry it.

⚠ THE VALUE OF `n` IS READ OUT OF THE ENVIRONMENT THE CIRCUIT IS BUILT AT, not chosen.  That is
what `ctxOfEnv_lookupVar` is for: the spec and the circuit must be at the SAME point, and making
that possible is the whole reason `ppmSpecSat` has the shape it does. -/

/-- ⚠ THE PRECONDITION IS THE ONLY SOURCE OF `n ≤ dim`, and it must be read THROUGH the binder:
`SpecBlock.pre` wraps `requires` in `underBinders`, so the conjunction is reachable only after
picking a `v` — and the bound is `2^n`, which is positive, so `v = 0` is admissible. -/
theorem loop_pre_gives_le (de : DefEnv) (fuel : Nat) (dim : Nat) (env : VarEnv) (aenv : ArrEnv)
    (h : loopSpec.pre de fuel (ctxOfEnv dim env)) :
    (GExpr.var "n").eval env aenv ≤ dim := by
  set N := (GExpr.var "n").eval env aenv with hN
  have hlk : (ctxOfEnv dim env).lookupVar "n" = ((N : ℕ) : ℂ) :=
    ctxOfEnv_lookupVar dim env aenv "n" (by decide)
  unfold SpecBlock.pre at h
  rw [show loopSpec.binders = [("v", some ((SExpr.lit 2).pow (.var "n")))] from rfl] at h
  have hbound : toN (SExpr.evalF de fuel (ctxOfEnv dim env) ((SExpr.lit 2).pow (.var "n")))
      = 2 ^ N :=
    valN_toN (valN_pow de fuel _ _ _ 2 N (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hlk))
  have h0 : SProp'.holds de fuel ((ctxOfEnv dim env).withVar "v" ((0:Nat):ℂ))
      (SProp'.and (.cmp .lt (.lit 0) (.var "n")) (.cmp .le (.var "n") (.var "dim"))) :=
    h 0 (by rw [hbound]; exact Nat.two_pow_pos N)
  obtain ⟨-, hle⟩ := h0
  have hlk2 : Ctx.lookupVar ((ctxOfEnv dim env).withVar "v" ((0:Nat):ℂ)) "n" = ((N : ℕ) : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hlk
  have hd2 : Ctx.lookupVar ((ctxOfEnv dim env).withVar "v" ((0:Nat):ℂ)) "dim"
      = ((dim : ℕ) : ℂ) := rfl
  simp only [SProp'.holds, CmpOp.rel, SExpr.evalF, hlk2, hd2, toI_natCast] at hle
  omega

/-- ★ **WHAT `PauliLoop.qppm` LOWERS TO** — a fold, at a symbolic trip count. -/
theorem loop_lowers (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (ab mb ma : GExpr) :
    ppmDenote [] 8 aenv dim ab mb ma env loopQppm.prog
      = some ((List.range ((GExpr.var "n").eval env aenv)).foldl
                (fun acc k => Com.useq acc (Com.useq Com.cskip (Com.embedU (BaseUCom.X k))))
                Com.cskip) := by
  unfold ppmDenote
  rw [show toCircFreshInlined [] 8 ab mb ma loopQppm.prog
        = some (Circ.forRange "i" (.lit 0) (.var "n")
                  (Circ.seq Circ.skip (Circ.X (GExpr.add (GExpr.lit 0) (GExpr.var "i")))))
        from rfl]
  show (Circ.forRange "i" (.lit 0) (.var "n")
          (Circ.seq Circ.skip (Circ.X (GExpr.add (GExpr.lit 0) (GExpr.var "i"))))).toBaseCom
            aenv dim env 0 = _
  rw [Circ.toBaseCom]
  simp only [nexpr_eval, Nat.sub_zero, leaf_frameX aenv dim env]
  exact foldl_option_some _ _ _

/-- ★★★★★★ **`PauliLoop` SATISFIES ITS `.qppm` SPEC, AT EVERY `n`.** -/
theorem loop_ppmSpecSat (de : DefEnv) (fuel : Nat) (aenv : ArrEnv) (ab mb ma : GExpr) :
    ppmSpecSat loopSpec de fuel [] 8 aenv ab mb ma loopQppm.prog := by
  refine ppmSpecSat_of_denote_cEquiv (fun dim env hpre => ?_)
  refine ⟨_, (List.range ((GExpr.var "n").eval env aenv)).foldl
              (fun acc k => Com.useq acc (Com.embedU (BaseUCom.X k))) Com.cskip,
    loop_lowers aenv dim env ab mb ma,
    c_equiv_foldl _ _ (fun k => cskip_leaf _) _ _ _ (c_equiv_refl _), ?_⟩
  exact specTriple_congr_fields loop_columns.1.symm loop_columns.2.2.1.symm
    loop_columns.2.2.2.symm
    (loop_correct de fuel _ dim ((GExpr.var "n").eval env aenv)
      (ctxOfEnv_lookupVar dim env aenv "n" (by decide))
      (loop_pre_gives_le de fuel dim env aenv hpre))

/-- ⚠ `92`'s BINDER BOUND IS `2^n`, NOT A LITERAL, so this cannot reuse `90`'s witness even though
the two `requires` columns are identical: `SpecBlock.pre` carries the binder prefix. -/
theorem loop_is_satisfiable (de : DefEnv) (fuel : Nat) :
    ppmSpecSat_nonvacuous loopSpec de fuel := by
  refine ⟨2, [("n", 2)], ?_⟩
  unfold SpecBlock.pre
  rw [show loopSpec.binders = [("v", some ((SExpr.lit 2).pow (.var "n")))] from rfl]
  intro jv _hjv
  show SProp'.holds de fuel _ loopSpec.requires
  rw [show loopSpec.requires
        = SProp'.and (.cmp .lt (.lit 0) (.var "n")) (.cmp .le (.var "n") (.var "dim")) from rfl]
  simp [SProp'.holds, SExpr.evalF, Ctx.withVar, Ctx.lookupVar, FormalRV.QParamSpecPPM.Obligation.ctxOfEnv, toI, toN]

prog_def loopProgC  from "FormalRV/Examples/PauliLoop/PauliLoop.prog"

theorem loop_artifact_is_the_compilation :
    (compilePPM loopProgC).map railNorm = some loopQppm.prog := by decide

qppm_file_def badBoundQppm from "FormalRV/Examples/PauliLoop/PauliLoopBadBound.qppm"

/-! ## §T ★ THE PRINTED ROWS ARE THE TRANSPORT OF THESE EXACT ROWS (P8 v3, 2026-10-03)

Each artifact row now carries its own error bound `within ||Tr_anc(.)||_1 <= E_g + 2 * (L_g)`, its
outcomes relaxed by the same (`=` split into two one-sided bounds).  The constants above are the
SOURCE's exact rows, read by the strict reader in this artifact's own `amps`/`define` table
(`qppm_source_row_def`); `X_artifact` is the row the artifact prints (`SpecText.artRow`).  The
kernel checks that the printed row is `SpecText.transportRow` of the exact one with the unit's own
logical-error term `L_g = pL * NL_g(xs) + pT * NT_g(xs) + pI * N_I` (`L = pL * N_L + pT * N_T +
pI * N_I` for the program) and no synthesis budget.  Everything proved above about the exact rows
is unchanged. -/

open FormalRV.Descent.Passes in
theorem loopSpec_transport :
    SpecText.transportRow (SpecText.Row.ofBlock loopSpec none) "program" none
      (some SpecText.programLterm) = some loopSpec_artifact := by
  qppm_kernel_rfl

#verify_clean FormalRV.Examples.PauliLoop.PPMSpecSat.loopSpec_transport

end FormalRV.Examples.PauliLoop.PPMSpecSat
