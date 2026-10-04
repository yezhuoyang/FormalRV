/-
  FormalRV.Examples.PauliCall.PPMSpecSat
  ──────────────────────────────────────
  **`PauliCall` — THE CALL SATISFIES ITS `.qppm` SPEC — `ppmSpecSat`, not a restatement.**

  | program | the arm it forces |
  |---|---|
  | `loadConst(n, cst)` | `call`, through `inlineCalls` |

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
import FormalRV.Examples.PauliCall.Proof

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Examples.PauliCall.PPMSpecSat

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
open FormalRV.Examples.PauliCall

qppm_file_def callQppm  from "FormalRV/Examples/PauliCall/PauliCall.qppm"

qppm_source_row_def callSpec from "FormalRV/Examples/PauliCall/PauliCall.qppm"
  source_prog "FormalRV/Examples/PauliCall/PauliCall.prog" for "program"

theorem call_columns :
    callSpec.binders = callProgReq.binders ∧ callSpec.requires = callProgReq.requires
  ∧ callSpec.assumes = callProgReq.assumes ∧ callSpec.ensures = callProgReq.ensures :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## §8 ★★★★★★ RUNG 5 — `PauliCall`, A GADGET CALL

★★ THIS RUNG TESTS `inlineCalls`, AND NOTHING ELSE NEW.  `PauliCall.qppm`'s program is a single
`call loadConst(n, cst)`; the callee's parameters are `w`/`k` and the caller passes `n`/`cst`, so
what the substitution has to get right is the RENAMING.  It does: the inlined circuit is
`PauliCond`'s, letter for letter, with the caller's names in place of the callee's — which is
why §8 reuses §7's leaf and fold lemmas rather than repeating them.

⚠⚠ **THE `.prog` SIDE FIXES THE `DefEnv`.**  `callProg_correct` is stated at `callDefs`, the
`define` table parsed out of `PauliCall.prog`, not at an arbitrary `de`.  So this obligation is
too — and `call_defs_transfer` below is the `rfl` that the artifact's OWN table is that same table.
Without it the statement would be about a table the `.qppm` does not carry. -/

/-- ★★ **THE `define` TABLE RODE ACROSS TOO.**  The emitter copies the `.prog` header verbatim; this
is that claim, mechanised, and it is what lets the `.prog`-side row be cited at all.

⚠ IT IS NOT DECORATION.  `SExpr.evalF`'s `.app` arm is `| none => 0`, so a spec evaluated against
the wrong table denotes the ZERO VECTOR — with no error and every text gate still green. -/
theorem call_defs_transfer : callSpec_defs = callDefs := rfl

theorem call_pre_gives_le (fuel : Nat) (dim : Nat) (env : VarEnv) (aenv : ArrEnv)
    (h : callSpec.pre callDefs fuel (ctxOfEnv dim env)) :
    (GExpr.var "n").eval env aenv ≤ dim := by
  set N := (GExpr.var "n").eval env aenv with hN
  have hlk : (ctxOfEnv dim env).lookupVar "n" = ((N : ℕ) : ℂ) :=
    ctxOfEnv_lookupVar dim env aenv "n" (by decide)
  unfold SpecBlock.pre at h
  rw [show callSpec.binders = [("v", some ((SExpr.lit 2).pow (.var "n")))] from rfl] at h
  have hbound : toN (SExpr.evalF callDefs fuel (ctxOfEnv dim env) ((SExpr.lit 2).pow (.var "n")))
      = 2 ^ N :=
    valN_toN (valN_pow callDefs fuel _ _ _ 2 N (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hlk))
  have h0 : SProp'.holds callDefs fuel ((ctxOfEnv dim env).withVar "v" ((0:Nat):ℂ))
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

/-- ★★ **THE CALL IS RESOLVED, NOT REFUSED** — and what it resolves to is `PauliCond`'s circuit
at the caller's names.  ⚠ THE GADGET ENVIRONMENT IS THE ARTIFACT'S OWN `gadgets` FIELD, so this is a
statement about the file rather than about a table assembled here. -/
theorem call_lowers (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (ab mb ma : GExpr) :
    ppmDenote callQppm.gadgets 8 aenv dim ab mb ma env callQppm.prog
      = some ((List.range ((GExpr.var "n").eval env aenv)).foldl
                (fun acc k => Com.useq acc
                  (if Nat.testBit ((GExpr.var "cst").eval env aenv) k
                   then Com.useq Com.cskip (Com.embedU (BaseUCom.X k)) else Com.cskip))
                Com.cskip) := by
  unfold ppmDenote
  rw [show toCircFreshInlined callQppm.gadgets 8 ab mb ma callQppm.prog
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
  simp only [nexpr_eval, Nat.sub_zero, leaf_frameX_ite aenv dim env]
  exact foldl_option_some _ _ _

/-- ★★★★★★ **`PauliCall` SATISFIES ITS `.qppm` SPEC** — the call resolved, at every `n`, `cst`. -/
theorem call_ppmSpecSat (fuel : Nat) (aenv : ArrEnv) (ab mb ma : GExpr) :
    ppmSpecSat callSpec callDefs fuel callQppm.gadgets 8 aenv ab mb ma callQppm.prog := by
  refine ppmSpecSat_of_denote_cEquiv (fun dim env hpre => ?_)
  refine ⟨_, (List.range ((GExpr.var "n").eval env aenv)).foldl
              (fun acc k => Com.useq acc
                (if Nat.testBit ((GExpr.var "cst").eval env aenv) k
                 then Com.embedU (BaseUCom.X k) else Com.cskip)) Com.cskip,
    call_lowers aenv dim env ab mb ma,
    c_equiv_foldl _ _ (fun k => cskip_leaf_ite _ k) _ _ _ (c_equiv_refl _), ?_⟩
  exact specTriple_congr_fields call_columns.1.symm call_columns.2.2.1.symm
    call_columns.2.2.2.symm
    (callProg_correct fuel _ dim ((GExpr.var "n").eval env aenv)
      ((GExpr.var "cst").eval env aenv)
      (ctxOfEnv_lookupVar dim env aenv "n" (by decide))
      (ctxOfEnv_lookupVar dim env aenv "cst" (by decide))
      (call_pre_gives_le fuel dim env aenv hpre))

theorem call_is_satisfiable (fuel : Nat) :
    ppmSpecSat_nonvacuous callSpec callDefs fuel :=
  ⟨2, [("n", 2), ("cst", 2)],
    pre_congr_fields call_columns.1 call_columns.2.1 (callProg_pre_is_satisfiable callDefs fuel)⟩

prog_def callProgC  from "FormalRV/Examples/PauliCall/PauliCall.prog"

/-- ⚠ `94`'s SOURCE IS A `call`, so `compilePPM` produces a `.call` and the artifact keeps it —
the gadget is NOT inlined into the file.  That is the property the rung exists to test: inlining
happens at `toCircFreshInlined` (§8), not at emission. -/
theorem call_artifact_is_the_compilation :
    (compilePPM callProgC).map railNorm = some callQppm.prog := by decide

qppm_file_def badArgQppm   from "FormalRV/Examples/PauliCall/PauliCallBadArg.qppm"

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
theorem callSpec_transport :
    SpecText.transportRow (SpecText.Row.ofBlock callSpec none) "program" none
      (some SpecText.programLterm) = some callSpec_artifact := by
  qppm_kernel_rfl

#verify_clean FormalRV.Examples.PauliCall.PPMSpecSat.callSpec_transport

end FormalRV.Examples.PauliCall.PPMSpecSat
