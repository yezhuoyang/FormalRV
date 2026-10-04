/-
  FormalRV.Examples.PauliSeq.PPMSpecSat
  ─────────────────────────────────────
  **`PauliSeq` — SEQUENCING SATISFIES ITS `.qppm` SPEC — `ppmSpecSat`, not a restatement.**

  | program | the arm it forces |
  |---|---|
  | `X(0); X(1)` | `seq` |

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
import FormalRV.Examples.PauliSeq.Proof

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Examples.PauliSeq.PPMSpecSat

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
open FormalRV.Examples.PauliSeq

qppm_file_def seqQppm   from "FormalRV/Examples/PauliSeq/PauliSeq.qppm"

qppm_source_row_def seqSpec from "FormalRV/Examples/PauliSeq/PauliSeq.qppm"
  source_prog "FormalRV/Examples/PauliSeq/PauliSeq.prog" for "program"

theorem seq_columns :
    seqSpec.binders = seqReq.binders ∧ seqSpec.requires = seqReq.requires
  ∧ seqSpec.assumes = seqReq.assumes ∧ seqSpec.ensures = seqReq.ensures :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## §5 ★★★★★ RUNG 2 — `PauliSeq`, SEQUENCING -/

theorem seq_lowers (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (ab mb ma : GExpr) :
    ppmDenote [] 8 aenv dim ab mb ma env seqQppm.prog
      = some (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.X 0)))
                       (Com.useq Com.cskip (Com.embedU (BaseUCom.X 1)))) := by
  unfold ppmDenote
  rw [show toCircFreshInlined [] 8 ab mb ma seqQppm.prog
        = some (Circ.seq (Circ.seq Circ.skip (Circ.X (GExpr.add (GExpr.lit 0) (GExpr.lit 0))))
                         (Circ.seq Circ.skip (Circ.X (GExpr.add (GExpr.lit 0) (GExpr.lit 1)))))
        from rfl]
  rfl

theorem seq_ppmSpecSat (de : DefEnv) (fuel : Nat) (aenv : ArrEnv) (ab mb ma : GExpr) :
    ppmSpecSat seqSpec de fuel [] 8 aenv ab mb ma seqQppm.prog := by
  refine ppmSpecSat_of_denote_cEquiv (fun dim env hpre => ?_)
  refine ⟨_, Com.useq (Com.embedU (BaseUCom.X 0)) (Com.embedU (BaseUCom.X 1)),
    seq_lowers aenv dim env ab mb ma,
    c_useq_congr _ _ _ _ (cskip_leaf _) (cskip_leaf _), ?_⟩
  refine specTriple_congr_fields seq_columns.1.symm seq_columns.2.2.1.symm
    seq_columns.2.2.2.symm (seq_correct de fuel _ dim ?_)
  exact seq_pre_gives_dim_gt_one de fuel dim _
    (pre_congr_fields seq_columns.1.symm seq_columns.2.1.symm hpre)

theorem seq_is_satisfiable (de : DefEnv) (fuel : Nat) :
    ppmSpecSat_nonvacuous seqSpec de fuel :=
  ⟨2, [("n", 2)],
    pre_congr_fields seq_columns.1 seq_columns.2.1 (seq_pre_is_satisfiable de fuel)⟩

prog_def seqProgC   from "FormalRV/Examples/PauliSeq/PauliSeq.prog"

theorem seq_artifact_is_the_compilation :
    (compilePPM seqProgC).map railNorm = some seqQppm.prog := by decide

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
theorem seqSpec_transport :
    SpecText.transportRow (SpecText.Row.ofBlock seqSpec none) "program" none
      (some SpecText.programLterm) = some seqSpec_artifact := by
  qppm_kernel_rfl

#verify_clean FormalRV.Examples.PauliSeq.PPMSpecSat.seqSpec_transport

end FormalRV.Examples.PauliSeq.PPMSpecSat
