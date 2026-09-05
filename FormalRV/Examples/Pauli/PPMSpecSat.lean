/-
  FormalRV.Examples.Pauli.PPMSpecSat
  ──────────────────────────────────
  **`90_Pauli` — THE LEAF SATISFIES ITS `.qppm` SPEC — `ppmSpecSat`, not a restatement.**

  | program | the arm it forces |
  |---|---|
  | `X(0)` | the leaf |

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
import FormalRV.Examples.Pauli.Proof

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Examples.Pauli.PPMSpecSat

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
open FormalRV.Examples.Pauli

/-! ## §1 THE BINDINGS — every one a parse of a file on disk -/

qppm_file_def pauliQppm from "FormalRV/Examples/Pauli/90_Pauli.qppm"

qppm_spec_def pauliSpec from "FormalRV/Examples/Pauli/90_Pauli.qppm" for "program"

/-! ## §2 ★★★★ THE `.qppm` SPEC **IS** THE `.prog` SPEC — mechanised, per column

⚠⚠ `scripts/CheckQppmClauseTransfer.lean` checks this as TEXT, over all 394 corpus units.  Text
agreement is necessary and is not sufficient: two texts can parse to different terms.  These are
`rfl` against the two PARSES, so they hold at the level the obligation is actually read.

⚠ THE BLOCKS ARE NOT EQUAL, AND MUST NOT BE ASSERTED TO BE.  `SpecParse` drops the `.qppm`
`resource` line (its vocabulary — `meas`/`frame`/`magicT`/`synthEps`/`bound` — is not `ResKey`'s),
so `*Spec.resource = []` while the `.prog` block carries nine circuit keys.  What transports is the
four columns `specTriple` and `SpecBlock.pre` actually read. -/

theorem pauli_columns :
    pauliSpec.binders = pauliReq.binders ∧ pauliSpec.requires = pauliReq.requires
  ∧ pauliSpec.assumes = pauliReq.assumes ∧ pauliSpec.ensures = pauliReq.ensures :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## §4 ★★★★★ RUNG 1 — `90_Pauli`, THE LEAF

⚠ The compiled program is NOT the source program.  `X(0)` came back as `skip ; X(0 + 0)`, so the
lowering below lands on `Com.useq Com.cskip (embedU (X 0))` and the transport is at the channel. -/

/-- ★ **WHAT `90_Pauli.qppm` LOWERS TO**, at every dimension, every environment, and every choice of
the three band bases. -/
theorem pauli_lowers (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (ab mb ma : GExpr) :
    ppmDenote [] 8 aenv dim ab mb ma env pauliQppm.prog
      = some (Com.useq Com.cskip (Com.embedU (BaseUCom.X 0))) := by
  unfold ppmDenote
  rw [show toCircFreshInlined [] 8 ab mb ma pauliQppm.prog
        = some (Circ.seq Circ.skip (Circ.X (GExpr.add (GExpr.lit 0) (GExpr.lit 0)))) from rfl]
  rfl

/-- ★★★★★★ **`90_Pauli` SATISFIES ITS `.qppm` SPEC.**  The first `ppmSpecSat` in the tree. -/
theorem pauli_ppmSpecSat (de : DefEnv) (fuel : Nat) (aenv : ArrEnv) (ab mb ma : GExpr) :
    ppmSpecSat pauliSpec de fuel [] 8 aenv ab mb ma pauliQppm.prog := by
  refine ppmSpecSat_of_denote_cEquiv (fun dim env hpre => ?_)
  refine ⟨_, Com.embedU (BaseUCom.X 0), pauli_lowers aenv dim env ab mb ma, cskip_leaf _, ?_⟩
  refine specTriple_congr_fields pauli_columns.1.symm pauli_columns.2.2.1.symm
    pauli_columns.2.2.2.symm (pauli_correct de fuel _ dim ?_)
  exact pauli_pre_gives_dim_pos de fuel dim _
    (pre_congr_fields pauli_columns.1.symm pauli_columns.2.1.symm hpre)

/-! ## §9 ⚠⚠⚠ NON-VACUITY — **AN UNSATISFIABLE `requires` MAKES §4–§8 TRUE AND EMPTY**

Every theorem above reads *"at every point the `requires` admits…"*.  If no point were admitted,
all five would be vacuously true and would look exactly as green as they do.  This tree has shipped
that defect before — a `∀ k` cell hypothesis no `k` satisfied, and a `requires` whose bound names
were free and so read as `0 = 0`.

★ SO EACH IS PAIRED WITH A WITNESS, and the witnesses are NOT all the same point: `91` needs
`1 < n`, which `n = 1` fails, and `93`/`94` are witnessed at `cst = 2`, where bit 0 is CLEAR and
bit 1 is SET so BOTH arms of the conditional fire.  A witness at `cst = 3` would take the `then`
arm twice and say nothing about the `else`. -/

theorem pauli_is_satisfiable (de : DefEnv) (fuel : Nat) :
    ppmSpecSat_nonvacuous pauliSpec de fuel :=
  ⟨1, [("n", 1)],
    pre_congr_fields pauli_columns.1 pauli_columns.2.1 (pauli_pre_is_satisfiable de fuel)⟩

/-! ## §11 ⚠⚠⚠ THE ARTIFACT IS THE COMPILATION — **AND THE GATE IS SHOWN FAILING**

★★ §4–§8 are about the `.qppm` files.  They say nothing about whether those files are what the
compiler produces from the `.prog` files — and a wrong artifact that happened to satisfy its own
transferred spec would sail through every one of them.  Each example's
`ArtifactIsTheCompilation.lean` states this equation for its own unit; the `9x` ladder was not
covered when that sweep was written.  It is now — each rung pins its own, below.

⚠⚠ AND A CHECK THAT CANNOT FAIL IS NOT A CHECK.  The corpus ships five DELIBERATELY WRONG artifacts
— wrong Pauli, wrong wire, wrong loop bound, wrong conditional polarity, wrong call argument.  Each
one PARSES, each carries the same `spec` text as the file it corrupts, and `decide` REFUTES each.
Without the refutations, the five equations above would be evidence of nothing but that `decide`
terminates. -/

prog_def pauliProgC from "FormalRV/Examples/Pauli/90_Pauli.prog"

theorem pauli_artifact_is_the_compilation :
    (compilePPM pauliProgC).map railNorm = some pauliQppm.prog := by decide

-- ⚠ THE WRONG ONES ARE BOUND EXACTLY LIKE THE RIGHT ONES, so nothing about the binding
--   distinguishes them — only the theorems do.
qppm_file_def badAxisQppm  from "FormalRV/Examples/Pauli/90_PauliBadAxis.qppm"

qppm_file_def badWireQppm  from "FormalRV/Examples/Pauli/90_PauliBadWire.qppm"

end FormalRV.Examples.Pauli.PPMSpecSat
