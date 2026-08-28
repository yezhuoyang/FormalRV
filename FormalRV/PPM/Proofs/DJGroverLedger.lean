/-
  FormalRV.PPM.Proofs.DJGroverLedger
  ──────────────────────────────────
  **THE TWENTY-ONE SPEC ROWS OF `10_DJ.qppm` AND `20_Grover.qppm`, AS A MACHINE-CHECKED LEDGER.**

  The owner's instruction is *"prove the specs in `10_DJ.qppm` and `20_Grover.qppm`, and use this to
  get confidence that the `.qppm` are correctly compiled."*  This file is the accounting half: it
  pins WHICH rows exist, WHICH are closed, and — the part a prose status cannot do — proves that two
  of them are **FALSE as currently stated**, so they can never be closed and are not merely open.

  ## THE TWO HALVES OF "CORRECTLY COMPILED", AND WHERE EACH STANDS

  | half | statement | status |
  |---|---|---|
  | the artifact IS the compiler's output | `AllArtifactsCompiled.grover_artifact_is_the_compilation`, `DJTransport.dj_artifact_is_the_compilation` | ✅ both files, `decide` |
  | the compiler PRESERVES MEANING | `Obligation.ppmSpecSat` per unit | **0 of 21 closed**, 2 refuted, 19 open |

  ⚠⚠⚠ **THE COUNT WAS `1 of 21` UNTIL 2026-08-27, AND THAT WAS WRONG.**  `mz`'s row is
  VACUOUS: `mz_hplace_forall_is_false` (§3a) proves its `hplace` hypothesis is FALSE for
  every `anc`, `aenv`, `de` and fuel.  `mz_hplace_is_satisfiable` is still true and still
  useful, but it witnesses an `∃`, and the theorem takes a `∀` — one good instance does not
  rescue a `∀`, one bad instance refutes it.  I made exactly that error when I added the
  witness and called the row "conditional rather than empty".  It is empty.

  ⚠⚠ **THE TWO MUST NOT BE CONFLATED.**  A faithful transcription of a WRONG compiler satisfies the
  first row and nothing else.  `AllArtifactsCompiled`'s own header says so; this file is where the
  second row is counted.

  ## THE LEDGER — measured by `scripts/CheckQppmObligations.lean`, 2026-08-25

  `parse`/`triple`/`names` hold for all 21.  `lowers` is `toCircFresh` + `Circ.comReady`; `axis` is
  the number of `q` factors in the widest measured Pauli product (the gadget's OWN parity ancilla
  excluded — counting it reports every single-qubit `H` as multi-factor).

  | file/unit | arm | axis | status |
  |---|---|---|---|
  | `10_DJ/mz` | writer | 1 | ⚠ **VACUOUS** — `PrimerMz.dj_mz_qppm_spec_holds` typechecks, but its `hplace` is refuted by `mz_hplace_forall_is_false` |
  | `10_DJ/rzLadder` | ket | — | ❌ **REFUTED** — §3 below |
  | `10_DJ/rungCell` | ket | — | ❌ **REFUTED** — §3 below |
  | `10_DJ/nparH`, `hLayerCollapsed` | ket | 1 | open — single-qubit axis, the nearest targets |
  | `10_DJ/probe`, `kickbackCX`, `deferMz`, `djOracle`, `gadgetPaper` | mixed | 2 | open — product axis |
  | `10_DJ/qubitSwap`, `MAJ`, `program` | writer | 2–3 | open |
  | `20_Grover/andChain`, `andChainRev` | writer | 3 | open |
  | `20_Grover/mcz`, `groverOracle`, `groverDiffusion`, `groverIterate`, `groverStep` | ket | 3 | open |
  | `20_Grover/program` | writer | 3 | open |

  ★★ **WHAT THE 18 OPEN ROWS ARE BLOCKED ON IS A SHARED SPINE, NOT EIGHTEEN PROBLEMS.**  Every one
  of them is a chain of `quarterRot` gadgets.  Three of the four pieces that spine needs now exist,
  all at ARBITRARY `dim` and arbitrary distinct wires:

  | piece | theorem | status |
  |---|---|---|
  | the JOINT measurement is the ideal one | `MeasPChannel.measP2_channel` | ✅ |
  | the ancilla's `X` measurement is too | `MeasPChannel.measP1_channel` | ✅ |
  | what the gadget COMPUTES, all four branches | `QuarterRotGadget.quarterRot_branch_op` | ✅ |
  | the `c_eval` assembly: prep · 4 branches · 2 corrections · chain · loop | — | ◻ **OWED** |

  ⚠⚠⚠ **AND A FOURTH THING WAS WRONG AT THE DRIVER LEVEL, NOT THE MATHEMATICS ONE.**  All three
  `TransportDriver` pipelines take "the two channels agree at the assumes state" — **false for every
  compiled gadget**, which leaves outcomes on the `m` record wires and a half-mixed `|Y+⟩` ancilla
  that the source unitary never touches.  ⇒ the 18 rows were unprovable *through the shipped
  drivers* whatever the physics said.  `mz` closed only because its source is ALSO a measurement
  writing the SAME record.  `KetArmTransport.ppmSpecSat_of_progSpec_ketArm` is the repair: the ket
  arm is `satisfiesKetStab`, which FORGETS the wires the `ensures` never names, so the honest
  hypothesis is agreement AFTER FORGETTING.

  ⚠ AND THE `.prog` SIDE IS NOT THE BLOCKER.  Every unit of both files already has its source triple
  proved (`Corpus/Primer/Proof.lean`, `Corpus/Primer/StabArm.lean`, `Corpus/Grover/Proof.lean`,
  `Corpus/DJ/Proof.lean`), so `hSrc` is available for all 21.

  ## ⚠⚠ AND TWO COLUMNS ARE OUTSIDE `ppmSpecSat` ENTIRELY

  A `SpecBlock` carries four content columns.  `ppmSpecSat` checks `requires → (denote ∧ specTriple)`
  and `specTriple` reads `assumes`/`ensures` ONLY — so even the CLOSED row proves two of four.
  `outcomes` (DJ's `Pr[c[0,n) = a] = 1`, Grover's `groverProb(n,k)`) and `resource` are not claimed.
  §4 records that as theorems rather than as prose.
-/
import FormalRV.PPM.Proofs.PrimerMz
import FormalRV.PPM.Proofs.MeasPChannel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.PPM.Proofs.DJGroverLedger

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.SpecParse
open FormalRV.QParamSpecPPM.Obligation
open FormalRV.Descent.CoherentPPM
open FormalRV.QParamPPM
open FormalRV.QParamPPM.ToCirc
open FormalRV.Shor.Program.GateLang

/-! ## §1 ★★ THE TWO ARTIFACTS, AND THE SIZE OF THE JOB

⚠ A LEDGER THAT MISCOUNTS ITS OWN ROWS IS WORSE THAN NONE.  These `decide`s hold the "13 + 8"
above to the parsed files. -/

qppm_file_def groverQppm from "FormalRV/PPM/Examples/20_Grover.qppm"

/-- ★ `10_DJ.qppm` declares THIRTEEN spec blocks. -/
theorem dj_has_13_specs : PrimerMz.djQppm.specs.length = 13 := by decide

/-- ★ `20_Grover.qppm` declares EIGHT. -/
theorem grover_has_8_specs : groverQppm.specs.length = 8 := by decide

/-- ★★ AND THE UNIT NAMES ARE THE ONES THE LEDGER LISTS — a `specs` list of the right LENGTH but the
wrong CONTENT would pass the two counts above. -/
theorem dj_unit_names :
    PrimerMz.djQppm.specs.map Prod.fst
      = ["probe", "kickbackCX", "qubitSwap", "nparH", "hLayerCollapsed", "rzLadder", "rungCell",
         "MAJ", "deferMz", "mz", "gadgetPaper", "djOracle", "program"] := by decide

theorem grover_unit_names :
    groverQppm.specs.map Prod.fst
      = ["groverIterate", "groverDiffusion", "groverOracle", "mcz", "andChain", "andChainRev",
         "groverStep", "program"] := by decide

/-! ## §2 ★ THE CLOSED ROW

★ `mz` is closed for DJ by `PrimerMz.dj_mz_qppm_spec_holds`, which is stated at DJ's OWN gadget
(the `Option.some` peeled off `dj_mz_is_mzP`) rather than transported by hand from the primer.
Nothing is re-proved here; the pin below only records that the row this ledger counts as closed is
the row that theorem is about. -/

theorem the_closed_row_is_djs_own :
    (PrimerMz.djQppm.gadgets.find? (fun g => g.name == "mz")).map (fun g => g.body)
      = some PrimerMz.mzP := PrimerMz.dj_mz_is_mzP

/-! ## §3 ★★★★★★ **TWO ROWS ARE FALSE, AND THAT IS A RESULT**

⚠⚠⚠ **`rzLadder` AND `rungCell` CONTAIN A `ppmrot`, AND `ppmSpecSat` DEMANDS THE LOWERING SUCCEED.**
So their obligations are not open — they are FALSE, and no amount of work on the quarter-rotation
theory will close them.

★★ **AND THE REFUSAL IS CORRECT SEMANTICS, NOT A GAP.**  A rotation at a SYMBOLIC depth has no exact
Clifford+T form (`Descent.ExactSynthesisImpossible`), so any circuit `toCircFresh` produced for one
would be FABRICATED.  `ppmSpecSat` being false is the honest report; a lowering that invented a
circuit would make the row look provable and be a lie.  ⇒ these two rows need the ε-carrying
obligation (`Spec`'s `within ||.|| ≤ …` column), which `ppmSpecSat` does not have.

⚠ THE NON-VACUITY HALF IS THE LOAD-BEARING ONE.  `ppmSpecSat_false_of_denote_none` needs a point the
`requires` ADMITS: with an unsatisfiable `requires` the obligation would be vacuously TRUE and the
refutation would be unprovable rather than merely unproved.  §3a supplies the witnesses. -/

qppm_spec_def rzLadderSpec from "FormalRV/PPM/Examples/10_DJ.qppm" for "rzLadder"
qppm_spec_def rungCellSpec from "FormalRV/PPM/Examples/10_DJ.qppm" for "rungCell"

/-- The `rzLadder` body, read out of the artifact — not transcribed. -/
def rzLadderBody : PPMSymN :=
  ((PrimerMz.djQppm.gadgets.find? (fun g => g.name == "rzLadder")).map
      (fun g => g.body)).getD .nop

def rungCellBody : PPMSymN :=
  ((PrimerMz.djQppm.gadgets.find? (fun g => g.name == "rungCell")).map
      (fun g => g.body)).getD .nop

/-! ### §3a THE PRECONDITIONS ARE SATISFIABLE -/

/-- `rzLadder`'s `requires q0 < dim ∧ 3 ≤ j`, at `q0 = 0`, `j = 3`, `dim = 4`. -/
theorem rzLadder_is_satisfiable : ppmSpecSat_nonvacuous rzLadderSpec rzLadderSpec_defs 64 := by
  refine ⟨4, [("q0", 0), ("j", 3)], ?_, ?_⟩ <;>
  · have hq : Ctx.lookupVar
        { vars := [("dim", ((4:ℕ):ℂ)), ("q0", ((0:ℕ):ℂ)), ("j", ((3:ℕ):ℂ))] } "q0"
        = ((0:ℕ):ℂ) := rfl
    have hj : Ctx.lookupVar
        { vars := [("dim", ((4:ℕ):ℂ)), ("q0", ((0:ℕ):ℂ)), ("j", ((3:ℕ):ℂ))] } "j"
        = ((3:ℕ):ℂ) := rfl
    have hd : Ctx.lookupVar
        { vars := [("dim", ((4:ℕ):ℂ)), ("q0", ((0:ℕ):ℂ)), ("j", ((3:ℕ):ℂ))] } "dim"
        = ((4:ℕ):ℂ) := rfl
    simp only [Obligation.ctxOfEnv, List.map, SProp'.holds, CmpOp.rel, SExpr.evalF, hq, hj, hd,
               toI_natCast]
    norm_num [toI]

/-- `rungCell`'s `requires base + 1 + k < dim` — and its block opens with `∀ u < 2 . ∀ v < 2 .`, so
the witness must survive TWO binders. -/
theorem rungCell_is_satisfiable : ppmSpecSat_nonvacuous rungCellSpec rungCellSpec_defs 64 := by
  refine ⟨4, [("base", 0), ("k", 0)], ?_⟩
  intro u _hu
  intro v _hv
  -- ⚠ TWO binders consumed, and the residue is `underBinders … []`, NOT the conjunction itself.
  rw [TransportDriver.underBinders_nil]
  have hb : Ctx.lookupVar
      (Ctx.withVar (Ctx.withVar
        { vars := [("dim", ((4:ℕ):ℂ)), ("base", ((0:ℕ):ℂ)), ("k", ((0:ℕ):ℂ))] } "u" (u : ℂ))
        "v" (v : ℂ)) "base" = ((0:ℕ):ℂ) := rfl
  have hk : Ctx.lookupVar
      (Ctx.withVar (Ctx.withVar
        { vars := [("dim", ((4:ℕ):ℂ)), ("base", ((0:ℕ):ℂ)), ("k", ((0:ℕ):ℂ))] } "u" (u : ℂ))
        "v" (v : ℂ)) "k" = ((0:ℕ):ℂ) := rfl
  have hd : Ctx.lookupVar
      (Ctx.withVar (Ctx.withVar
        { vars := [("dim", ((4:ℕ):ℂ)), ("base", ((0:ℕ):ℂ)), ("k", ((0:ℕ):ℂ))] } "u" (u : ℂ))
        "v" (v : ℂ)) "dim" = ((4:ℕ):ℂ) := rfl
  -- ⚠⚠ THE `show` IS DOING REAL WORK.  `rungCell`'s `requires` is a SINGLE comparison (no `∧`), so
  --   unlike every two-conjunct row the anonymous constructor never forced a whnf — and
  --   `SProp'.holds`, a match on the `SProp'` constructor, cannot fire against an unreduced
  --   projection of an ELABORATOR-GENERATED constant.  ★ `simp only [rungCellSpec]` is not the fix:
  --   `qppm_spec_def` produces no equation lemma, so simp reports
  --   `enableRealizationsForConst must be called`.  `show` reduces it by defeq instead.
  show CmpOp.rel CmpOp.lt _ _
  simp only [Obligation.ctxOfEnv, List.map, SExpr.evalF, hb, hk, hd, toI_natCast]
  norm_num [toI, CmpOp.rel]


/-! ### §3c ⚠⚠⚠ **THE `hplace` WITNESS `PrimerMz` MARKS AS OWED**

`PrimerMz.mz_qppm_spec_holds` — the one closed row of `10_DJ.qppm` — carries `hplace` as a
HYPOTHESIS: the measurement ancilla must sit off the program's wires.  Its own docstring says
plainly:

> ◻ OWED, AND STATED PLAINLY: no anti-vacuity witness for `hplace` is shipped.

⚠⚠ WITHOUT ONE THE ROW COULD BE VACUOUS.  If no `(dim, env, anc)` satisfied both the block's
`requires` AND `hplace`, then `mz_qppm_spec_holds` would be a theorem about nothing and would still
typecheck, still print clean axioms, and still be reported as a closed row.

★ The witness is a placement, not a proof of the discipline: `dim = 4`, `q0 = 0`, `cb = 1`,
`phaseDen = 1`, ancilla at wire `2` — above the program band, exactly as the docstring says a caller
establishes it by CONSTRUCTION.

⚠ THIS DOES NOT DISCHARGE `hplace`, AND CANNOT.  `requires` gives `cb + 1 ≤ dim`, not `< dim`, so
no room is provably left over at arbitrary `dim`; that is the gap restated.  What this settles is
narrower and was the missing half: the hypothesis set is INHABITED, so the row is conditional rather
than empty. -/

theorem mz_hplace_is_satisfiable (de : DefEnv) (F : Nat) (aenv : ArrEnv) :
    ∃ (dim : Nat) (env : VarEnv) (anc : GExpr),
      FormalRV.QParamSpec.CorpusPrimer.mzReq.pre de F (Obligation.ctxOfEnv dim env)
      ∧ anc.eval env aenv < dim
      ∧ (GExpr.var "q0").eval env aenv ≠ anc.eval env aenv
      ∧ (GExpr.var "cb").eval env aenv ≠ anc.eval env aenv := by
  refine ⟨4, [("q0", 0), ("cb", 1), ("phaseDen", 1)], GExpr.lit 2, ?_, ?_, ?_, ?_⟩
  · have hq : Ctx.lookupVar
        { vars := [("dim", ((4:ℕ):ℂ)), ("q0", ((0:ℕ):ℂ)), ("cb", ((1:ℕ):ℂ)),
                   ("phaseDen", ((1:ℕ):ℂ))] } "q0" = ((0:ℕ):ℂ) := rfl
    have hc : Ctx.lookupVar
        { vars := [("dim", ((4:ℕ):ℂ)), ("q0", ((0:ℕ):ℂ)), ("cb", ((1:ℕ):ℂ)),
                   ("phaseDen", ((1:ℕ):ℂ))] } "cb" = ((1:ℕ):ℂ) := rfl
    have hp : Ctx.lookupVar
        { vars := [("dim", ((4:ℕ):ℂ)), ("q0", ((0:ℕ):ℂ)), ("cb", ((1:ℕ):ℂ)),
                   ("phaseDen", ((1:ℕ):ℂ))] } "phaseDen" = ((1:ℕ):ℂ) := rfl
    have hd : Ctx.lookupVar
        { vars := [("dim", ((4:ℕ):ℂ)), ("q0", ((0:ℕ):ℂ)), ("cb", ((1:ℕ):ℂ)),
                   ("phaseDen", ((1:ℕ):ℂ))] } "dim" = ((4:ℕ):ℂ) := rfl
    rw [SpecBlock.pre, FormalRV.QParamSpec.CorpusPrimer.mz_binders]
    show SProp'.holds de F _ FormalRV.QParamSpec.CorpusPrimer.mzReq.requires
    rw [PrimerMz.mz_requires_pin]
    simp only [Obligation.ctxOfEnv, List.map, SProp'.holds, CmpOp.rel, SExpr.evalF,
               hq, hc, hp, hd, toI_natCast]
    norm_num [toI]
  · norm_num [GExpr.eval]
  · norm_num [GExpr.eval]
  · norm_num [GExpr.eval]
    decide

#print axioms mz_hplace_is_satisfiable

/-- ★★★★★★ **AND THE `∀`-FORM IS FALSE — SO `mz_qppm_spec_holds` IS VACUOUS.**

⚠⚠⚠ THIS REFUTES THE COMPANION WITNESS ABOVE AS A DEFENCE OF THE ROW, AND IT REFUTES MY OWN
EARLIER FRAMING.  `mz_hplace_is_satisfiable` shows the hypothesis SET is inhabited — there is SOME
`(dim, env, anc)` meeting both `requires` and the placement facts (it picks `dim = 4`, ancilla at
wire 2).  That is a genuine fact and it is unchanged.  **But it is not the hypothesis
`mz_qppm_spec_holds` actually takes.**  That theorem's `hplace` is a `∀ dim env` statement, and a
`∀` is not rescued by one good instance: it is refuted by one bad one.

Here is the bad one.  `mzReq.binders = []`, so `pre` collapses to `requires` holding at
`ctxOfEnv dim env` (no binder quantification to satisfy).  At `dim = 2`, `q0 = 0`, `cb = 1`,
`phaseDen = 1` all four conjuncts hold —

    q0 < dim    0 < 2  ✓        cb + 1 ≤ dim   1 + 1 ≤ 2  ✓
    0 < phaseDen  0 < 1  ✓      q0 + 1 ≤ cb    0 + 1 ≤ 1  ✓

— and the program band is then EXACTLY the whole register.  `hplace` demands an `anc` with
`anc < 2`, `anc ≠ 0` and `anc ≠ 1`: there is no such wire.  This holds for EVERY `anc`, every
`aenv`, every `de` and every fuel `F`, so no choice of compilation parameters escapes it.

⇒ `mz_qppm_spec_holds`, `mz_qppm_spec_holds'` and `dj_mz_qppm_spec_holds` are theorems with a
FALSE hypothesis.  They typecheck, they print clean axioms, and they constrain nothing.  The
ledger's `mz` row is not "closed, conditional on a placement discipline" — it is EMPTY, and the
honest count for `10_DJ.qppm` is **0 of 21 closed, not 1 of 21**.

★ WHY THIS IS A DESIGN GAP AND NOT A PROOF GAP.  `PrimerMz.lean` §5 already named the cause:
`ppmSpecSat`'s precondition covers the PROGRAM parameters and not the COMPILATION parameters, and
`requires` gives `cb + 1 ≤ dim` — room for the program band and nothing else.  The fix is one of
the two that docstring lists (`ppmSpecSat` grows a compilation-parameter side condition, or the
artifact's `requires` reserves the ancilla/record band); both are changes to an obligation shared
by all 21 rows and by the ledger, not something a lemma can patch.

⚠⚠ AND IT PROPAGATES: `nparH`'s `requires` is `0 < n ∧ base + n ≤ dim` (`10_DJ.qppm:626`), which
likewise admits `dim = base + n`, leaving no room for `anc`, the parity ancilla, or the `9n` record
wires.  Copying the `mz` template to `nparH` would reproduce this vacuity exactly. -/
theorem mz_hplace_forall_is_false (de : DefEnv) (F : Nat) (aenv : ArrEnv) (anc : GExpr) :
    ¬ (∀ (dim : Nat) (env : VarEnv),
        FormalRV.QParamSpec.CorpusPrimer.mzReq.pre de F (Obligation.ctxOfEnv dim env) →
          anc.eval env aenv < dim
          ∧ (GExpr.var "q0").eval env aenv ≠ anc.eval env aenv
          ∧ (GExpr.var "cb").eval env aenv ≠ anc.eval env aenv) := by
  intro h
  have hpre : FormalRV.QParamSpec.CorpusPrimer.mzReq.pre de F
      (Obligation.ctxOfEnv 2 [("q0", 0), ("cb", 1), ("phaseDen", 1)]) := by
    have hq : Ctx.lookupVar
        { vars := [("dim", ((2:ℕ):ℂ)), ("q0", ((0:ℕ):ℂ)), ("cb", ((1:ℕ):ℂ)),
                   ("phaseDen", ((1:ℕ):ℂ))] } "q0" = ((0:ℕ):ℂ) := rfl
    have hc : Ctx.lookupVar
        { vars := [("dim", ((2:ℕ):ℂ)), ("q0", ((0:ℕ):ℂ)), ("cb", ((1:ℕ):ℂ)),
                   ("phaseDen", ((1:ℕ):ℂ))] } "cb" = ((1:ℕ):ℂ) := rfl
    have hp : Ctx.lookupVar
        { vars := [("dim", ((2:ℕ):ℂ)), ("q0", ((0:ℕ):ℂ)), ("cb", ((1:ℕ):ℂ)),
                   ("phaseDen", ((1:ℕ):ℂ))] } "phaseDen" = ((1:ℕ):ℂ) := rfl
    have hd : Ctx.lookupVar
        { vars := [("dim", ((2:ℕ):ℂ)), ("q0", ((0:ℕ):ℂ)), ("cb", ((1:ℕ):ℂ)),
                   ("phaseDen", ((1:ℕ):ℂ))] } "dim" = ((2:ℕ):ℂ) := rfl
    rw [SpecBlock.pre, FormalRV.QParamSpec.CorpusPrimer.mz_binders]
    show SProp'.holds de F _ FormalRV.QParamSpec.CorpusPrimer.mzReq.requires
    rw [PrimerMz.mz_requires_pin]
    simp only [Obligation.ctxOfEnv, List.map, SProp'.holds, CmpOp.rel, SExpr.evalF,
               hq, hc, hp, hd, toI_natCast]
    norm_num [toI]
  obtain ⟨hlt, hq0, hcb⟩ := h 2 [("q0", 0), ("cb", 1), ("phaseDen", 1)] hpre
  have e0 : (GExpr.var "q0").eval [("q0", 0), ("cb", 1), ("phaseDen", 1)] aenv = 0 := rfl
  have e1 : (GExpr.var "cb").eval [("q0", 0), ("cb", 1), ("phaseDen", 1)] aenv = 1 := rfl
  rw [e0] at hq0
  rw [e1] at hcb
  omega

#print axioms mz_hplace_forall_is_false



/-! ### §3b THE LOWERINGS FAIL -/

/-- ★★ `toCircFresh` REFUSES `rzLadder` — at every gadget environment and every inlining fuel,
because the body contains no `.call` for inlining to change. -/
theorem rzLadder_does_not_lower (genv : PPMGadgetEnv) (ab mb an : GExpr) :
    toCircFreshInlined genv 64 ab mb an rzLadderBody = none := by rfl

theorem rungCell_does_not_lower (genv : PPMGadgetEnv) (ab mb an : GExpr) :
    toCircFreshInlined genv 64 ab mb an rungCellBody = none := by rfl

/-! ### §3c THE REFUTATIONS -/

/-- ★★★★★★ **`10_DJ.qppm`'s `rzLadder` ROW IS FALSE.**  Not open: false. -/
theorem dj_rzLadder_obligation_is_false (genv : PPMGadgetEnv) (aenv : ArrEnv) (ab mb an : GExpr) :
    ¬ ppmSpecSat rzLadderSpec rzLadderSpec_defs 64 genv 64 aenv ab mb an rzLadderBody := by
  obtain ⟨dim, env, hpre⟩ := rzLadder_is_satisfiable
  refine ppmSpecSat_false_of_denote_none dim env hpre ?_
  show (toCircFreshInlined genv 64 ab mb an rzLadderBody).bind _ = none
  rw [rzLadder_does_not_lower genv ab mb an]
  rfl

/-- ★★★★★★ **AND SO IS `rungCell`'s.** -/
theorem dj_rungCell_obligation_is_false (genv : PPMGadgetEnv) (aenv : ArrEnv) (ab mb an : GExpr) :
    ¬ ppmSpecSat rungCellSpec rungCellSpec_defs 64 genv 64 aenv ab mb an rungCellBody := by
  obtain ⟨dim, env, hpre⟩ := rungCell_is_satisfiable
  refine ppmSpecSat_false_of_denote_none dim env hpre ?_
  show (toCircFreshInlined genv 64 ab mb an rungCellBody).bind _ = none
  rw [rungCell_does_not_lower genv ab mb an]
  rfl

#print axioms dj_rzLadder_obligation_is_false
#print axioms dj_rungCell_obligation_is_false

/-- ⚠⚠ **AND THE REFUTATION IS NOT ABOUT A DEGENERATE BODY.**  A gadget whose body parsed as `.nop`
would also "not lower"… no: `.nop` lowers to `skip`.  This pin says the two bodies are the real,
non-trivial ones — so the refusal is caused by the `ppmrot` and not by an empty parse. -/
theorem the_refuted_bodies_are_not_nop : rzLadderBody ≠ .nop ∧ rungCellBody ≠ .nop := by
  decide

/-! ## §3d ⚠⚠⚠ **WHAT THE REFUTATION DOES *NOT* SAY — AND THE SPEC IS NOT THE THING AT FAULT**

★★★ **`¬ ppmSpecSat` MUST NOT BE READ AS "`rzLadder`'s SPEC IS FALSE".**  The artifact's own spec
line is

    ensures {{ |0⟩ + ω(-n, 2^(j+1))·|1⟩ }}  within ||.|| <= (n·synthEps[j+1])

— an **approximate** claim.  But `SpecParse.semanticLines` **CUTS** the `within ||.|| <= e` suffix
before `parseSpecBlock` ever sees the line (`SpecParse` §1: it is an appended suffix and
`parseAssertion` requires the line to close on `}}`).  So the `SpecBlock` the obligation is built
from carries the ket **without** its error term, and `ppmSpecSat` over it demands an **exact**
triple.

⇒ **THE OBLIGATION IS STRICTLY STRONGER THAN THE TEXT IT CAME FROM.**  §3c refutes the exact
reading — which is correct and worth having — but the thing at fault is the ε-dropping transport,
not the `.qppm`.  ⚠ Editing the artifact to claim an exact triple would be making a FALSE claim in
order to turn a gate green; the artifact is right and must not be touched.

★ AND THE ε CANNOT SIMPLY BE CARRIED: `GExpr` is ℕ-valued, so the bound denotes `0`, and
`SynthError.zero_is_not_a_bound` proves `0` is not a sound bound (`nat_bound_unsound_or_trivial`
generalises it).  The repair is a REAL-valued error column, not a re-parse.

★ THE THEOREM BELOW IS THE STRUCTURAL FORM OF ALL THIS: `Assertion` has ONE field, so no block can
express an approximate claim — which is why the two refused rows are refused, and why fixing them
by editing the `.qppm` would be repairing the wrong artifact. -/

/-- ★★★★★★ **THE ERROR COLUMN EXISTS NOW, AND IT CARRIES INFORMATION.**

⚠⚠ **THIS THEOREM IS THE FLIP OF THE DEFECT.**  Until 2026-08-25 `Assertion` was a ONE-FIELD
structure and the provable statement here was the opposite —
`(a b : Assertion) (h : a.ket = b.ket) : a = b`, i.e. **there was nowhere to put an ε**, so every
`SpecBlock` asserted an EXACT claim whatever its source line said, and `ppmSpecSat` was strictly
stronger than the artifact text for every approximate unit.  `Assertion.err` (`QParamAst.lean`) is
that repair; this theorem is what makes the repair non-vacuous — two assertions can now agree on
their ket and still DIFFER.

★ STATED STRUCTURALLY RATHER THAN BY STRING SURGERY.  A `decide` over `semanticLines` cannot work:
`String.splitOn` does not reduce in the kernel (measured — the instance gets stuck at
`match withinOf "rzLadder" with | [] => isTrue`).  The structural form holds of every unit at once.

⚠ AND IT IS STILL ONLY *CARRIED*: `specTriple`'s two arms are EQUALITIES, and an approximate claim
needs a NORM on `DensityMat`, which this layer does not have.  Nothing here may be read as evidence
that an error bound was CHECKED. -/
theorem assertion_error_column_is_real :
    ∃ a b : Assertion, a.ket = b.ket ∧ a ≠ b := by
  refine ⟨{ ket := default }, { ket := default, err := some default }, rfl, ?_⟩
  intro h
  simpa using congrArg Assertion.err h

/-- ★★★★★★ **AND THE TWO REFUSED ROWS NOW CARRY THEIR BOUND.**  `SpecParse.blockOf` parses the cut
`within ||.|| <= e` into `Assertion.err`, so the block finally says what the artifact says.
⚠ This is the pin that turns "the bound is attached" from a claim about the code into a fact about
these two units. -/
theorem rzLadder_ensures_carries_its_bound :
    (rzLadderSpec.ensures.bind Assertion.err).isSome := by decide

theorem rungCell_ensures_carries_its_bound :
    (rungCellSpec.ensures.bind Assertion.err).isSome := by decide

-- ⚠ THE CONTROL (the EXACT rows carry NO bound) lives in §4, where `djProgramSpec` and
--   `groverProgramSpec` are declared — it cannot be stated here, ahead of their `qppm_spec_def`s.

/-! ### §3e ★★★ **THE REPAIR, SCOPED AND MEASURED — so the decision is a decision, not a guess**

The fix for the two refused rows is an ERROR COLUMN on `Assertion`.  Measured 2026-08-25, so that
whoever takes it starts from numbers:

| question | measured |
|---|---|
| `Assertion` construction sites | **178**, every one named-field `{ ket := … }` |
| positional `Assertion.mk` / `⟨…⟩` destructuring | **0** |
| files mentioning `Assertion` | 29 |

⇒ **STEP 1 IS BACKWARD-COMPATIBLE.**  `err : Option SExpr := none` with a DEFAULT leaves all 178
sites elaborating unchanged; `deriving` regenerates.  ⚠ It also makes
`assertion_has_no_error_term` FALSE — which is the point, and why that theorem is worth keeping as
the "before" record rather than deleting when the field lands.

⚠⚠ **BUT STEP 1 ALONE FIXES NOTHING, AND THE REST IS NOT MECHANICAL.**  Still needed:
(2) `SpecParse` must PARSE the cut bound into an `SExpr` — the surface is `(n·synthEps[j+1])`, an
array-indexed term; (3) `specTriple` needs an APPROXIMATE satisfaction notion, i.e. a norm on
`DensityMat`, which this layer does not have — the equalities in both its arms are exact;
(4) the ℕ/ℂ question: `SExpr.evalF` is ℂ-valued while `synthEps` is genuinely REAL, and
`SynthError.nat_bound_unsound_or_trivial` already proves the ℕ reading is dead.

⇒ this is a change to the SPEC LANGUAGE that all 29 files and every lane import, not a local repair.
It is scoped here and deliberately NOT started. -/

-- ⚠ AND THE ℕ ROUTE IS CLOSED TOO, so this is not a re-parse away.  `GExpr` is ℕ-valued, so a
--   transported bound denotes `0`, and `SynthError.zero_is_not_a_bound` proves `0` is not a sound
--   bound for `synthEps`; `nat_bound_unsound_or_trivial` generalises it — in ℕ the bound is either
--   unsound or trivial.  ⇒ the repair is a REAL-valued error column in `Assertion`, not a parser
--   change.  Stated as a COMMENT and not as a theorem on purpose: a `True := trivial` placeholder
--   would be a green line asserting nothing, which is the failure this file's §4 exists to name.

#print axioms assertion_error_column_is_real

/-! ## §4 ⚠⚠ THE COLUMNS `ppmSpecSat` DOES NOT REACH — as theorems, not prose

★ For the rows whose `outcomes` is `none` there is nothing owed.  Both files' `program` rows carry a
REAL Born distribution, and neither `ppmSpecSat` nor `specTriple` says anything about it.  Stated
here so a reader counting "closed rows" cannot skim past it. -/

qppm_spec_def djProgramSpec from "FormalRV/PPM/Examples/10_DJ.qppm" for "program"
qppm_spec_def groverProgramSpec from "FormalRV/PPM/Examples/20_Grover.qppm" for "program"

/-- ⚠⚠ **THE CONTROL FOR §3e — the EXACT rows carry NO bound.**  Without this, "the two refused rows
carry an error term" would be consistent with `err` being set on every block, and the correlation
with the refusal would be evidence of nothing. -/
theorem djProgram_ensures_is_exact :
    (djProgramSpec.ensures.bind Assertion.err).isNone := by decide

theorem groverProgram_ensures_is_exact :
    (groverProgramSpec.ensures.bind Assertion.err).isNone := by decide

#print axioms djProgram_ensures_is_exact

/-- ⚠ DJ's program row claims `Pr[c[0,n) = a] = 1`.  `ppmSpecSat` does not cover it. -/
theorem dj_program_outcomes_is_unproved_content : djProgramSpec.outcomes ≠ Outcomes.none :=
  fun h => Outcomes.noConfusion h

/-- ⚠ And Grover's claims `Pr[c[0,n) = s] = groverProb(n,k)` — the whole point of the algorithm, and
outside the obligation. -/
theorem grover_program_outcomes_is_unproved_content :
    groverProgramSpec.outcomes ≠ Outcomes.none :=
  fun h => Outcomes.noConfusion h

/-- ⚠⚠ **THE `resource` COLUMN IS EMPTY ON THIS RAIL BY CONSTRUCTION** — `SpecParse` §1 drops the
`.qppm` resource vocabulary (`meas`/`frame`/`magicT`/`synthEps`/`bound`), which `ResKey` does not
have.  So `specCostOK` over one of these blocks is VACUOUSLY TRUE and must never be quoted as a
resource result; the PPM resource column is `Spec.specPPMCostOK`'s job. -/
theorem dj_program_resource_is_empty : djProgramSpec.resource = [] := by rfl
theorem grover_program_resource_is_empty : groverProgramSpec.resource = [] := by rfl

end FormalRV.PPM.Proofs.DJGroverLedger
