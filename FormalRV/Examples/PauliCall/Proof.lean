/-
  FormalRV.Examples.Pauli.Proof
  ──────────────────────────────────────
  **THE `Corpus/Small/` LANE'S `.prog` SPECS, PROVED — the `hSrc` the meta theorem assumes.**

  ★ **RESTORED HERE 2026-08-26.**  This is where the file was born.  On 2026-08-24 another session
  moved it to `FormalRV/PPM/Proofs/SmallProgSpecs.lean` — in a commit whose subject was about
  GE2021 and mentioned neither file — and `survey_basis_rows.py`'s own docstring records the cost:
  its six `_correct` theorems went UNSCANNED (`TOTAL proved 57 -> 51`, `basis 35/35 -> 34/35`) and
  the script still exited 0.  It binds all five of `Corpus/Small/90_Pauli.prog`, `91_PauliSeq`,
  `92_PauliLoop`, `93_PauliCond` and `94_PauliCall`, its namespace never stopped being
  `FormalRV.QParamSpec.Basis.Small`, and it imports NOTHING from PPM.

  ⚠⚠ **AND WHILE IT WAS DISPLACED IT SILENTLY STOPPED COMPILING.**  `1a71a7de` added
  `err : Option SExpr := none` to `Assertion`; this file has FOURTEEN positional `⟨…⟩` Assertion
  literals, every one of which then had too few fields.  That commit's own census reported
  *"zero positional `Assertion.mk`"* — a grep cannot see a TYPE-DIRECTED `⟨…⟩`, and no aggregator
  imports this file, so nothing ever went red.  The `, none` on each is the repair; the `rfl`s
  still hold, which is the proof that `none` (an EXACT claim) is the right reading for these five
  blocks.  ⇒ **A LANE IS WHATEVER BINDS IT, NOT WHATEVER DIRECTORY IT SITS IN** — and a file no
  aggregator builds can be false for days without a red signal.

  ★★★★ WHY THIS FILE EXISTS.  `CompilerCorrect.ppmSpecSat_of_resourceLocal` takes the `.prog` triple
  as a HYPOTHESIS, on the owner's framing that *"you can directly assume the `.prog`'s specs are
  already proven"*.  For the small ladder that assumption is not needed and should not be made: the
  program is one `X`, so the source triple can simply be PROVED, and then the `.qppm` obligation
  rests on nothing at all.

  ⇒ with this, `90_Pauli` has every link discharged:

  | link | where |
  |---|---|
  | the artifact IS the compilation | `SmallPauli.pauli_artifact_is_the_compilation` |
  | the compiled channel IS the source channel | `SmallPauli.pauli_channels_agree` |
  | **the source triple** | **here** |
  | ⇒ the `.qppm` obligation | `SmallPauli.pauli_qppm_spec_holds` |

  ⚠ THE PROOF IS `Corpus/Primer/Proof.lean`'s `probe_correct`, ARM FOR ARM, with `CNOT` replaced by
  `X` and one binder instead of two.  That is deliberate: a second idiom for the same obligation is
  the duplication this repo forbids, and reusing the shipped one is also the evidence that the
  small ladder is on the SAME rail as the corpus rather than beside it.
-/
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpec.QParamMeaning
-- ⚠ `GroverMcz` FOR `c_eval_embedU_pure`, and **NOT** `Corpus.Rail`.  `Corpus.Rail` pulls in
--   `QParamCompose`, which another session had open and broken (uncommitted) while this was
--   written — importing it would make this file hostage to someone else's half-finished edit.
--   Same reasoning `DJTransport.lean` records for not importing `Corpus/DJ/Proof.lean`.
import FormalRV.Examples.Grover.Mcz
-- ★ `Corpus.Rail` FOR §9d's DRIVER (`specTriple_of_range_row`) and the `valN_*` evaluators.
--   ⚠ Earlier this session it was avoided because it pulls `QParamCompose`, which another session
--   had broken; that is resolved and the dependency is now safe.
import FormalRV.QParamSpec.Basis.Rail
import FormalRV.Arithmetic.Correctness
import FormalRV.Examples.PauliCond.Proof

namespace FormalRV.Examples.PauliCall

-- ★ `constLoad_row` IS PauliCond'S.  `94_PauliCall`'s `loadConst` gadget loads the same
--   constant the conditional program does, so the row that proves one proves the other;
--   it is IMPORTED rather than restated, and this `open` is what makes the citation work.
open FormalRV.Examples.PauliCond (constLoad_row)

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
-- ⚠ `c_eval` lives in `Framework.BaseCom`; §5's `show` names it explicitly to expose
--   `c_eval (useq a b) = c_eval b ∘ c_eval a`, which is the whole content of the sequence step.
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParamSpec.BasisRail


qparmspec_defs callDefs from "FormalRV/Examples/PauliCall/94_PauliCall.prog"

qparmspec_def loadConstReq from "FormalRV/Examples/PauliCall/94_PauliCall.prog" for "loadConst"

qparmspec_def callProgReq from "FormalRV/Examples/PauliCall/94_PauliCall.prog" for "program"


-- ⚠ `call_bit_lookup` / `call_xorN_lookup` DELETED: with the `⊕` spelling nothing resolves a
--   `define` any more, so both had zero consumers.  Deleted by consumer count, per the repo rule;
--   they are in git if the `xorN` route is ever revived.

/-! ### the GADGET row -/

theorem lc_binders : loadConstReq.binders = [("v", some ((SExpr.lit 2).pow (.var "w")))] := rfl


theorem lc_assumes :
    loadConstReq.assumes
      = some ⟨.w (.ketE (SExpr.var "v") (Band.range Space.q (SExpr.lit 0) (SExpr.var "w"))), none, []⟩ := rfl


theorem lc_ensures :
    loadConstReq.ensures
      = some ⟨.w (.ketE ((SExpr.var "v").xor (SExpr.var "k"))
                        (Band.range Space.q (SExpr.lit 0) (SExpr.var "w"))), none, []⟩ := rfl

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.BQAlgo Matrix in

theorem loadConst_correct (F : Nat) (c : Ctx) (dim W K : Nat)
    (hWc : c.lookupVar "w" = (W : ℂ)) (hKc : c.lookupVar "k" = (K : ℂ))
    (hdim : W ≤ dim) :
    specTriple loadConstReq callDefs F c dim
      ((List.range W).foldl
        (fun acc i => Com.useq acc
          (if Nat.testBit K i then Com.embedU (BaseUCom.X i) else Com.cskip)) Com.cskip) :=
  -- ★ CITES THE CONTRACT.  Nothing about what a constant-load MEANS is re-derived here;
  --   only this block's own two value facts are supplied.
  constLoad_row _ callDefs F c dim W K "v" "w" "k"
    lc_binders lc_assumes lc_ensures
    (fun j => valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hWc))
    (fun j => valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hKc)) hdim

/-! ### the PROGRAM row — same circuit, the file's own outer names -/

theorem cp_binders : callProgReq.binders = [("v", some ((SExpr.lit 2).pow (.var "n")))] := rfl


theorem cp_assumes :
    callProgReq.assumes
      = some ⟨.w (.ketE (SExpr.var "v") (Band.range Space.q (SExpr.lit 0) (SExpr.var "n"))), none, []⟩ := rfl


theorem cp_ensures :
    callProgReq.ensures
      = some ⟨.w (.ketE ((SExpr.var "v").xor (SExpr.var "cst"))
                        (Band.range Space.q (SExpr.lit 0) (SExpr.var "n"))), none, []⟩ := rfl

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.BQAlgo Matrix in

theorem callProg_correct (F : Nat) (c : Ctx) (dim N CST : Nat)
    (hNc : c.lookupVar "n" = (N : ℂ)) (hCc : c.lookupVar "cst" = (CST : ℂ))
    (hdim : N ≤ dim) :
    specTriple callProgReq callDefs F c dim
      ((List.range N).foldl
        (fun acc i => Com.useq acc
          (if Nat.testBit CST i then Com.embedU (BaseUCom.X i) else Com.cskip)) Com.cskip) :=
  -- ★ CITES THE CONTRACT.  Nothing about what a constant-load MEANS is re-derived here;
  --   only this block's own two value facts are supplied.
  constLoad_row _ callDefs F c dim N CST "v" "n" "cst"
    cp_binders cp_assumes cp_ensures
    (fun j => valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hNc))
    (fun j => valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hCc)) hdim


theorem cp_requires :
    callProgReq.requires
      = SProp'.and (.cmp .lt (.lit 0) (.var "n"))
          (SProp'.and (.cmp .le (.var "n") (.var "dim"))
            (.cmp .lt (.var "cst") ((SExpr.lit 2).pow (.var "n")))) := rfl

/-- ⚠⚠ **ANTI-VACUITY FOR RUNG 5 — and it must be witnessed at the CALLER's names.**  The same
`n = 2, cst = 2` point as rung 4 (bit 0 clear, bit 1 set, so BOTH arms of the callee's conditional
fire).  Without this, `call_qppm_spec_holds` could be green on an unsatisfiable `requires` and say
nothing — exactly the pattern `unsatisfiable-hypothesis-passes-every-gate` records. -/

theorem callProg_pre_is_satisfiable (de : DefEnv) (fuel : Nat) :
    callProgReq.pre de fuel
      { vars := ("dim", ((2 : ℕ) : ℂ)) :: [("n", ((2 : ℕ) : ℂ)), ("cst", ((2 : ℕ) : ℂ))] } := by
  unfold SpecBlock.pre
  rw [cp_binders]
  intro jv hjv
  show SProp'.holds de fuel _ callProgReq.requires
  rw [cp_requires]
  simp [SProp'.holds, SExpr.evalF, Ctx.withVar, Ctx.lookupVar, toI, toN]
  norm_num



#print axioms callProg_correct
#print axioms callProg_pre_is_satisfiable
#print axioms loadConst_correct

end FormalRV.Examples.PauliCall
