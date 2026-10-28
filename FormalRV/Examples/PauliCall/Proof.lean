import FormalRV.QParamSpec.QParam.QParamFromProg
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpec.QParam.QParamMeaning
-- `GroverMcz` FOR `c_eval_embedU_pure`, and **NOT** `Corpus.Rail`.  `Corpus.Rail` pulls in
--   `QParamCompose`, which another session had open and broken (uncommitted) while this was
--   written — importing it would make this file hostage to someone else's half-finished edit.
--   Same reasoning `DJTransport.lean` records for not importing `FormalRV/Examples/DJ/Proof.lean`.
import FormalRV.Examples.Grover.Mcz
-- `Corpus.Rail` FOR §9d's DRIVER (`specTriple_of_range_row`) and the `valN_*` evaluators.
--   Earlier this session it was avoided because it pulls `QParamCompose`, which another session
--   had broken; that is resolved and the dependency is now safe.
import FormalRV.QParamSpec.Basis.Rail
import FormalRV.Arithmetic.Correctness
import FormalRV.Examples.PauliCond.Proof

/-!
# Source specs of `PauliCall.prog` proved: the gadget and the program

This module reads the spec rows of `FormalRV/Examples/PauliCall/PauliCall.prog` for the gadget `loadConst`
(`loadConstReq`) and for the program that calls it (`callProgReq`), pins their binders, `assumes` and `ensures`
against the parse by `rfl`, and proves both source triples, `loadConst_correct` and `callProg_correct`, through
`constLoad_row` of `FormalRV.Examples.PauliCond.Proof`, since the gadget body is the `PauliCond` circuit.
`cp_requires` pins the program's precondition and `callProg_pre_is_satisfiable` exhibits a witness.
`FormalRV.Examples.PauliCall.PPMSpecSat` uses the program triple to discharge the `.qppm` obligation.

In the pinned `Assertion` literals `⟨ket, none, []⟩`, `none` is the `err` field (no `within` bound, so
the claim is exact) and `[]` is the list of classical conjuncts (no record is named).
-/

namespace FormalRV.Examples.PauliCall

-- `constLoad_row` IS PauliCond'S.  `PauliCall`'s `loadConst` gadget loads the same
--   constant the conditional program does, so the row that proves one proves the other;
--   it is IMPORTED rather than restated, and this `open` is what makes the citation work.
open FormalRV.Examples.PauliCond (constLoad_row)

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
-- `c_eval` lives in `Framework.BaseCom`; §5's `show` names it explicitly to expose
--   `c_eval (useq a b) = c_eval b ∘ c_eval a`, which is the whole content of the sequence step.
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParamSpec.BasisRail


qparmspec_defs callDefs from "FormalRV/Examples/PauliCall/PauliCall.prog"

qparmspec_def loadConstReq from "FormalRV/Examples/PauliCall/PauliCall.prog" for "loadConst"

qparmspec_def callProgReq from "FormalRV/Examples/PauliCall/PauliCall.prog" for "program"


-- `call_bit_lookup` / `call_xorN_lookup` DELETED: with the `⊕` spelling nothing resolves a
--   `define` any more, so both had zero consumers.  Deleted by consumer count, per the repo rule;
--   they are in git if the `xorN` route is ever revived.

/-! ### the gadget row -/

theorem lc_binders : loadConstReq.binders = [("v", some ((SExpr.lit 2).pow (.var "w")))] := rfl


theorem lc_assumes :
    loadConstReq.assumes
      = some ⟨.w (.ketE (SExpr.var "v") (Band.range Space.q (SExpr.lit 0) (SExpr.var "w"))), none, []⟩ := rfl


theorem lc_ensures :
    loadConstReq.ensures
      = some ⟨.w (.ketE ((SExpr.var "v").xor (SExpr.var "k"))
                        (Band.range Space.q (SExpr.lit 0) (SExpr.var "w"))), none, []⟩ := rfl

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Arithmetic Matrix in

theorem loadConst_correct (F : Nat) (c : Ctx) (dim W K : Nat)
    (hWc : c.lookupVar "w" = (W : ℂ)) (hKc : c.lookupVar "k" = (K : ℂ))
    (hdim : W ≤ dim) :
    specTriple loadConstReq callDefs F c dim
      ((List.range W).foldl
        (fun acc i => Com.useq acc
          (if Nat.testBit K i then Com.embedU (BaseUCom.X i) else Com.cskip)) Com.cskip) :=
  -- CITES THE CONTRACT.  Nothing about what a constant-load MEANS is re-derived here;
  --   only this block's own two value facts are supplied.
  constLoad_row _ callDefs F c dim W K "v" "w" "k"
    lc_binders lc_assumes lc_ensures
    (fun j => valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hWc))
    (fun j => valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hKc)) hdim

/-! ### the program row — same circuit, the file's own outer names -/

theorem cp_binders : callProgReq.binders = [("v", some ((SExpr.lit 2).pow (.var "n")))] := rfl


theorem cp_assumes :
    callProgReq.assumes
      = some ⟨.w (.ketE (SExpr.var "v") (Band.range Space.q (SExpr.lit 0) (SExpr.var "n"))), none, []⟩ := rfl


theorem cp_ensures :
    callProgReq.ensures
      = some ⟨.w (.ketE ((SExpr.var "v").xor (SExpr.var "cst"))
                        (Band.range Space.q (SExpr.lit 0) (SExpr.var "n"))), none, []⟩ := rfl

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Arithmetic Matrix in

theorem callProg_correct (F : Nat) (c : Ctx) (dim N CST : Nat)
    (hNc : c.lookupVar "n" = (N : ℂ)) (hCc : c.lookupVar "cst" = (CST : ℂ))
    (hdim : N ≤ dim) :
    specTriple callProgReq callDefs F c dim
      ((List.range N).foldl
        (fun acc i => Com.useq acc
          (if Nat.testBit CST i then Com.embedU (BaseUCom.X i) else Com.cskip)) Com.cskip) :=
  -- CITES THE CONTRACT.  Nothing about what a constant-load MEANS is re-derived here;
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

/-- **ANTI-VACUITY FOR RUNG 5 — and it must be witnessed at the CALLER's names.**  The same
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
