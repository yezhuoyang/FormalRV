import FormalRV.Examples.Primer.Proof
import FormalRV.Examples.Primer.ArtifactIsTheCompilation
import FormalRV.QParamPPM.Synthesis
import FormalRV.QParamSpecPPM.ApproximateSpec
import FormalRV.QParamSpecPPM.ApproximateObligation
import FormalRV.QParamSpecPPM.FoldInduction
import FormalRV.Examples.Primer.RzDropApproximation

/-!
# The parsed `rzLadder` approximation obligation

The program, PPM body, and both specifications come from the existing Primer files. The
only policy choice is the already documented truncation policy: realize an opaque rotation
by `nop`. The loop and its parameters stay in the PPM syntax. Its error is charged to the
existing `within` expression, interpreted on density matrices with input-norm scaling.
-/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace FormalRV.Examples.Primer.RzLadderApproximation

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.CorpusPrimer
open FormalRV.QParamSpecPPM.ApproximateSpec
open FormalRV.QParamSpecPPM.DJTransport
open FormalRV.Examples.Primer.ArtifactIsTheCompilation (primerQppm)
open scoped Matrix.Norms.L2Operator

qppm_spec_def targetSpec from "FormalRV/Examples/Primer/01_primer.qppm" for "rzLadder"

/-- The body is read from the source library, not from its empty top-level program. -/
def sourceBody : Circ :=
  ((primerGadgets.find? (·.name == "rzLadder")).map GadgetDef.body).getD .skip

/-- The target body is read from the very file containing `targetSpec`. -/
def targetBody : QParamPPMAST :=
  ((primerQppm.gadgets.find? (·.name == "rzLadder")).map PPMGadget.body).getD .nop

theorem source_body_pin : sourceBody =
    .forRange "i" (.lit 0) (.var "n") (.Rz (.var "q0") (.var "j")) := rfl

theorem target_body_pin : targetBody =
    .forRange "i" (.lit 0) (.var "n")
      (.ppmRot true [⟨.var "q0", .z, .q⟩] (.add (.var "j") (.lit 1))
        (.idx "tSynth" (.add (.var "j") (.lit 1)))
        (.lit 0) (.idx "synthAnc" (.add (.var "j") (.lit 1)))
        (.lit 0) (.idx "synthBits" (.add (.var "j") (.lit 1)))) := rfl

/-- This equality checks the real compiler on the symbolic gadget, at no parameter instance. -/
theorem artifact_is_compilation : (compilePPM sourceBody).map railNorm = some targetBody := by
  decide

/-- The existing source proof's definitions and the target file's definitions agree. -/
theorem definitions_preserved : primerDefs = targetSpec_defs := rfl

/-- Only the error and resource annotations differ; the mathematical clauses are preserved. -/
theorem clauses_preserved : SameClauses rzLadderReq targetSpec := by
  constructor <;> rfl

/-- The tolerance is exactly the expression visible in the target file. -/
theorem error_pin : targetSpec.ensures.map Assertion.err =
    some (some (.mul (.var "n") (.idx "synthEps" (.add (.var "j") (.lit 1))))) := rfl

/-- Truncation acts only at the opaque leaf. The original loop, binder, and bounds remain. -/
theorem resolved_body_pin : Synthesis.resolve Synthesis.truncate targetBody =
    some (.forRange "i" (.lit 0) (.var "n") .nop) := rfl

/-- The fixed reusable data wire and the two symbolic loop parameters. -/
def runEnv (q n j : Nat) : VarEnv := [("q0", q), ("n", n), ("j", j)]

/-- The empty implementation still has the source's parametric loop in its lowered syntax. -/
theorem resolved_circ_pin (ab mb ma : GExpr) :
    toCircFreshInlined [] 0 ab mb ma (.forRange "i" (.lit 0) (.var "n") .nop) =
      some (.forRange "i" (.lit 0) (.var "n") .skip) := rfl

noncomputable def skipLoop (dim n : Nat) : BaseCom dim :=
  (List.range n).foldl (fun acc _ ↦ Com.useq acc Com.cskip) Com.cskip

theorem target_denote_pin (dim q n j : Nat) (ab mb ma : GExpr) :
    Synthesis.denote Synthesis.truncate [] 0 [] dim ab mb ma (runEnv q n j) targetBody =
      some (skipLoop dim n) := by
  unfold Synthesis.denote
  rw [resolved_body_pin]
  change (toCircFreshInlined [] 0 ab mb ma
    (.forRange "i" (.lit 0) (.var "n") .nop)).bind
      (fun c ↦ c.toBaseCom [] dim (runEnv q n j) 0) = _
  rw [resolved_circ_pin]
  simpa [Circ.toBaseCom, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, runEnv, skipLoop] using
    FormalRV.QParamSpecPPM.FoldInduction.foldl_option_some
      (fun _ ↦ (Com.cskip : BaseCom dim)) (List.range n) Com.cskip

theorem skipLoop_eval (dim n : Nat) (ρ : DensityMat dim) :
    c_eval (skipLoop dim n) ρ = ρ := by
  have h : ∀ (l : List Nat) (C : BaseCom dim),
      c_eval (l.foldl (fun acc _ ↦ Com.useq acc Com.cskip) C) ρ = c_eval C ρ := by
    intro l
    induction l with
    | nil => intro C; rfl
    | cons a l ih => intro C; exact ih (Com.useq C Com.cskip)
  exact h (List.range n) Com.cskip

theorem source_denote_pin (dim q n j : Nat) :
    sourceBody.toBaseCom [] dim (runEnv q n j) 0 =
      some (FormalRV.QParam.ExB.rzChainCom dim q
        (fun _ ↦ -(Real.pi / (2 : ℝ) ^ j)) n) := by
  rw [source_body_pin]
  simp only [Circ.toBaseCom]
  simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, runEnv, List.find?_cons]
  simp only [show ("i" == "j") = false from by decide,
    show ("q0" == "j") = false from by decide,
    show ("n" == "j") = false from by decide,
    show ("i" == "q0") = false from by decide,
    show ("q0" == "n") = false from by decide,
    beq_self_eq_true, Option.map_some, Option.getD_some, Nat.sub_zero, Nat.zero_add]
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      rfl

/-- The request exponent is one greater than the source phase exponent. The factor two is
the proved conversion from unitary error to density-channel error, not an implicit convention. -/
noncomputable def channelEps (k : Nat) : ℝ :=
  2 * |-(Real.pi / (2 : ℝ) ^ (k - 1))|

/-- Array-valued tolerances are supplied explicitly to the existing specification interpreter. -/
noncomputable def specCtx (dim q n j : Nat) : Ctx :=
  { FormalRV.QParamSpecPPM.Obligation.ctxOfEnv dim (runEnv q n j) with
    arrs := [("synthEps", fun k ↦ (channelEps k : ℂ))] }

/-- Specification parameters are exactly the execution parameters, with the explicit error
array added. In particular, the two interpreters cannot silently use different `n` or `j`. -/
theorem context_pin (dim q n j : Nat) :
    specCtx dim q n j =
      { FormalRV.QParamSpecPPM.Obligation.ctxOfEnv dim (runEnv q n j) with
        arrs := [("synthEps", fun k ↦ (channelEps k : ℂ))] } := rfl

def targetPre : Assertion := targetSpec.assumes.getD default
def targetPost : Assertion := targetSpec.ensures.getD default

theorem target_pre_pin : targetSpec.assumes = some targetPre := rfl
theorem target_post_pin : targetSpec.ensures = some targetPost := rfl
theorem target_binders_pin : targetSpec.binders = [] := rfl
theorem target_post_error_pin : targetPost.err =
    some (.mul (.var "n") (.idx "synthEps" (.add (.var "j") (.lit 1)))) := rfl

theorem parsed_error_value (dim q n j fuel : Nat) :
    errorValue targetSpec_defs fuel (specCtx dim q n j) targetPost =
      (n : ℝ) * (2 * |-(Real.pi / (2 : ℝ) ^ j)|) := by
  simp [errorValue, target_post_error_pin, SExpr.evalF, specCtx, Ctx.lookupVar,
    FormalRV.QParamSpecPPM.Obligation.ctxOfEnv, runEnv,
    Ctx.lookupArr, toN, toI, channelEps]

theorem parsed_error_wellFormed (dim q n j fuel : Nat) :
    errorWellFormed targetSpec_defs fuel (specCtx dim q n j) targetPost := by
  refine ⟨?_, ?_, ?_⟩
  · simp [errorArraysBound, target_post_error_pin, errorArrayNames, specCtx]
  · constructor
    · simp [errorInputsSupplied, target_post_error_pin, FormalRV.QParamSpecPPM.ErrorInputs.Supplied,
        FormalRV.QParamSpecPPM.ErrorInputs.check, specCtx,
        FormalRV.QParamSpecPPM.Obligation.ctxOfEnv, runEnv]
    · simp [target_post_error_pin, SExpr.evalF, specCtx, Ctx.lookupVar, Ctx.lookupArr,
        FormalRV.QParamSpecPPM.Obligation.ctxOfEnv, runEnv]
  · rw [parsed_error_value]
    positivity

/-- Reuse the already proved source row, including its nontrivial relative phase. -/
theorem source_spec (dim q n j fuel : Nat) (hq : q < dim) :
    specTriple rzLadderReq targetSpec_defs fuel (specCtx dim q n j) dim
      (FormalRV.QParam.ExB.rzChainCom dim q
        (fun _ ↦ -(Real.pi / (2 : ℝ) ^ j)) n) := by
  rw [← definitions_preserved]
  apply rzLadder_correct fuel (specCtx dim q n j) dim q n j hq (by omega) <;>
    simp [SExpr.evalF, specCtx, Ctx.lookupVar, FormalRV.QParamSpecPPM.Obligation.ctxOfEnv,
      runEnv]

/-- The actual local synthesis proof, composed over arbitrary `n`, discharges the target
file's bound. This does not take the desired final error estimate as a hypothesis. -/
theorem target_spec (dim q n j fuel : Nat) (hq : q < dim) :
    approxSpecTriple targetSpec targetSpec_defs fuel (specCtx dim q n j) dim (skipLoop dim n) := by
  apply approxSpecTriple_of_source_error clauses_preserved targetSpec_defs fuel
    (specCtx dim q n j) dim (skipLoop dim n) _ (source_spec dim q n j fuel hq)
  unfold sourceError
  rw [target_binders_pin]
  change errorWellFormed targetSpec_defs fuel (specCtx dim q n j) targetPost ∧
    ‖c_eval (skipLoop dim n) (inputDensity targetSpec_defs fuel (specCtx dim q n j) dim targetPre) -
        c_eval (FormalRV.QParam.ExB.rzChainCom dim q
          (fun _ ↦ -(Real.pi / (2 : ℝ) ^ j)) n)
          (inputDensity targetSpec_defs fuel (specCtx dim q n j) dim targetPre)‖ ≤
      errorValue targetSpec_defs fuel (specCtx dim q n j) targetPost *
        ‖inputDensity targetSpec_defs fuel (specCtx dim q n j) dim targetPre‖
  refine ⟨parsed_error_wellFormed dim q n j fuel, ?_⟩
  rw [parsed_error_value, skipLoop_eval]
  exact RzDropApproximation.dropRz_loop_at dim q hq (-(Real.pi / (2 : ℝ) ^ j)) n _
    (FormalRV.QParamSpecPPM.Junk.cleanOn_nil _)

/-- The two successful interpretations and the parsed target quantum obligation, together.
The source proof is reused; the compilation estimate is proved from the local rotation bound. -/
theorem compilation_correct (dim q n j fuel : Nat) (hq : q < dim) (ab mb ma : GExpr) :
    ∃ Cs Cp : BaseCom dim,
      sourceBody.toBaseCom [] dim (runEnv q n j) 0 = some Cs ∧
      Synthesis.denote Synthesis.truncate [] 0 [] dim ab mb ma (runEnv q n j) targetBody = some Cp ∧
      specTriple rzLadderReq targetSpec_defs fuel (specCtx dim q n j) dim Cs ∧
      approxSpecTriple targetSpec targetSpec_defs fuel (specCtx dim q n j) dim Cp :=
  ⟨_, _, source_denote_pin dim q n j, target_denote_pin dim q n j ab mb ma,
    source_spec dim q n j fuel hq, target_spec dim q n j fuel hq⟩

/-- The reusable obligation also checks that program parameters are supplied and interpreted
consistently. No auxiliary placement expression is read by the empty implementation. -/
theorem context_correct (dim q n j : Nat) :
    FormalRV.QParamSpecPPM.ApproximateObligation.ContextFor
      dim (runEnv q n j) [] (specCtx dim q n j) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro name hn
    have hne : name ≠ "dim" := by
      simp only [runEnv, List.map, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl <;> decide
    change (FormalRV.QParamSpecPPM.Obligation.ctxOfEnv dim (runEnv q n j)).lookupVar name = _
    exact FormalRV.QParamSpecPPM.Obligation.ctxOfEnv_lookupVar dim (runEnv q n j) [] name hne.symm
  · simp

theorem program_inputs (q n j : Nat) (ab mb ma : GExpr) :
    FormalRV.QParamSpecPPM.ApproximateObligation.policyProgramInputsBound
      Synthesis.truncate (runEnv q n j) [] sourceBody [] 0 ab mb ma targetBody := by
  constructor
  · rfl
  · intro gs body hgs hbody C hC
    have hg : gs = [] := Option.some.inj hgs.symm
    subst gs
    rw [resolved_body_pin] at hbody
    cases hbody
    rw [resolved_circ_pin] at hC
    cases hC
    rfl

/-- A compiler-output equation together with the reusable, context-checked compilation
obligation. All error and source-state reasoning is discharged above, for arbitrary parameters. -/
theorem certified_compilation (dim q n j fuel : Nat) (hq : q < dim) (ab mb ma : GExpr) :
    (compilePPM sourceBody).map railNorm = some targetBody ∧
      FormalRV.QParamSpecPPM.ApproximateObligation.approxCompilationWithPolicyAt
        rzLadderReq targetSpec targetSpec_defs fuel Synthesis.truncate [] sourceBody [] 0
        ab mb ma targetBody dim (runEnv q n j) (specCtx dim q n j) :=
  ⟨artifact_is_compilation, context_correct dim q n j, clauses_preserved,
    program_inputs q n j ab mb ma, fun _ ↦ compilation_correct dim q n j fuel hq ab mb ma⟩

/-- The target's parsed precondition has a genuine positive-length, approximate-rotation
instance. This witness uses `j = 3`, as required by the same `.qppm` block. -/
theorem pre_is_satisfiable (fuel : Nat) :
    targetSpec.pre targetSpec_defs fuel (specCtx 1 0 1 3) := by
  change SProp'.holds targetSpec_defs fuel (specCtx 1 0 1 3)
    (.and (.cmp .lt (.var "q0") (.var "dim")) (.cmp .le (.lit 3) (.var "j")))
  norm_num [SProp'.holds, CmpOp.rel,
    SExpr.evalF, specCtx, Ctx.lookupVar, toI, List.find?_cons,
    FormalRV.QParamSpecPPM.Obligation.ctxOfEnv, runEnv,
    show ("dim" == "q0") = false from by decide,
    show ("dim" == "j") = false from by decide,
    show ("q0" == "j") = false from by decide,
    show ("n" == "j") = false from by decide]

theorem witness_budget_positive (fuel : Nat) :
    0 < errorValue targetSpec_defs fuel (specCtx 1 0 1 3) targetPost := by
  rw [parsed_error_value]
  simp only [Nat.cast_one, one_mul, abs_neg]
  positivity

#verify_clean artifact_is_compilation
#verify_clean source_denote_pin
#verify_clean target_denote_pin
#verify_clean compilation_correct
#verify_clean certified_compilation
#verify_clean pre_is_satisfiable
#verify_clean witness_budget_positive

end FormalRV.Examples.Primer.RzLadderApproximation
