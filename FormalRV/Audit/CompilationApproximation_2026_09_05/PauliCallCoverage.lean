import FormalRV.QParamSpecPPM.ProductionConditions
import FormalRV.QParamSpecPPM.ProductionSavedFrontend
import FormalRV.QParamSpecPPM.ProductionReflection
import FormalRV.QParamSpecPPM.LegacyOperationResources
import FormalRV.QParamSpecPPM.ResourceInputScope
import FormalRV.QParamSpecPPM.ResourceFunctionCalls

/-! The whole saved Pauli-call program, including its real source and gadget environment.
The producer follows the retained call and proves every loop/branch/frame boundary.
The saved legacy operation row is checked on the same actual scoped body. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.PauliCallCoverage

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ProductionDraft (Context)
open FormalRV.QParamSpecPPM.ProductionSavedFrontend
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpecPPM.LegacyOperationResources

prog_def source from "FormalRV/Examples/PauliCall/PauliCall.prog"
prog_env sourceGs from "FormalRV/Examples/PauliCall/PauliCall.prog"
qppm_operation_contract_def saved from "FormalRV/Examples/PauliCall/PauliCall.qppm"
  for "program"

def compilerGs : PPMGadgetEnv := sourceGs.filterMap fun g ↦
  (Circ.toQParamPPMAST g.body).map (fun body ↦ ⟨g.name, g.params, body⟩)

def context (dim D : Nat) : Context :=
  ⟨sourceGs, compilerGs, saved.file.gadgets, Synthesis.truncate, 64, [],
    dim, D, D, .lit D, .lit D, .lit D⟩

def parameters (n cst : Nat) : VarEnv := [("n", n), ("cst", cst)]

noncomputable def generated (dim D : Nat) :
    Generated (context dim D) 4 source saved.file.gadgets saved.body :=
  (build (context dim D) 4 source saved.file.gadgets saved.body).get (by rfl)

theorem conditions (dim D n cst : Nat) (hn : n ≤ D) (hfit : D < dim) :
    (generated dim D).draft.conditions (parameters n cst) := by
  qppm_reduce_conditions
  repeat' first | apply And.intro | intro
  all_goals first
    | rfl
    | (solve | simp [parameters, context, FormalRV.Symbolic.NExpr.subst, nexpr_eval] at * <;> omega)
    | (rename_i k hk
       simp [parameters, context, FormalRV.Symbolic.NExpr.subst, nexpr_eval] at hk
       qppm_decide_true
       change (0 + (0+k)).succ ≤ D
       omega)

theorem intervals (dim D n cst : Nat) :
    (generated dim D).draft.lo (parameters n cst) = D ∧
      (generated dim D).draft.hi (parameters n cst) = D := by
  change D = D ∧ D + 0 * (n-0) = D
  simp

theorem compiler_correct (dim D n cst : Nat) (hn : n ≤ D) (hfit : D < dim) :
    ∃ S actual : BaseCom dim,
      PendingCompiler.SourceAt sourceGs 4 [] dim (parameters n cst) 0 source S ∧
      ScopedInterpretation.denote Synthesis.truncate saved.file.gadgets 64 [] dim
        (.lit D) (.lit D) (.lit D) (parameters n cst) saved.body = some actual ∧
      ∃ J : DensityMat dim → DensityMat dim,
        Junk.ApproxLowersUpToJunkOn (RegionComposition.pool D D D) actual S J 0 := by
  simpa only [(intervals dim D n cst).1, (intervals dim D n cst).2,
    (generated dim D).draft.error_zero rfl] using
    ((generated dim D).correct (parameters n cst) (conditions dim D n cst hn hfit)).2

def scopedBody : QParamPPMAST :=
  ((ScopedCalls.inlineCallsScoped saved.file.gadgets 64 saved.body).get (by rfl)).1

theorem scoped_pin (dim D : Nat) : (generated dim D).target.out = scopedBody := rfl

theorem reserved_counts (n cst : Nat) :
    ResourceUsage.reserved (parameters n cst) [] scopedBody = ⟨0, n, 0⟩ := by
  rw [ReservedCostFold.reserved_eq]
  qppm_reduce_resource_syntax
  simp [ReservedCostFold.fold, ResourceUsage.Cost.add, parameters, nexpr_eval]

theorem saved_resource_row (fuel dim n cst : Nat) :
    CountsAt saved.resource saved.defs fuel (Obligation.ctxOfEnv dim (parameters n cst))
      scopedBody (parameters n cst) [] ∧
    ErrorAt saved.resource saved.defs fuel (Obligation.ctxOfEnv dim (parameters n cst)) 0 := by
  refine ⟨⟨by rfl, ⟨0, n, 0⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [saved, evalF_lit_any, Nat.cast_zero]
  · simp [saved, evalF_var_any, Obligation.ctxOfEnv, parameters, Ctx.lookupVar]
  · simp only [saved, evalF_lit_any, Nat.cast_zero]
  · change (ResourceUsage.reserved (parameters n cst) [] scopedBody).LE ⟨0, n, 0⟩
    rw [reserved_counts]
    exact ResourceUsage.Cost.le_refl _
  · simp [ErrorAt, saved, evalF_lit_any]

#verify_clean conditions
#verify_clean intervals
#verify_clean compiler_correct
#verify_clean scoped_pin
#verify_clean reserved_counts
#verify_clean saved_resource_row

end FormalRV.Audit.CompilationApproximation_2026_09_05.PauliCallCoverage
