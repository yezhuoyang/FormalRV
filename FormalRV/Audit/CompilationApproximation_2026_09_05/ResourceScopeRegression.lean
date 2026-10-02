import FormalRV.QParamSpecPPM.ResourceInputScope

/-! Variable-boundary regressions: array-valued trip counts, nested binder shadowing,
descending traversal, and real specification errors in the same context. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ResourceScopeRegression

open FormalRV.QParamPPM FormalRV.QParamSpecPPM FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang (GExpr VarEnv ArrEnv)
open ResourceExpressions

def program : QParamPPMAST :=
  .forRangeH "j" (.var "j") (.add (.var "j") (.lit 1))
    (.forRangeDown "j" (.idx "lengths" (.var "j")) (.meas (.lit 0) (.var "j")))

def parameters (j : Nat) : VarEnv := [("j", j)]
def arrays : ArrEnv := [("lengths", fun k ↦ k+1)]

noncomputable def context (j : Nat) : Ctx :=
  { vars := (Obligation.ctxOfEnv 128 (parameters j)).vars,
    arrs := [("lengths", fun k ↦ ((k+1 : Nat) : ℂ)), ("synthEps", fun _ ↦ (1 : ℂ)/64)] }

def counts : Counts := ((derive [] none program).toOption).get (by rfl)

theorem generated_counts : derive [] none program = .ok counts := rfl

theorem source_context (j : Nat) : ApproximateObligation.ContextFor 128
    (parameters j) arrays (context j) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro name hn
    have he : name = "j" := by simpa [parameters] using hn
    subst name
    simp [context, Obligation.ctxOfEnv, Ctx.lookupVar, nexpr_eval, parameters]
  · intro name hn
    have he : name = "lengths" := by simpa [arrays] using hn
    subst name
    constructor
    · simp [context]
    · intro k
      simp [context, arrays, Ctx.lookupArr, nexpr_eval]

theorem count_scope (j : Nat) : CountScope ((parameters j).map Prod.fst)
    (arrays.map Prod.fst) program := by
  simp [CountScope, IndexScope, program, parameters, arrays, FormalRV.Symbolic.NExpr.freeVars, FormalRV.Symbolic.NExpr.arrSyms]

theorem actual_count (j : Nat) : ResourceUsage.reserved (parameters j) arrays program =
    ⟨j+1, 0, 0⟩ := by
  rw [ReservedCostFold.reserved_eq]
  simp [ReservedCostFold.fold, program, parameters, arrays, nexpr_eval,
    ResourceUsage.Cost.sum, ResourceUsage.Cost.add]

/-- Both occurrences of the name `j` bind locally. The outer bounds still read the caller's
`j`, and the inner bound reads the outer `j` before its own descending binder takes effect. -/
theorem shadowed_array_count (de : DefEnv) (fuel j : Nat) :
    counts.Value de fuel (context j) ⟨j+1, 0, 0⟩ := by
  rw [← actual_count j]
  exact (derive_value_contextFor _ _ generated_counts de fuel 128 _ _ _
    (source_context j) (count_scope j)).2

theorem undeclared_loop_bound_rejected :
    ¬ CountScope ["j"] ["lengths"]
      (.forRangeH "j" (.var "jj") (.add (.var "j") (.lit 1)) (.meas (.lit 0) (.var "j"))) := by
  simp [CountScope, IndexScope, FormalRV.Symbolic.NExpr.freeVars, FormalRV.Symbolic.NExpr.arrSyms]

theorem real_error_is_not_an_index (j : Nat) :
    ¬ IndexInputs (parameters j) arrays (context j) (.idx "synthEps" (.lit 0)) := by
  intro h
  have he := h.2
  norm_num [context, arrays, Ctx.lookupArr, nexpr_eval, List.find?_cons,
    show ("lengths" == "synthEps") = false by decide] at he

#verify_clean generated_counts
#verify_clean source_context
#verify_clean count_scope
#verify_clean actual_count
#verify_clean shadowed_array_count
#verify_clean undeclared_loop_bound_rejected
#verify_clean real_error_is_not_an_index

end FormalRV.Audit.CompilationApproximation_2026_09_05.ResourceScopeRegression
