import FormalRV.Audit.CompilationApproximation_2026_09_05.PauliCallCoverage

/-! Named count functions for the real scoped Pauli-call program. The function bodies are
generated from that program, and arbitrary caller names are bound to its formal parameters.
Definitions are evaluated with one explicit unit of fuel; no numerical function oracle is used. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ResourceFunctionRegression

open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec ResourceExpressions
open PauliCallCoverage

def counts : Counts := ((derive [] none scopedBody).toOption).get (by rfl)
def names : Functions :=
  ⟨"program", ["n", "cst"], "rv_meas", "rv_frame", "rv_t", "rv_eps", true⟩
def definitions : DefEnv :=
  [("rv_meas", { params := names.params, body := counts.meas }),
   ("rv_frame", { params := names.params, body := counts.frame }),
   ("rv_t", { params := names.params, body := counts.magicT }),
   ("rv_eps", { params := names.params, body := counts.synthEps })]

theorem generated_counts : derive [] none scopedBody = .ok counts := rfl
theorem definition_pins : names.Definitions definitions counts := by
  constructor; rfl
  constructor; rfl
  constructor <;> rfl

def args : List GExpr := [.var "width", .var "mask"]
def translated : List SExpr := [.var "width", .var "mask"]

theorem retained_expression : derive [names] none (.call "program" args MapExpr.idM) =
    .ok (names.apply translated) := derive_call [names] names "program" args translated
      MapExpr.idM rfl rfl rfl

theorem call_value (fuel n cst : Nat) (c : Ctx)
    (hn : c.lookupVar "width" = (n : ℂ)) (hm : c.lookupVar "mask" = (cst : ℂ)) :
    (names.apply translated).Value definitions (fuel+1) c
      (ResourceUsage.reserved (parameters n cst) [] scopedBody) := by
  let env : VarEnv := [("width", n), ("mask", cst)]
  have ha : ∀ a ∈ args, IndexInputs env [] c a := by
    intro a h
    simp only [args, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact hn
    · exact hm
  have hc : ResourceInputs (parameters n cst) []
      (bindArguments names.params args env [] c) scopedBody := by
    qppm_reduce_resource_syntax
    simp [ResourceInputs, IndexInputs, bindArguments, names, args, env,
      Ctx.lookupVar, parameters, nexpr_eval]
  exact (names.apply_value definitions scopedBody counts generated_counts definition_pins
    args translated rfl rfl fuel env (parameters n cst) [] c ha hc).2.1

/-- Additional fuel cannot change these generated counts. Both applications reuse the
same generic structural body theorem, whose arithmetic contains no unresolved calls. -/
theorem call_fuel_stable (fuel extra n cst : Nat) (c : Ctx)
    (hn : c.lookupVar "width" = (n : ℂ)) (hm : c.lookupVar "mask" = (cst : ℂ)) :
    SExpr.evalF definitions (fuel+extra+1) c (names.apply translated).frame =
      SExpr.evalF definitions (fuel+1) c (names.apply translated).frame := by
  rw [(call_value (fuel+extra) n cst c hn hm).2.1,
    (call_value fuel n cst c hn hm).2.1]

theorem shadowed_definition_rejected :
    ¬ names.Definitions
      (("rv_frame", { params := names.params, body := .lit 0 }) :: definitions) counts := by
  intro h
  have hf := h.2.1
  change some ("rv_frame", ({ params := names.params, body := .lit 0 } : Defn)) = _ at hf
  have he := congrArg (fun x : String × Defn ↦ x.2.body) (Option.some.inj hf)
  cases he

theorem wrong_arity_rejected :
    (derive [names] none (.call "program" [.lit 3] MapExpr.idM)).toOption = none := rfl

theorem zero_fuel_is_not_a_count_proof (c : Ctx) :
    SExpr.evalF definitions 0 c (names.apply translated).frame = 0 := by
  simp [names, Functions.apply, SExpr.evalF]

#verify_clean generated_counts
#verify_clean definition_pins
#verify_clean retained_expression
#verify_clean call_value
#verify_clean call_fuel_stable
#verify_clean shadowed_definition_rejected
#verify_clean wrong_arity_rejected
#verify_clean zero_fuel_is_not_a_count_proof

end FormalRV.Audit.CompilationApproximation_2026_09_05.ResourceFunctionRegression
