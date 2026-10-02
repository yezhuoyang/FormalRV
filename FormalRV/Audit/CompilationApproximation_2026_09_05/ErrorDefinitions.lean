import FormalRV.QParamSpecPPM.ErrorDefinitionEvaluation
import FormalRV.QParamSpec.ExprLemmas

/-! Positive and fail-closed controls for emitted error-definition resolution. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ErrorDefinitions

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpecPPM.ErrorDefinitions

/-- The emitted helper shape, with an explicitly supplied synthesis-error array. -/
def emitted : DefEnv :=
  [("ppm0_Error_unit", { params := ["n", "j"], body := (.mul (.var "n")
      (.idx "synthEps" (.add (.var "j") (.lit 1)))) })]

def call (n j : Nat) : SExpr := .app "ppm0_Error_unit" [.lit n, .lit j]

theorem generated_helper_resolves (n j : Nat) (eps : Nat → ℂ) :
    Resolved emitted 1 { arrs := [("synthEps", eps)] } (call n j) := rfl

theorem generated_helper_value (n j : Nat) (eps : Nat → ℂ) :
    SExpr.evalF emitted 1 { arrs := [("synthEps", eps)] } (call n j) =
      (n : ℂ) * eps (j + 1) := by
  have hi : toN ((j : ℂ) + 1) = j + 1 := by
    rw [show (j : ℂ) + 1 = ((j + 1 : Nat) : ℂ) by simp]
    exact toN_natCast _
  simp [emitted, call, SExpr.evalF, Ctx.lookupVar, Ctx.lookupArr, hi]

/-- An array mentioned only inside the definition cannot use `lookupArr`'s zero default. -/
theorem hidden_array_rejected (n j : Nat) : ¬ Resolved emitted 8 {} (call n j) := by
  change ¬ (false = true)
  decide

theorem unknown_function_rejected : ¬ Resolved [] 8 {} (.app "Error_missing" []) := by
  decide

theorem wrong_arity_rejected (eps : Nat → ℂ) :
    ¬ Resolved emitted 8 { arrs := [("synthEps", eps)] }
      (.app "ppm0_Error_unit" [.lit 4]) := by change ¬ (false = true); decide

theorem exhausted_fuel_rejected (n j : Nat) (eps : Nat → ℂ) :
    ¬ Resolved emitted 0 { arrs := [("synthEps", eps)] } (call n j) := by
  change ¬ (false = true)
  decide

def nested : DefEnv :=
  ("outer", { params := ["n", "j"], body := .app "ppm0_Error_unit" [.var "n", .var "j"] }) :: emitted

theorem nested_needs_two (eps : Nat → ℂ) :
    Resolved nested 2 { arrs := [("synthEps", eps)] } (.app "outer" [.lit 3, .lit 2]) ∧
      ¬ Resolved nested 1 { arrs := [("synthEps", eps)] }
        (.app "outer" [.lit 3, .lit 2]) := by
  constructor
  · rfl
  · change ¬ (false = true); decide

def identity : DefEnv := [("identity", { params := ["x"], body := .var "x" })]

/-- Calls in arguments also consume fuel in `evalF`; checking only callee bodies is unsound. -/
theorem argument_calls_need_two :
    Resolved identity 2 {} (.app "identity" [.app "identity" [.lit 3]]) ∧
      ¬ Resolved identity 1 {} (.app "identity" [.app "identity" [.lit 3]]) := by decide

def capture : DefEnv := [("capture", { params := [], body := .var "i" })]

/-- A caller's sum binder is not an implicit formal parameter of a helper. -/
theorem caller_binder_capture_rejected :
    ¬ Resolved capture 3 {} (.sum "i" (.lit 3) (.app "capture" [])) := by decide

/-- Even an ambient scalar must be passed explicitly in the helper's scalar interface. -/
theorem hidden_scalar_rejected (i : ℂ) :
    ¬ Resolved capture 3 { vars := [("i", i)] } (.app "capture" []) := by
  change ¬ (false = true)
  decide

def amplitudeHelper : DefEnv :=
  [("family", { params := [], second := ["x"], body := .amp "alpha" (.var "x") })]

theorem hidden_amplitude_checked (alpha : Nat → ℂ) :
    Resolved amplitudeHelper 1 { amps := [("alpha", alpha)] }
      (.appFun "family" [] (.lit 2)) ∧
      ¬ Resolved amplitudeHelper 1 {} (.appFun "family" [] (.lit 2)) := by
  constructor
  · rfl
  · change ¬ (false = true); decide

theorem missing_second_argument_rejected (alpha : Nat → ℂ) :
    ¬ Resolved amplitudeHelper 1 { amps := [("alpha", alpha)] } (.app "family" []) := by
  change ¬ (false = true)
  decide

def duplicateFormals : DefEnv :=
  [("duplicate", { params := ["x", "x"], body := .var "x" })]

theorem duplicate_formals_rejected :
    ¬ Resolved duplicateFormals 1 {} (.app "duplicate" [.lit 1, .lit 2]) := by decide

def recursive : DefEnv := [("loop", { params := [], body := .app "loop" [] })]

/-- The checker explicitly refuses recursive definitions at every finite call-fuel budget. -/
theorem recursive_rejected (fuel : Nat) (c : Ctx) (bound : List String) :
    check recursive fuel bound c (.app "loop" []) = false := by
  induction fuel generalizing c bound with
  | zero => rfl
  | succ fuel ih =>
      simpa [check, walk, recursive] using ih (definitionContext c) []

/-- Local binders remain valid inside a helper, including dependent array indices. -/
def summed : DefEnv :=
  [("sumError", { params := ["n"], body := (.sum "i" (.var "n")
      (.idx "synthEps" (.add (.var "i") (.lit 1)))) })]

theorem summed_helper_resolves (n : Nat) (eps : Nat → ℂ) :
    Resolved summed 1 { arrs := [("synthEps", eps)] } (.app "sumError" [.lit n]) := rfl

theorem first_definition_selected :
    ¬ Resolved (("identity", { params := ["x"], body := .var "missing" }) :: identity)
      3 {} (.app "identity" [.lit 2]) := by decide

#verify_clean generated_helper_resolves
#verify_clean generated_helper_value
#verify_clean hidden_array_rejected
#verify_clean unknown_function_rejected
#verify_clean wrong_arity_rejected
#verify_clean exhausted_fuel_rejected
#verify_clean nested_needs_two
#verify_clean argument_calls_need_two
#verify_clean caller_binder_capture_rejected
#verify_clean hidden_scalar_rejected
#verify_clean hidden_amplitude_checked
#verify_clean missing_second_argument_rejected
#verify_clean duplicate_formals_rejected
#verify_clean recursive_rejected
#verify_clean summed_helper_resolves
#verify_clean first_definition_selected

end FormalRV.Audit.CompilationApproximation_2026_09_05.ErrorDefinitions
