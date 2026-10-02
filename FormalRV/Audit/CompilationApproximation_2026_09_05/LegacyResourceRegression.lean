import FormalRV.Audit.CompilationApproximation_2026_09_05.PauliCallCoverage

/-! Strict legacy row parsing and the exact/upper distinction, on the actual saved
Pauli-call program. Malformed or incomplete rows cannot silently inherit missing fields. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.LegacyResourceRegression

open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.Shor.Program.GateLang (GExpr)
open FormalRV.QParamSpec.QParamSpec LegacyOperationResources
open PauliCallCoverage

def fields : List (String × String) :=
  [("meas", "0"), ("frame", "0"), ("magicT", "0"), ("synthEps", "0")]

theorem missing_error_rejected :
    (parseFields {} [("meas", "0"), ("frame", "0"), ("magicT", "0")]).toOption = none := rfl
theorem duplicate_field_rejected :
    (parseFields {} (("frame", "1") :: fields)).toOption = none := rfl
theorem unknown_field_rejected :
    (parseFields {} (("ancila", "1") :: fields)).toOption = none := rfl
theorem invalid_bound_rejected :
    (parseFields {} (("bound", "estimated") :: fields)).toOption = none := rfl
theorem omitted_bound_retained (row : Row) (h : parseFields {} fields = .ok row) :
    row.bound = none := by
  simp [parseFields, fields, bind, Except.bind] at h
  repeat' first | simp_all [keys, pure, Except.pure, List.eraseDups] | split at h
  cases h
  rfl
theorem explicit_exact_retained (row : Row)
    (h : parseFields {} (("bound", "exact") :: fields) = .ok row) :
    row.bound = some .exact := by
  simp [parseFields, fields, bind, Except.bind] at h
  repeat' first | simp_all [keys, pure, Except.pure, List.eraseDups] | split at h
  cases h
  rfl

/-- The actual program with a zero mask executes no frame. Its saved reservation is one. -/
theorem skipped_saved_frame :
    ResourceUsage.costAt false (fun _ ↦ false) (parameters 1 0) [] scopedBody = ⟨0, 0, 0⟩ := by
  decide

theorem saved_upper_cannot_be_relabelled_exact (fuel dim : Nat) :
    ¬ CountsAt { saved.resource with bound := some .exact } saved.defs fuel
      (Obligation.ctxOfEnv dim (parameters 1 0)) scopedBody (parameters 1 0) [] := by
  intro h
  obtain ⟨_, n, _, hf, _, hcost⟩ := h
  have hz := hcost (fun _ ↦ false)
  rw [skipped_saved_frame] at hz
  subst n
  have hframe : (1 : ℂ) = 0 := by
    simpa [saved, evalF_var_any, Obligation.ctxOfEnv, parameters, Ctx.lookupVar] using hf
  exact one_ne_zero hframe

theorem negative_budget_rejected (de : DefEnv) (fuel : Nat) (c : Ctx) :
    ¬ ErrorAt (Row.mk ⟨.lit 0, .lit 0, .lit 0, .sub (.lit 0) (.lit 1)⟩ none) de fuel c 0 := by
  simp [ErrorAt, evalF_sub_any, evalF_lit_any]

#verify_clean missing_error_rejected
#verify_clean duplicate_field_rejected
#verify_clean unknown_field_rejected
#verify_clean invalid_bound_rejected
#verify_clean omitted_bound_retained
#verify_clean explicit_exact_retained
#verify_clean skipped_saved_frame
#verify_clean saved_upper_cannot_be_relabelled_exact
#verify_clean negative_budget_rejected

end FormalRV.Audit.CompilationApproximation_2026_09_05.LegacyResourceRegression
