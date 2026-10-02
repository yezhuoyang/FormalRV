import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorLegacyResources
import FormalRV.QParamSpecPPM.ResourceFunctionCalls

/-! All nine numerical fields of the actual Gidney/Ekera constant-preparation row.
Its saved resource functions are matched to the existing emitter and evaluated with explicit
argument bindings and fuel. Layout parameters must equal actual reservations; they are not
accepted merely because they occur in the file's parameter list. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.EkeraNamedResources

open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec ResourceExpressions
open ShorLegacyResources (ekera)
open GeneratedConstPrepCorpus (cainEnv)

def counts : Counts := ((derive [] none ekera.body).toOption).get (by rfl)
def names : Functions := ⟨"cPrepConst", ekera.params, "ppm0_Meas_cPrepConst",
  "ppm0_Frame_cPrepConst", "ppm0_MagicT_cPrepConst", "", false⟩
def args : List GExpr := [.var "addBase", .var "cst", .var "n"]
def translated : List SExpr := [.var "addBase", .var "cst", .var "n"]

theorem actual_definition_pins :
    ekera.defs.find? (fun p ↦ p.1 == names.meas) =
      some (names.meas, { params := names.params, body := counts.meas }) ∧
    ekera.defs.find? (fun p ↦ p.1 == names.frame) =
      some (names.frame, { params := names.params, body := counts.frame }) ∧
    ekera.defs.find? (fun p ↦ p.1 == names.magicT) =
      some (names.magicT, { params := names.params, body := counts.magicT }) :=
  ⟨rfl, rfl, rfl⟩

theorem counts_generated : derive [] none ekera.body = .ok counts := rfl

theorem saved_function_values (fuel base n cst : Nat) (c : Ctx)
    (hb : c.lookupVar "addBase" = (base : ℂ)) (hn : c.lookupVar "n" = (n : ℂ))
    (hcst : c.lookupVar "cst" = (cst : ℂ)) :
    (names.apply translated).Value ekera.defs (fuel+1) c
      (ResourceUsage.reserved (cainEnv base n cst) [] ekera.body) := by
  have ha : ∀ a ∈ args, IndexInputs (cainEnv base n cst) [] c a := by
    intro a h
    simp only [args, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact hb
    · exact hcst
    · exact hn
  have hc : ResourceInputs (cainEnv base n cst) []
      (bindArguments names.params args (cainEnv base n cst) [] c) ekera.body := by
    qppm_reduce_resource_syntax
    change True ∧ _ ∧ ∀ k : Nat, True ∧ True
    exact ⟨trivial, rfl, fun _ ↦ ⟨trivial, trivial⟩⟩
  exact (names.apply_operation_value ekera.defs ekera.body counts counts_generated
    actual_definition_pins.1 actual_definition_pins.2.1 actual_definition_pins.2.2 rfl
    args translated rfl rfl fuel (cainEnv base n cst) (cainEnv base n cst) [] c ha hc).2.1

theorem record_width (env : VarEnv) : (ToCirc.mWidth ekera.body).eval env [] = 0 := by
  qppm_reduce_resource_syntax
  simp [nexpr_eval]

theorem all_numerical_fields (fuel base n cst : Nat) (c : Ctx)
    (hb : c.lookupVar "addBase" = (base : ℂ)) (hn : c.lookupVar "n" = (n : ℂ))
    (hcst : c.lookupVar "cst" = (cst : ℂ))
    (ha : c.lookupVar "ppm0_AncillaReservation_cPrepConst" = 0)
    (hr : c.lookupVar "ppm0_RecordReservation_cPrepConst" = 0)
    (hd : c.lookupVar "ppm0_DataEnd_cPrepConst" = ((base+n : Nat) : ℂ)) :
    ekera.resource.bound = .upper ∧
    AuthoredResourceColumn.CorrectAt ekera.resource ekera.defs (fuel+1) c
      ekera.body (.lit 0) (.lit (base+n)) (cainEnv base n cst) [] ∧
    SExpr.evalF ekera.defs (fuel+1) c ekera.resource.synthEps = 0 := by
  have hv := saved_function_values fuel base n cst c hb hn hcst
  refine ⟨rfl, ⟨hv.1, hv.2.1, hv.2.2.1, ?_, ?_, ?_, ?_⟩, hv.2.2.2⟩
  · simpa only [nexpr_eval, Nat.cast_zero] using
      (evalF_var_any ekera.defs (fuel+1) c "ppm0_AncillaReservation_cPrepConst").trans ha
  · rw [record_width]
    simpa only [Nat.cast_zero] using
      (evalF_var_any ekera.defs (fuel+1) c "ppm0_RecordReservation_cPrepConst").trans hr
  · simpa only [Nat.cast_one] using evalF_lit_any ekera.defs (fuel+1) c 1
  · change SExpr.evalF _ _ _
      (.add (.add (.add (.var "ppm0_DataEnd_cPrepConst")
        (.var "ppm0_AncillaReservation_cPrepConst"))
        (.var "ppm0_RecordReservation_cPrepConst")) (.lit 1)) = _
    rw [evalF_add_any, evalF_add_any, evalF_add_any,
      evalF_var_any, evalF_var_any, evalF_var_any, hd, ha, hr, evalF_lit_any]
    simp [nexpr_eval, record_width]

#verify_clean actual_definition_pins
#verify_clean counts_generated
#verify_clean saved_function_values
#verify_clean record_width
#verify_clean all_numerical_fields

end FormalRV.Audit.CompilationApproximation_2026_09_05.EkeraNamedResources
