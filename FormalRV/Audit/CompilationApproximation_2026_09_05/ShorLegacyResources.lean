import FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedConstPrepCorrect
import FormalRV.QParamSpecPPM.LegacyOperationResources
import FormalRV.QParamSpecPPM.ResourceInputScope

/-! Saved legacy operation rows for four real Shor constant-preparation gadgets.
Every selected body is pinned to the corresponding existing semantic certificate.
These are gadget certificates, not certificates for the enclosing Shor algorithms. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorLegacyResources

open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.Shor.Program.GateLang (GExpr VarEnv)
open FormalRV.QParamSpec.QParamSpec LegacyOperationResources
open GeneratedConstPrepCorpus

qppm_operation_contract_def cain from "FormalRV/Audit/CainXu2026/CainXu2026.qppm"
  for "cPrepConst"
qppm_authored_gadget_contract_def ekera from "FormalRV/Audit/GidneyEkera2021/GE2021.qppm"
  for "cPrepConst"
qppm_operation_gadget_def gidney from "FormalRV/Audit/Gidney2025/Gidney2025.qppm"
  for "prepConst"
qppm_operation_contract_def shor from "FormalRV/Examples/Shor/Shor.qppm"
  for "prepConst"

theorem semantic_body_pins :
    cain.body = cain_target.body ∧ ekera.body = ekera_target.body ∧
    gidney.body = gidney_target.body ∧ shor.body = shor_target.body :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem saved_scope_pins :
    ScopedCalls.inlineCallsScoped cain.file.gadgets 64 cain.body = some (cain.body, .lit 0) ∧
    ScopedCalls.inlineCallsScoped ekera.file.gadgets 64 ekera.body = some (ekera.body, .lit 0) ∧
    ScopedCalls.inlineCallsScoped gidney.file.gadgets 64 gidney.body = some (gidney.body, .lit 0) ∧
    ScopedCalls.inlineCallsScoped shor.file.gadgets 64 shor.body = some (shor.body, .lit 0) :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem frame_row (row : Row) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (p : QParamPPMAST) (env : VarEnv) (width : String) (n : Nat)
    (fields : row.counts = ⟨.lit 0, .var width, .lit 0, .lit 0⟩)
    (upper : row.bound = none) (hs : ResourceUsage.supported p = true)
    (count : ResourceUsage.reserved env [] p = ⟨0, n, 0⟩)
    (hn : c.lookupVar width = (n : ℂ)) :
    CountsAt row de fuel c p env [] ∧ ErrorAt row de fuel c 0 := by
  refine ⟨⟨hs, ⟨0, n, 0⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [fields, evalF_lit_any]
  · simpa [fields, evalF_var_any] using hn
  · simp [fields, evalF_lit_any]
  · simp only [upper, count]
    exact ResourceUsage.Cost.le_refl _
  · simp [ErrorAt, fields, evalF_lit_any]

theorem cain_counts (base n cst : Nat) :
    ResourceUsage.reserved (cainEnv base n cst) [] cain.body = ⟨0, n, 0⟩ := by
  rw [ReservedCostFold.reserved_eq]
  qppm_reduce_resource_syntax
  simp [ReservedCostFold.fold, ResourceUsage.Cost.add, cainEnv, nexpr_eval]

theorem gidney_counts (n cst : Nat) :
    ResourceUsage.reserved (gidneyEnv n cst) [] gidney.body = ⟨0, n, 0⟩ := by
  rw [ReservedCostFold.reserved_eq]
  qppm_reduce_resource_syntax
  simp [ReservedCostFold.fold, ResourceUsage.Cost.add, gidneyEnv, nexpr_eval]

theorem shor_counts (base n cst : Nat) :
    ResourceUsage.reserved (shorEnv base n cst) [] shor.body = ⟨0, n, 0⟩ := by
  rw [ReservedCostFold.reserved_eq]
  qppm_reduce_resource_syntax
  simp [ReservedCostFold.fold, ResourceUsage.Cost.add, shorEnv, nexpr_eval]

theorem cain_row (fuel base n cst : Nat) (c : Ctx) (hn : c.lookupVar "n" = (n : ℂ)) :
    CountsAt cain.resource cain.defs fuel c cain.body (cainEnv base n cst) [] ∧
      ErrorAt cain.resource cain.defs fuel c 0 :=
  frame_row _ _ _ _ _ _ "n" n rfl rfl rfl (cain_counts base n cst) hn

theorem gidney_row (fuel n cst : Nat) (c : Ctx) (hn : c.lookupVar "W" = (n : ℂ)) :
    CountsAt gidney.resource gidney.defs fuel c gidney.body (gidneyEnv n cst) [] ∧
      ErrorAt gidney.resource gidney.defs fuel c 0 :=
  frame_row _ _ _ _ _ _ "W" n rfl rfl rfl (gidney_counts n cst) hn

theorem shor_row (fuel base n cst : Nat) (c : Ctx) (hn : c.lookupVar "bits" = (n : ℂ)) :
    CountsAt shor.resource shor.defs fuel c shor.body (shorEnv base n cst) [] ∧
      ErrorAt shor.resource shor.defs fuel c 0 :=
  frame_row _ _ _ _ _ _ "bits" n rfl rfl rfl (shor_counts base n cst) hn

/-- This saved row has operation assertions only; resource coverage is not quantum coverage. -/
theorem gidney_missing_quantum_contract :
    ((gidney.file.specs.find? (fun p ↦ p.1 == "prepConst")).map Prod.snd) = some
      ["  verify source-spec", "  verify parameter-bindings", "  verify execution-pins",
       "  verify local-compilation", "  verify clean-resources", "  verify local-frame",
       "  verify error-budget", "  verify preserved-clauses",
       "  resource   { meas: 0, frame: W, magicT: 0, synthEps: 0 }"] := rfl

#verify_clean semantic_body_pins
#verify_clean saved_scope_pins
#verify_clean cain_counts
#verify_clean gidney_counts
#verify_clean shor_counts
#verify_clean cain_row
#verify_clean gidney_row
#verify_clean shor_row
#verify_clean gidney_missing_quantum_contract

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorLegacyResources
