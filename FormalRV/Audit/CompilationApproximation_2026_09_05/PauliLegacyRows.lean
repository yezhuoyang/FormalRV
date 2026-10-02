import FormalRV.QParamSpecPPM.LegacyOperationResources
import FormalRV.QParamSpecPPM.ResourceInputScope

/-! Exact and upper resource rows of four actual complete saved programs. Exact rows are
proved against every execution, not just against reservations. These are resource columns;
quantum correctness and physical admission are separate compiler/specification columns. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.PauliLegacyRows

open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.Shor.Program.GateLang (GExpr VarEnv ArrEnv)
open FormalRV.QParamSpec.QParamSpec ResourceUsage LegacyOperationResources

qppm_operation_contract_def one from "FormalRV/Examples/Pauli/Pauli.qppm" for "program"
qppm_operation_contract_def two from "FormalRV/Examples/PauliSeq/PauliSeq.qppm" for "program"
qppm_operation_contract_def loop from "FormalRV/Examples/PauliLoop/PauliLoop.qppm" for "program"
qppm_operation_contract_def branch from "FormalRV/Examples/PauliCond/PauliCond.qppm"
  for "program"

theorem saved_scopes :
    ScopedCalls.inlineCallsScoped one.file.gadgets 64 one.body = some (one.body, .lit 0) ∧
    ScopedCalls.inlineCallsScoped two.file.gadgets 64 two.body = some (two.body, .lit 0) ∧
    ScopedCalls.inlineCallsScoped loop.file.gadgets 64 loop.body = some (loop.body, .lit 0) ∧
    ScopedCalls.inlineCallsScoped branch.file.gadgets 64 branch.body = some (branch.body, .lit 0) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem one_row (fuel : Nat) (c : Ctx) (env : VarEnv) (ae : ArrEnv) :
    CountsAt one.resource one.defs fuel c one.body env ae ∧
    ErrorAt one.resource one.defs fuel c 0 := by
  refine ⟨⟨rfl, ⟨0, 1, 0⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [one, evalF_lit_any]
  · simp [one, evalF_lit_any]
  · simp [one, evalF_lit_any]
  · intro choose; rfl
  · simp [ErrorAt, one, evalF_lit_any]

theorem two_row (fuel : Nat) (c : Ctx) (env : VarEnv) (ae : ArrEnv) :
    CountsAt two.resource two.defs fuel c two.body env ae ∧
    ErrorAt two.resource two.defs fuel c 0 := by
  refine ⟨⟨rfl, ⟨0, 2, 0⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [two, evalF_lit_any]
  · simp [two, evalF_lit_any]
  · simp [two, evalF_lit_any]
  · intro choose; rfl
  · simp [ErrorAt, two, evalF_lit_any]

theorem loop_execution (env : VarEnv) (ae : ArrEnv) (choose : List Nat → Bool) :
    costAt false choose env ae loop.body = ⟨0, (.var "n" : GExpr).eval env ae, 0⟩ := by
  qppm_reduce_resource_syntax
  simp [costAt, nexpr_eval]

theorem loop_row (fuel : Nat) (c : Ctx) (env : VarEnv) (ae : ArrEnv)
    (hn : c.lookupVar "n" = ((.var "n" : GExpr).eval env ae : ℂ)) :
    CountsAt loop.resource loop.defs fuel c loop.body env ae ∧
    ErrorAt loop.resource loop.defs fuel c 0 := by
  refine ⟨⟨rfl, ⟨0, (.var "n" : GExpr).eval env ae, 0⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [loop, evalF_lit_any]
  · exact (evalF_var_any loop.defs fuel c "n").trans hn
  · simp [loop, evalF_lit_any]
  · exact loop_execution env ae
  · simp [ErrorAt, loop, evalF_lit_any]

theorem branch_reservation (env : VarEnv) (ae : ArrEnv) :
    reserved env ae branch.body = ⟨0, (.var "n" : GExpr).eval env ae, 0⟩ := by
  rw [ReservedCostFold.reserved_eq]
  qppm_reduce_resource_syntax
  simp [ReservedCostFold.fold, nexpr_eval, Cost.add]

theorem branch_row (fuel : Nat) (c : Ctx) (env : VarEnv) (ae : ArrEnv)
    (hn : c.lookupVar "n" = ((.var "n" : GExpr).eval env ae : ℂ)) :
    CountsAt branch.resource branch.defs fuel c branch.body env ae ∧
    ErrorAt branch.resource branch.defs fuel c 0 := by
  refine ⟨⟨rfl, ⟨0, (.var "n" : GExpr).eval env ae, 0⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [branch, evalF_lit_any]
  · exact (evalF_var_any branch.defs fuel c "n").trans hn
  · simp [branch, evalF_lit_any]
  · change (reserved env ae branch.body).LE _
    rw [branch_reservation]
    exact Cost.le_refl _
  · simp [ErrorAt, branch, evalF_lit_any]

#verify_clean saved_scopes
#verify_clean one_row
#verify_clean two_row
#verify_clean loop_execution
#verify_clean loop_row
#verify_clean branch_reservation
#verify_clean branch_row

end FormalRV.Audit.CompilationApproximation_2026_09_05.PauliLegacyRows
