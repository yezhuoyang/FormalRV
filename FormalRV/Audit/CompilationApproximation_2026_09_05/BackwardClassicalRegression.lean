import FormalRV.QParamSpecPPM.ClosedProductionSemantics
import FormalRV.QParamSpecPPM.ClosedProductionConditions
import FormalRV.QParamSpecPPM.ClosedProductionVMAdmission
import FormalRV.QParamSpecPPM.SymbolicAccess
import FormalRV.QParamSpecPPM.AccessSyntax
import FormalRV.QParamSpecPPM.ScopedSSAConditions
import FormalRV.QParamSpecPPM.PrivateRecordEmission

/-! Descending compilation with fresh public outcomes, local feedforward, private gadget
resources and symbolic rotation error. All quantum leaves come from compiler production. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.BackwardClassicalRegression

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM

def parameters (n k : Nat) : VarEnv := [("n", n), ("k", k)]

def context (dim n : Nat) : ProductionDraft.Context :=
  ⟨[], [], [], Synthesis.truncate, 128, [], dim, 2*n, 14*n,
    .lit (2*n), .lit (5*n), .lit (14*n)⟩

def qubit : GExpr := .add (.var "n") (.var "i")

def body : Circ := .seq (.H qubit) (.seq (.Rz qubit (.var "k"))
  (.seq (.measure qubit (.var "i")) (.cif (.var "i") (.X qubit))))

def source : Circ := .forRangeDown "i" (.var "n") body
def rawTarget : QParamPPMAST := (Circ.toQParamPPMAST source).getD .nop
def target : QParamPPMAST :=
  (((Synthesis.resolve Synthesis.truncate rawTarget).bind PrivateRecordEmission.materialize).map
    DJTransport.normApp).getD .nop

noncomputable def generated (dim n : Nat) :
    ClosedProductionFrontend.Generated (context dim n) 8 source [] target :=
  (ClosedProductionFrontend.build (context dim n) 8 source [] target).get
    (by qppm_kernel_rfl)

open Lean Elab Command in
run_elab do
  let out := ((Synthesis.resolve Synthesis.truncate target).bind fun p ↦
    (ClosedBranchScoping.inlineCallsScoped [] 128 p).map Prod.fst).getD .nop
  addAndCompile (.defnDecl {
    name := (← getCurrNamespace) ++ `scopedTarget, levelParams := []
    type := mkConst ``QParamPPMAST
    value := toExpr out, hints := .abbrev, safety := .safe })

theorem output_pin (dim n : Nat) : (generated dim n).target.out = scopedTarget := by
  qppm_kernel_rfl

theorem conditions (dim n k : Nat) (hfit : 14*n < dim) :
    (generated dim n).draft.conditions (parameters n k) := by
  qppm_solve_closed [context, parameters, body, qubit]

theorem record_interval (dim n k : Nat) :
    (generated dim n).draft.lo (parameters n k) = 5*n ∧
    (generated dim n).draft.hi (parameters n k) = 5*n+9*n := by
  constructor <;> qppm_kernel_rfl

theorem approximate_flag (dim n : Nat) : (generated dim n).draft.isExact = false := by
  qppm_kernel_rfl

theorem access (dim n k : Nat) :
    AccessSummary.Verified (generated dim n).target.out (parameters n k) [] := by
  apply SymbolicAccess.check_sound
  qppm_kernel_rfl

theorem ssa (dim n k : Nat) :
    SSAReservation.Verified (generated dim n).target.out (parameters n k) [] := by
  rw [output_pin dim n]
  constructor
  · qppm_kernel_rfl
  · intro r
    cases r <;> unfold parameters <;> qppm_solve_scoped_ssa

def capacity (n : Nat) : SSAReservation.Register → Nat
  | .anc => 3*n
  | .m => 6*n
  | .c => n

theorem admitted (dim n k : Nat) :
    AccessCapacity.Admitted (generated dim n).target.out (parameters n k) [] (capacity n) := by
  refine ⟨ssa dim n k, access dim n k, ?_⟩
  intro r
  rw [output_pin dim n]
  cases r <;> qppm_reduce_resource_syntax
  all_goals simp [SSAReservation.width, SSAReservation.destination, ToCirc.recordPitch,
    FormalRV.QParam.ExprBounds.upperBound, FormalRV.Symbolic.NExpr.freeVars, nexpr_eval, parameters, capacity]
  all_goals omega

theorem records (dim n k : Nat) :
    ClosedProductionFrontend.RecordInputs (generated dim n) (parameters n k) 0 := by
  apply ClosedProductionFrontend.RecordInputs.of_output (generated dim n) scopedTarget
    (output_pin dim n) (parameters n k) 0
  · change AllocatorRecordLayout.check (.add (.lit (5*n)) (.lit 0)) scopedTarget = true
    qppm_kernel_rfl
  · change SSAReservation.conditions .c (parameters n k) [] 0 scopedTarget
    unfold parameters
    qppm_solve_scoped_ssa
  · change 0 + (SSAReservation.width .c scopedTarget).eval (parameters n k) [] ≤ 5*n
    qppm_reduce_resource_syntax
    simp [SSAReservation.width, SSAReservation.destination, ToCirc.recordPitch,
      FormalRV.QParam.ExprBounds.upperBound, FormalRV.Symbolic.NExpr.freeVars, nexpr_eval, parameters, context]
    omega
  · change 5*n + (ToCirc.mWidth scopedTarget).eval (parameters n k) [] ≤ 14*n
    qppm_reduce_resource_syntax
    simp [ToCirc.mWidth, ToCirc.recordPitch, FormalRV.QParam.ExprBounds.upperBound,
      FormalRV.Symbolic.NExpr.freeVars, nexpr_eval, parameters, context]
    omega

#verify_clean generated
#verify_clean output_pin
#verify_clean conditions
#verify_clean record_interval
#verify_clean approximate_flag
#verify_clean access
#verify_clean ssa
#verify_clean admitted
#verify_clean records

end FormalRV.Audit.CompilationApproximation_2026_09_05.BackwardClassicalRegression
