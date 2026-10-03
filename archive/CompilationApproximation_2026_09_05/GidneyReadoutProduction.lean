import FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutData
import FormalRV.QParamSpecPPM.ClosedProductionConditions
import FormalRV.QParamSpecPPM.ClosedProductionRecordAdmission
import FormalRV.QParamSpecPPM.SymbolicAccess
import FormalRV.QParamSpecPPM.ScopedSSAConditions
import FormalRV.QParamSpecPPM.ClosedProductionVMAdmission

/-! Actual Gidney2025 measurement/reset gadgets use the existing compiler producer.
The arbitrary-width family places reusable data below public outputs, and keeps every
private record and preparation in its own explicitly admitted VM window. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutProduction

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM

def parameters (n : Nat) : VarEnv := [("W",n),("base",0),("stride",1),("cb",n)]

def context (dim n : Nat) (ae : ArrEnv) : ProductionDraft.Context :=
  ⟨[],[],[],Synthesis.truncate,128,ae,dim,2*n,14*n,.lit (2*n),.lit (5*n),.lit (14*n)⟩

noncomputable def generated (xBasis : Bool) (dim n : Nat) (ae : ArrEnv) :
    ClosedProductionFrontend.Generated (context dim n ae) 8 (source xBasis) [] (target xBasis) :=
  (ClosedProductionFrontend.build (context dim n ae) 8 (source xBasis) [] (target xBasis)).get
    (by cases xBasis <;> qppm_kernel_rfl)

theorem output_pin (xBasis : Bool) (dim n : Nat) (ae : ArrEnv) :
    (generated xBasis dim n ae).target.out = scopedTarget xBasis := by
  cases xBasis <;> qppm_kernel_rfl

theorem conditions (xBasis : Bool) (dim n : Nat) (ae : ArrEnv) (hfit : 14*n < dim) :
    (generated xBasis dim n ae).draft.conditions (parameters n) := by
  cases xBasis <;> qppm_solve_closed [context,parameters]

theorem error_zero (xBasis : Bool) (dim n : Nat) (ae : ArrEnv) (env : VarEnv) :
    ((generated xBasis dim n ae).draft.bounds env).error = 0 := by
  apply (generated xBasis dim n ae).draft.error_zero
  cases xBasis <;> qppm_kernel_rfl

theorem record_interval (xBasis : Bool) (dim n : Nat) (ae : ArrEnv) :
    (generated xBasis dim n ae).draft.lo (parameters n) = 5*n ∧
    (generated xBasis dim n ae).draft.hi (parameters n) =
      5*n+(if xBasis then 9 else 0)*n := by
  cases xBasis <;> constructor <;> qppm_kernel_rfl

theorem guards_pin (xBasis : Bool) (dim n : Nat) (ae : ArrEnv) :
    (generated xBasis dim n ae).draft.guards (parameters n) = [] := by
  cases xBasis <;> qppm_kernel_rfl

theorem guards_above (xBasis : Bool) (dim n : Nat) (ae : ArrEnv) :
    ∀ r ∈ (generated xBasis dim n ae).draft.guards (parameters n), n ≤ r := by
  rw [guards_pin]
  simp

theorem access (xBasis : Bool) (dim n : Nat) (ae : ArrEnv) :
    AccessSummary.Verified (generated xBasis dim n ae).target.out (parameters n) ae := by
  rw [output_pin]
  apply SymbolicAccess.check_sound
  cases xBasis <;> qppm_kernel_rfl

def origin (n : Nat) : SSAReservation.Register → Nat
  | .c => n
  | _ => 0

def capacity (xBasis : Bool) (n : Nat) : SSAReservation.Register → Nat
  | .anc => if xBasis then 3*n else 0
  | .m => if xBasis then 6*n else 0
  | .c => 2*n

theorem ssa (xBasis : Bool) (dim n : Nat) (ae : ArrEnv) (r : SSAReservation.Register) :
    SSAReservation.conditions r (parameters n) ae (origin n r)
      (generated xBasis dim n ae).target.out := by
  rw [output_pin]
  cases xBasis <;> cases r <;> unfold parameters origin <;> qppm_solve_scoped_ssa

theorem admitted (xBasis : Bool) (dim n : Nat) (ae : ArrEnv) :
    AccessCapacity.AdmittedAt (generated xBasis dim n ae).target.out (parameters n) ae
      (origin n) (capacity xBasis n) := by
  refine ⟨access xBasis dim n ae,ssa xBasis dim n ae,?_⟩
  intro r
  rw [output_pin]
  cases xBasis <;> cases r <;> qppm_reduce_resource_syntax
  all_goals simp [SSAReservation.width,SSAReservation.destination,ToCirc.recordPitch,
    FormalRV.QParam.ExprBounds.upperBound,FormalRV.Symbolic.NExpr.freeVars,nexpr_eval,parameters,origin,capacity,
    scopedTarget]
  all_goals omega

theorem records (xBasis : Bool) (dim n : Nat) (ae : ArrEnv) :
    ClosedProductionFrontend.RecordInputs (generated xBasis dim n ae) (parameters n) n := by
  apply ClosedProductionFrontend.RecordInputs.of_output (generated xBasis dim n ae)
    (scopedTarget xBasis) (output_pin xBasis dim n ae) (parameters n) n
  · cases xBasis <;> qppm_kernel_rfl
  · exact (output_pin xBasis dim n ae) ▸ ssa xBasis dim n ae .c
  · cases xBasis <;> qppm_reduce_resource_syntax
    all_goals simp [SSAReservation.width,SSAReservation.destination,ToCirc.recordPitch,
      FormalRV.QParam.ExprBounds.upperBound,FormalRV.Symbolic.NExpr.freeVars,nexpr_eval,parameters,context,
      scopedTarget]
    all_goals omega
  · cases xBasis <;> qppm_reduce_resource_syntax
    all_goals simp [ToCirc.mWidth,ToCirc.recordPitch,FormalRV.QParam.ExprBounds.upperBound,
      FormalRV.Symbolic.NExpr.freeVars,nexpr_eval,parameters,context,scopedTarget]
    all_goals omega

#verify_clean generated
#verify_clean output_pin
#verify_clean conditions
#verify_clean error_zero
#verify_clean record_interval
#verify_clean guards_pin
#verify_clean guards_above
#verify_clean access
#verify_clean ssa
#verify_clean admitted
#verify_clean records

end FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutProduction
