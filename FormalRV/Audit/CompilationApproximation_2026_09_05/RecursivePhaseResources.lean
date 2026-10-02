import FormalRV.Audit.CompilationApproximation_2026_09_05.RecursivePhaseSpecification
import FormalRV.QParamSpecPPM.AccessCapacity

/-! The explicit truncation realization creates no VM handles. That fact is checked on
the actual scoped syntax, independently of its nonzero quantum approximation error. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.RecursivePhaseResources

open FormalRV.QParamPPM FormalRV.QParamSpecPPM FormalRV.Shor.Program.GateLang
open RecursivePhaseSemantics

theorem supported (n : Nat) (depth : GExpr) :
    ResourceUsage.supported (output depth n) = true := by
  induction n generalizing depth with
  | zero => rfl
  | succ n ih => simp [output, ResourceUsage.supported, ih]

theorem width (n : Nat) (depth : GExpr) (r : SSAReservation.Register)
    (env : VarEnv) (ae : ArrEnv) :
    (SSAReservation.width r (output depth n)).eval env ae = 0 := by
  induction n generalizing depth with
  | zero => rfl
  | succ n ih => simp [output, SSAReservation.width, SSAReservation.destination, nexpr_eval, ih]

theorem conditions (n : Nat) (depth : GExpr) (r : SSAReservation.Register)
    (env : VarEnv) (ae : ArrEnv) (base : Nat) :
    SSAReservation.conditions r env ae base (output depth n) := by
  induction n generalizing depth base with
  | zero => simp [output, SSAReservation.conditions, SSAReservation.destination]
  | succ n ih => simp [output, SSAReservation.conditions, SSAReservation.destination, ih]

theorem parameterOnly (n : Nat) (depth : GExpr) (h : depth.arrSyms = []) :
    AccessSummary.parameterOnly (output depth n) = true := by
  induction n generalizing depth with
  | zero => simp [output, AccessSummary.parameterOnly, GPred.arrSyms, h]
  | succ n ih =>
    simp [output, AccessSummary.parameterOnly, GPred.arrSyms, h,
      ih (.sub depth (.lit 1)) (by simp [FormalRV.Symbolic.NExpr.arrSyms, h])]

theorem access (n : Nat) (depth : GExpr) (env : VarEnv) (ae : ArrEnv) :
    AccessSummary.analyze env ae (output depth n) = {} := by
  induction n generalizing depth with
  | zero => simp [output, AccessSummary.analyze, AccessSummary.leaf]
  | succ n ih =>
    simp [output, AccessSummary.analyze, AccessSummary.leaf, AccessSummary.Summary.then, ih]

theorem admitted (n : Nat) (depth : GExpr) (h : depth.arrSyms = [])
    (env : VarEnv) (ae : ArrEnv) :
    AccessCapacity.Admitted (output depth n) env ae (fun _ ↦ 0) := by
  refine ⟨⟨supported n depth, fun r ↦ conditions n depth r env ae 0⟩,
    ⟨supported n depth, parameterOnly n depth h, ?_⟩, ?_⟩
  · rw [access]
  · intro r; simp [width]

theorem cost (n : Nat) (depth : GExpr) (reserve : Bool) (choose : List Nat → Bool)
    (env : VarEnv) (ae : ArrEnv) :
    ResourceUsage.costAt reserve choose env ae (output depth n) = {} := by
  induction n generalizing depth choose with
  | zero => cases reserve <;> simp [output, ResourceUsage.costAt, ResourceUsage.Cost.add]
  | succ n ih =>
    cases reserve <;>
      simp [output, ResourceUsage.costAt, ih, ResourceUsage.Cost.add]

#verify_clean supported
#verify_clean width
#verify_clean conditions
#verify_clean parameterOnly
#verify_clean access
#verify_clean admitted
#verify_clean cost

end FormalRV.Audit.CompilationApproximation_2026_09_05.RecursivePhaseResources
