import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedModularScalars
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedModularWidth

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierLayout
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc
open ShorShiftedModularComposition (recordWidth finalScope)

def sitePitch : GExpr :=
  (loopFootprint "w" (.var "bits") (finalScope (.lit 0)).next).get
    (by qppm_kernel_rfl)

noncomputable def recordStep (dim D R M : Nat) : GExpr :=
  recordPitch "w" (.var "bits") (recordWidth dim D R M)

def insideSite (site : GExpr) : GExpr :=
  addIndex site (mulIndex (loopOrdinal "w" (.lit 0)) sitePitch)

noncomputable def insideRecord (dim D R M : Nat) (record : GExpr) : GExpr :=
  .add record (.mul (.sub (.var "w") (.lit 0)) (recordStep dim D R M))

theorem footprint :
    loopFootprint "w" (.var "bits") (finalScope (.lit 0)).next = some sitePitch := by
  qppm_kernel_rfl

#verify_clean footprint

theorem site_scalar (env : VarEnv) :
    sitePitch.eval env [] = 956 * (GExpr.var "bits").eval env [] + 63 := by
  have h := loopFootprint_of_not_free "w" (.var "bits") (finalScope (.lit 0)).next
    (ShorShiftedModularComposition.scope_free "w" (.lit 0) (by decide) (by decide))
  have e := Option.some.inj (footprint.symm.trans h)
  rw [e, loopPitch_eval, ShorShiftedModularComposition.scope_eval]
  simp [nexpr_eval]

#verify_clean site_scalar

theorem record_scalar (dim D R M : Nat) (env : VarEnv) :
    (recordStep dim D R M).eval env [] = 2868 * (GExpr.var "bits").eval env [] + 189 := by
  qppm_prepare_closed []
  simp only [nexpr_eval, Nat.sub_zero]
  all_goals omega

#verify_clean record_scalar

theorem site_fresh (v : String) (hv : v ≠ "bits") : v ∉ sitePitch.freeVars [] := by
  have h := loopFootprint_of_not_free "w" (.var "bits") (finalScope (.lit 0)).next
    (ShorShiftedModularComposition.scope_free "w" (.lit 0) (by decide) (by decide))
  have e := Option.some.inj (footprint.symm.trans h)
  rw [e]
  unfold loopPitch
  split
  · simp [FormalRV.Symbolic.NExpr.freeVars]
  · exact ShorShiftedModularComposition.scope_free v (.lit 0) hv (by simp [FormalRV.Symbolic.NExpr.freeVars])

#verify_clean site_fresh
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierLayout
