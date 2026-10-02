import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCertifiedLoop

/-! Concrete views of the generated Shor multiplication loop. The conditions view exposes
its actual body and placement; the quantitative proof reuses the existing callee bound.
Physical admission is a separate obligation and is not assumed to follow from these views. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationConcrete
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc

noncomputable def counted (dim D R M : Nat) :=
  ShorMulModularEntry.calledCertificate dim D R M [] (.lit 0) (.lit 0) (.lit 0)
    (by decide) (by decide)
noncomputable def sitePitch (dim D R M : Nat) : GExpr :=
  (loopFootprint "w" (.var "bits") (counted dim D R M).packet.after.next).get
    (by qppm_kernel_rfl)
noncomputable def recordStep (dim D R M : Nat) : GExpr :=
  recordPitch "w" (.var "bits") (counted dim D R M).width
noncomputable def siteEntry (dim D R M : Nat) : GExpr :=
  addIndex (.lit 0) (mulIndex (loopOrdinal "w" (.lit 0)) (sitePitch dim D R M))
noncomputable def recordEntry (dim D R M : Nat) : GExpr :=
  .add (.lit 0) (.mul (.sub (.var "w") (.lit 0)) (recordStep dim D R M))
noncomputable def body (dim D R M : Nat) :=
  ShorMulModularEntry.called dim D R M [] (.lit 0)
    (siteEntry dim D R M) (recordEntry dim D R M)
    (by apply of_decide_eq_true; qppm_kernel_rfl)
    (by apply of_decide_eq_true; qppm_kernel_rfl)
noncomputable def conditions (dim D R M : Nat) (env : VarEnv) : Prop :=
  D ≤ R ∧ R + (recordStep dim D R M).eval env [] * (GExpr.var "bits").eval env [] ≤ M ∧
    M < dim ∧ ∀ w < (GExpr.var "bits").eval env [],
      let inner := ("w", 0 + w) :: env
      0 = 0 ∧ (body dim D R M).lo inner = R + (recordStep dim D R M).eval env [] * w ∧
        (body dim D R M).hi inner = R + (recordStep dim D R M).eval env [] * (w + 1) ∧
        (body dim D R M).conditions inner

/-- The explicit conditions are exactly those produced by the compiler. -/
theorem conditions_view (dim D R M : Nat) (env : VarEnv) :
    (ShorMultiplicationCertifiedLoop.generated dim D R M).draft.conditions env =
      conditions dim D R M env := by
  qppm_kernel_rfl
#verify_clean conditions_view
/-- The generated quantitative bound is the existing loop recurrence on its real body. -/
theorem bounds_view (dim D R M : Nat) (env : VarEnv) :
    (ShorMultiplicationCertifiedLoop.generated dim D R M).draft.bounds env =
      ScopedProductionCore.Bounds.loop
        (fun w ↦ (body dim D R M).bounds (("w", 0 + w) :: env))
        ((GExpr.var "bits").eval env []) := by
  qppm_kernel_rfl

/-- This multiplication loop adds zero error and preserves unit amplification. -/
theorem bounds_exact (dim D R M : Nat) (env : VarEnv) :
    (ShorMultiplicationCertifiedLoop.generated dim D R M).draft.bounds env =
      ScopedProductionCore.Bounds.exact := by
  rw [bounds_view]
  apply ScopedProductionCore.Bounds.loop_exact
  intro w
  exact ShorMulModularEntry.bounds_exact dim D R M [] (.lit 0)
    (siteEntry dim D R M) (recordEntry dim D R M) _ _ _

#verify_clean bounds_view
#verify_clean bounds_exact
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationConcrete
