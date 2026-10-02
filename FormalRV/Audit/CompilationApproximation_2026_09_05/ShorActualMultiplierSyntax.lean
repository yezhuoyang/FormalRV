import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierSyntax

/-! Retained multiplication with an arbitrary capture-free actual multiplier expression. -/
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualMultiplier
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorShiftedMultiplierSyntax (gadget targetGadget targetRaw target_shape target_parameters)

def value (actual : GExpr) : GExpr :=
  .mod (.mul actual (.pow (.lit 2) (.var "w"))) (.var "N")

def args (actual : GExpr) : List GExpr :=
  [.var "bits", .var "N", actual,
    ShorShiftedCarry.localControl, ShorShiftedCarry.localScratch]

theorem value_fresh (actual : GExpr) (ha : "b" ∉ actual.freeVars []) :
    "b" ∉ (value actual).freeVars [] := by simp [value, FormalRV.Symbolic.NExpr.freeVars, ha]

theorem source_pin (actual : GExpr) :
    ScopedCallBoundary.sourceBody gadget (args actual) =
      .forRange "w" (.lit 0) (.var "bits")
        (.call "!ctl!cAddModN"
          (ShorShiftedModularComposition.args (value actual) (.var "N")) MapExpr.idM) := by
  qppm_kernel_rfl

theorem target_pin (actual site : GExpr)
    (ha : "w" ∉ actual.freeVars []) (hs : "w" ∉ site.freeVars []) :
    ScopedCallBoundary.targetBody targetGadget (args actual) site =
      .forRange "w" (.lit 0) (.var "bits")
        (.call "!ctl!cAddModN"
          (ShorShiftedModularComposition.args (value actual) (.var "N")) MapExpr.idM) := by
  unfold ScopedCallBoundary.targetBody
  rw [target_shape, target_parameters]
  simp [targetRaw, QParamPPMAST.substEWithAvoid, QParamPPMAST.underBinder,
    args, value, ShorShiftedModularComposition.args, ShorShiftedFinalCopy.mask,
    ShorShiftedCarry.localControl, ShorShiftedCarry.localScratch,
    FormalRV.Symbolic.NExpr.subst, FormalRV.Symbolic.NExpr.freeVars, MapExpr.idM, MapExpr.freeVars, MapExpr.subst, ha, hs]

theorem capture (actual : GExpr) (ha : "w" ∉ actual.freeVars []) :
    SourceScopedSubstitution.avoidsCheck (gadget.params.zip (args actual)) gadget.body =
      true := by
  have hp : gadget.params = ["bits", "N", "a", "__cw", "__anc"] := by qppm_kernel_rfl
  have hb : gadget.body.loopBinders = ["w"] := by qppm_kernel_rfl
  simp [SourceScopedSubstitution.avoidsCheck, hp, hb, args,
    ShorShiftedCarry.localControl, ShorShiftedCarry.localScratch, FormalRV.Symbolic.NExpr.freeVars,
    List.all_eq_true]
  intro v hv
  intro he
  subst v
  exact ha hv

#verify_clean value_fresh
#verify_clean source_pin
#verify_clean target_pin
#verify_clean capture
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualMultiplier
