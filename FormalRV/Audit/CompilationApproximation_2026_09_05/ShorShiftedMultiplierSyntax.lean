import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedModularComposition

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierSyntax
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM

def multiplier (inverse : Bool) : GExpr :=
  if inverse then .mod (.sub (.var "N") (.var "ainv")) (.var "N") else .var "a"

def value (inverse : Bool) : GExpr :=
  .mod (.mul (multiplier inverse) (.pow (.lit 2) (.var "w"))) (.var "N")

def args (inverse : Bool) : List GExpr :=
  [.var "bits", .var "N", multiplier inverse,
    ShorShiftedCarry.localControl, ShorShiftedCarry.localScratch]

def gadget : GadgetDef :=
  (FormalRV.Audit.Vanilla.CtrlDescend.shGadgetsCtl.find "!ctl!modMulConst").get
    (by qppm_kernel_rfl)

def targetGadget : PPMGadget :=
  (ShorCompileStages.resolvedGs.find? (fun g => g.name == "!ctl!modMulConst")).get
    (by qppm_kernel_rfl)

theorem value_fresh (inverse : Bool) : "b" ∉ (value inverse).freeVars [] := by
  cases inverse <;> decide

theorem source_pin (inverse : Bool) :
    ScopedCallBoundary.sourceBody gadget (args inverse) =
      .forRange "w" (.lit 0) (.var "bits")
        (.call "!ctl!cAddModN"
          (ShorShiftedModularComposition.args (value inverse) (.var "N")) MapExpr.idM) := by
  cases inverse <;> qppm_kernel_rfl

def targetRaw : QParamPPMAST :=
  .forRange "w" (.lit 0) (.var "bits")
    (.call "!ctl!cAddModN"
      [.var "bits", .lit 2, .var "N",
        .mod (.mul (.var "a") (.pow (.lit 2) (.var "w"))) (.var "N"),
        ShorShiftedFinalCopy.mask, .lit 1, .var "__cw", .var "__anc"] MapExpr.idM)

theorem target_shape : targetGadget.body = targetRaw := by qppm_kernel_rfl

theorem target_parameters : targetGadget.params = ["bits", "N", "a", "__cw", "__anc"] := by
  qppm_kernel_rfl

theorem target_pin (inverse : Bool) (site : GExpr) (hs : "w" ∉ site.freeVars []) :
    ScopedCallBoundary.targetBody targetGadget (args inverse) site =
      .forRange "w" (.lit 0) (.var "bits")
        (.call "!ctl!cAddModN"
          (ShorShiftedModularComposition.args (value inverse) (.var "N")) MapExpr.idM) := by
  unfold ScopedCallBoundary.targetBody
  rw [target_shape, target_parameters]
  cases inverse <;> simp [targetRaw, QParamPPMAST.substEWithAvoid, QParamPPMAST.underBinder,
    args, multiplier, value, ShorShiftedModularComposition.args, ShorShiftedFinalCopy.mask,
    ShorShiftedCarry.localControl, ShorShiftedCarry.localScratch,
    FormalRV.Symbolic.NExpr.subst, FormalRV.Symbolic.NExpr.freeVars, MapExpr.idM, MapExpr.freeVars, MapExpr.subst, hs]

#verify_clean value_fresh
#verify_clean source_pin
#verify_clean target_shape
#verify_clean target_parameters
#verify_clean target_pin
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierSyntax
