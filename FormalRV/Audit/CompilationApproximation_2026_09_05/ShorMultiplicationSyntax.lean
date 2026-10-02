import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModularProvider

/-! Actual controlled multiplication callers, before callee specialization. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplication

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.Audit.Vanilla.CtrlDescend (shGadgetsCtl)

def sourceConst : GadgetDef :=
  (shGadgetsCtl.find "!ctl!modMulConst").get (by qppm_kernel_rfl)

def targetConst : PPMGadget :=
  (ShorCompileStages.resolvedGs.find? (fun g ↦ g.name == "!ctl!modMulConst")).get
    (by qppm_kernel_rfl)

def sourceInPlace : GadgetDef :=
  (shGadgetsCtl.find "!ctl!modMulInPlace").get (by qppm_kernel_rfl)

def targetInPlace : PPMGadget :=
  (ShorCompileStages.resolvedGs.find? (fun g ↦ g.name == "!ctl!modMulInPlace")).get
    (by qppm_kernel_rfl)

def sourceMCP : GadgetDef :=
  (shGadgetsCtl.find "!ctl!modMulMCP").get (by qppm_kernel_rfl)

def targetMCP : PPMGadget :=
  (ShorCompileStages.resolvedGs.find? (fun g ↦ g.name == "!ctl!modMulMCP")).get
    (by qppm_kernel_rfl)

def addArgs : List GExpr :=
  [.var "bits", .lit 2, .var "N",
    .mod (.mul (.var "a") (.pow (.lit 2) (.var "w"))) (.var "N"),
    .add (.add (.lit 2) (.add (.mul (.lit 2) (.var "bits")) (.lit 1))) (.var "w"),
    .lit 1, .var "__cw", .var "__anc"]

def addSource : Circ := .call "!ctl!cAddModN" addArgs MapExpr.idM

def addTarget : QParamPPMAST := .call "!ctl!cAddModN" addArgs MapExpr.idM

theorem source_const_pin :
    sourceConst.body = .forRange "w" (.lit 0) (.var "bits") addSource := by
  qppm_kernel_rfl

theorem target_const_pin :
    targetConst.body = .forRange "w" (.lit 0) (.var "bits") addTarget := by
  qppm_kernel_rfl

def mulArgs (value : GExpr) : List GExpr :=
  [.var "bits", .var "N", value, .var "__cw", .var "__anc"]

def adapterArgs : List GExpr := [.var "bits", .var "__cw", .var "__anc"]

def inverse : GExpr := .mod (.sub (.var "N") (.var "ainv")) (.var "N")

theorem source_in_place_pin : sourceInPlace.body =
    .seq (.call "!ctl!modMulConst" (mulArgs (.var "a")) MapExpr.idM)
      (.seq (.call "!ctl!swapAccMult" adapterArgs MapExpr.idM)
        (.call "!ctl!modMulConst" (mulArgs inverse) MapExpr.idM)) := by
  qppm_kernel_rfl

theorem target_in_place_pin : targetInPlace.body =
    .app (.call "!ctl!modMulConst" (mulArgs (.var "a")) MapExpr.idM)
      (.app (.call "!ctl!swapAccMult" adapterArgs MapExpr.idM)
        (.call "!ctl!modMulConst" (mulArgs inverse) MapExpr.idM)) := by
  qppm_kernel_rfl

/-- Control elimination copies the outer control into a local wire before entering the shift. -/
def localControl : GExpr := .add (.mul (.lit 3) (.var "bits")) (.lit 3)

def localScratch : GExpr := .add (.mul (.lit 3) (.var "bits")) (.lit 4)

def shiftedArgs : List GExpr :=
  [.var "bits", .var "N", .var "a", .var "ainv", localControl, localScratch]

def copyControl : Circ := .CX (.var "__cw") (.add (.var "bits") localControl)

theorem source_mcp_pin : sourceMCP.body =
    .seq (.call "!ctl!encodeAdapter" adapterArgs MapExpr.idM)
      (.seq (.seq (.seq copyControl
        (.embed (.var "bits") (.call "!ctl!modMulInPlace" shiftedArgs MapExpr.idM)))
        copyControl) (.call "!ctl!encodeAdapter" adapterArgs MapExpr.idM)) := by
  qppm_kernel_rfl

/-- Locate the first embedding in the inspected straight-line target; this is a syntax probe. -/
def firstEmbed : QParamPPMAST → Option (GExpr × QParamPPMAST)
  | .embed shift body => some (shift, body)
  | .app a b => (firstEmbed a).orElse (fun _ ↦ firstEmbed b)
  | _ => none

theorem target_shift_pin : firstEmbed targetMCP.body =
    some (.var "bits", .call "!ctl!modMulInPlace" shiftedArgs MapExpr.idM) := by
  qppm_kernel_rfl

theorem add_capture_pin :
    SourceScopedSubstitution.avoidsCheck (ShorModAdd.caller.params.zip addArgs)
      ShorModAdd.caller.body = true := by
  qppm_kernel_rfl

/-- The root formal-argument registration cannot stand in for this actual loop instance. -/
theorem loop_instance_refused (dim D R M : Nat) :
    ShorModularProvider.provider dim D R M 30 141 ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0)
      ShorModAdd.caller ShorModAdd.targetCaller addArgs = none := by
  apply CitedBodyCatalog.lookup_miss
  intro candidate member equal
  have hc : candidate = ShorModularProvider.entry dim D R M := List.mem_singleton.mp member
  subst candidate
  have wrong : ShorModular.source = ScopedCallBoundary.sourceBody ShorModAdd.caller addArgs :=
    congrArg CitedBodyCatalog.Key.source equal
  have different : ShorModular.source ≠
      ScopedCallBoundary.sourceBody ShorModAdd.caller addArgs := by
    exact of_decide_eq_true (by qppm_kernel_rfl)
  exact different wrong

#verify_clean source_const_pin
#verify_clean target_const_pin
#verify_clean source_in_place_pin
#verify_clean target_in_place_pin
#verify_clean source_mcp_pin
#verify_clean target_shift_pin
#verify_clean add_capture_pin
#verify_clean loop_instance_refused

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplication
