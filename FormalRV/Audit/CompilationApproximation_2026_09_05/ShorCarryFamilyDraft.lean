import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCarryBackward
import FormalRV.QParamSpecPPM.CitedBackwardRun

/-! Actual controlled carry leaves at arbitrary data offsets and private entry positions.
Only the selected local declaration is scoped; the caller's hierarchy remains retained. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCarryFamily

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.CitedCallSemantics
open FormalRV.Audit.Vanilla.CtrlDescend (shGadgetsCtl)
open ShorControlledCarry (Kind name args source target parameters)
open ShorLocalCallees (context)

def gadget (kind : Kind) : GadgetDef :=
  (shGadgetsCtl.find (name kind)).get (by cases kind <;> qppm_kernel_rfl)

def targetGadget (kind : Kind) : PPMGadget :=
  (ShorCompileStages.resolvedGs.find? (fun g ↦ g.name == name kind)).get
    (by cases kind <;> qppm_kernel_rfl)

def body (kind : Kind) : Circ := ScopedCallBoundary.sourceBody (gadget kind) args
def bodyTarget (kind : Kind) (site : GExpr) : QParamPPMAST :=
  ScopedCallBoundary.targetBody (targetGadget kind) args site

def scopedBody (kind : Kind) (site : GExpr) : QParamPPMAST × GExpr × ScopedCalls.AMap :=
  (ScopedCalls.inlineAt ShorCompileStages.resolvedGs 127 site [] (bodyTarget kind site)).get
    (by cases kind <;> qppm_kernel_rfl)

noncomputable def bodyDraft (kind : Kind) (dim D R M : Nat) (site record off : GExpr) :
    CitedBackwardDraft.Draft (context dim D R M) 15 127
      ⟨site, []⟩ ⟨record, []⟩ off (body kind) (bodyTarget kind site) :=
  CitedBackwardDraft.runAt (context dim D R M) 15 127 ⟨site, []⟩
    ⟨(scopedBody kind site).2.1, (scopedBody kind site).2.2⟩ ⟨record, []⟩
    off site (body kind) (bodyTarget kind site)
    (by cases kind <;> qppm_kernel_rfl) (by cases kind <;> qppm_kernel_rfl)

noncomputable def draft (kind : Kind) (dim D R M : Nat) (site record off : GExpr) :
    CitedBackwardDraft.Draft (context dim D R M) 16 128
      ⟨site, []⟩ ⟨record, []⟩ off (source kind) (target kind) :=
  CitedBackwardDraft.call (g := gadget kind) (pg := targetGadget kind)
    (by cases kind <;> qppm_kernel_rfl) (by cases kind <;> qppm_kernel_rfl)
    (bodyDraft kind dim D R M site record off)

theorem error_zero (kind : Kind) (dim D R M : Nat) (site record off : GExpr) (env : VarEnv) :
    ((draft kind dim D R M site record off).bounds env).error = 0 := rfl

#verify_clean bodyDraft
#verify_clean draft
#verify_clean error_zero

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCarryFamily
