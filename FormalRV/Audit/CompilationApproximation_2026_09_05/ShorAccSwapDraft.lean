import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorParentContracts
import FormalRV.QParamSpecPPM.CitedLoopAssemblyProof

/-! The actual controlled accumulator-swap loop, retaining its swap calls. Only the local
swap leaf is expanded to obtain reusable scope and allocation witnesses. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorAccSwap

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamPPM.ScopedCalls FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.CitedCallSemantics FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.Audit.Vanilla.CtrlDescend (shGadgetsCtl)
open ShorLocalCallees (context)

def args : List GExpr :=
  [.add (.add (.lit 2) (.mul (.lit 2) (.var "s"))) (.lit 1),
    .add (.add (.lit 2) (.add (.mul (.lit 2) (.var "bits")) (.lit 1))) (.var "s"),
    .var "__cw", .var "__anc"]

def sourceBody : Circ := .call "!ctl!qubitSwap" args MapExpr.idM
def targetBody : QParamPPMAST := .call "!ctl!qubitSwap" args MapExpr.idM
def source : Circ := .forRange "s" (.lit 0) (.var "bits") sourceBody
def target : QParamPPMAST := .forRange "s" (.lit 0) (.var "bits") targetBody

def gadget : GadgetDef := (shGadgetsCtl.find "!ctl!swapAccMult").get (by qppm_kernel_rfl)

theorem body_pin : gadget.body = source := by qppm_kernel_rfl

def scopedLeaf (site : GExpr) : QParamPPMAST × GExpr × AMap :=
  (inlineAt ShorCompileStages.resolvedGs 126 site [] targetBody).get
    (by qppm_kernel_rfl)

def summary (site : GExpr) :
    CitedScopeSummary.Summary ShorCompileStages.resolvedGs 126 ⟨site, []⟩ targetBody where
  out := (scopedLeaf site).1
  after := ⟨(scopedLeaf site).2.1, (scopedLeaf site).2.2⟩
  records := mWidth (scopedLeaf site).1
  scope := by qppm_kernel_rfl
  width := rfl

def inside : GExpr := mulIndex (loopOrdinal "s" (.lit 0)) (.lit 61)

def recordInside : Cursor :=
  ⟨.add (.lit 0) (.mul (.sub (.var "s") (.lit 0))
    (recordPitch "s" (.var "bits") (summary inside).records)), []⟩

def allocated (D R M : Nat) : Circ × GExpr × CMap :=
  (allocCircAt (.lit D) (.lit R) (.lit M) (.lit 0)
    recordInside.base [] (summary inside).out).get (by qppm_kernel_rfl)

def allocation (dim D R M : Nat) :
    CitedAllocationSummary.Summary ((context dim D R M).cfgAt (.lit 0))
      recordInside (summary inside).out where
  circ := (allocated D R M).1
  after := ⟨(allocated D R M).2.1, (allocated D R M).2.2⟩
  allocation := by qppm_kernel_rfl

def layout (dim D R M : Nat) :
    LoopLayout ShorCompileStages.resolvedGs 126 ((context dim D R M).cfgAt (.lit 0))
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ "s" (.lit 0) (.var "bits") targetBody :=
  CitedAllocationSummary.loopLayout (summary (.lit 0)) (.lit 61)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (summary inside)
    (by qppm_kernel_rfl) (allocation dim D R M)

noncomputable def bodyDraft (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 16 126
      (layout dim D R M).inside (layout dim D R M).recordInside (.lit 0)
      sourceBody targetBody :=
  (CitedCallFrontend.build (context dim D R M)
    (CitedCallFrontend.localBodies (context dim D R M)) 16 126
    (layout dim D R M).inside (layout dim D R M).recordInside (.lit 0)
    sourceBody targetBody).get (by qppm_kernel_rfl)

noncomputable def draft (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 17 127
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) source target :=
  CitedLoopDraft.assembleChecked false (layout dim D R M) (bodyDraft dim D R M)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)

#verify_clean body_pin
#verify_clean summary
#verify_clean allocation
#verify_clean layout
#verify_clean bodyDraft
#verify_clean draft

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorAccSwap

