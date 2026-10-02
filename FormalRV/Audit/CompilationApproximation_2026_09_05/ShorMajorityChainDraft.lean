import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCallerContracts
import FormalRV.QParamSpecPPM.CitedLoopAssemblyProof
import FormalRV.QParamSpecPPM.CitedRunAllocationSummary

/-! Actual head-first controlled majority chain with retained leaf calls. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMajorityChain

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamPPM.ScopedCalls FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.CitedCallSemantics FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.Audit.Vanilla.CtrlDescend (shGadgetsCtl)
open ShorLocalCallees (context)

def cell : GExpr := .add (.var "base") (.mul (.lit 2) (.var "k"))
def args : List GExpr :=
  [cell, .add cell (.lit 1), .add cell (.lit 2), .var "__cw", .var "__anc"]

def sourceBody : Circ := .call "!ctl!MAJ" args MapExpr.idM
def targetBody : QParamPPMAST := .call "!ctl!MAJ" args MapExpr.idM
def source : Circ := .forRangeH "k" (.lit 0) (.var "n") sourceBody
def target : QParamPPMAST := .forRangeH "k" (.lit 0) (.var "n") targetBody

def gadget : GadgetDef := (shGadgetsCtl.find "!ctl!majChain").get (by qppm_kernel_rfl)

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

def inside : GExpr := mulIndex (loopOrdinal "k" (.lit 0)) (.lit 103)

def recordInside : Cursor :=
  ⟨.add (.lit 0) (.mul (.sub (.var "k") (.lit 0))
    (recordPitch "k" (.var "n") (summary inside).records)), []⟩

def leafGadget : GadgetDef := (shGadgetsCtl.find "!ctl!MAJ").get (by qppm_kernel_rfl)

def localRun : Circ := ScopedCallBoundary.sourceBody leafGadget args

noncomputable def allocation (dim D R M : Nat) :
    CitedAllocationSummary.Summary ((context dim D R M).cfgAt (.lit 0))
      recordInside (summary inside).out := by
  have shape : ScopedCheckedRun.target inside localRun = (summary inside).out := by
    qppm_kernel_rfl
  exact shape ▸ CitedAllocationSummary.run ((context dim D R M).cfgAt (.lit 0))
    recordInside inside localRun (by qppm_kernel_rfl)

noncomputable def layout (dim D R M : Nat) :
    LoopLayout ShorCompileStages.resolvedGs 126 ((context dim D R M).cfgAt (.lit 0))
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ "k" (.lit 0) (.var "n") targetBody :=
  CitedAllocationSummary.loopLayout (summary (.lit 0)) (.lit 103)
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
  CitedLoopDraft.assembleChecked true (layout dim D R M) (bodyDraft dim D R M)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)

#verify_clean body_pin
#verify_clean summary
#verify_clean allocation
#verify_clean layout
#verify_clean bodyDraft
#verify_clean draft

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMajorityChain

