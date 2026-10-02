import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorParentContracts

/-! Shared retained-call construction for the two descending controlled carry chains.
The local backward producer supplies preservation of previous private records. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCarryChain

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamPPM.ScopedCalls FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.CitedCallSemantics FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.Audit.Vanilla.CtrlDescend (shGadgetsCtl)
open ShorLocalCallees (context)

inductive Kind where
  | inverse | unmajority

def leafName : Kind → String
  | .inverse => "!ctl!MAJinv"
  | .unmajority => "!ctl!UMA"

def parentName : Kind → String
  | .inverse => "!ctl!majChainInv"
  | .unmajority => "!ctl!umaChainRev"

def cell : GExpr := .add (.var "base") (.mul (.lit 2) (.var "k"))
def args : List GExpr :=
  [cell, .add cell (.lit 1), .add cell (.lit 2), .var "__cw", .var "__anc"]

def sourceBody (kind : Kind) : Circ := .call (leafName kind) args MapExpr.idM
def targetBody (kind : Kind) : QParamPPMAST := .call (leafName kind) args MapExpr.idM
def source (kind : Kind) : Circ := .forRangeDown "k" (.var "n") (sourceBody kind)
def target (kind : Kind) : QParamPPMAST := .forRangeDown "k" (.var "n") (targetBody kind)

def gadget (kind : Kind) : GadgetDef :=
  (shGadgetsCtl.find (parentName kind)).get (by cases kind <;> qppm_kernel_rfl)

theorem body_pin (kind : Kind) : (gadget kind).body = source kind := by
  cases kind <;> qppm_kernel_rfl

def scopedLeaf (kind : Kind) (site : GExpr) : QParamPPMAST × GExpr × AMap :=
  (inlineAt ShorCompileStages.resolvedGs 126 site [] (targetBody kind)).get
    (by cases kind <;> qppm_kernel_rfl)

def summary (kind : Kind) (site : GExpr) :
    CitedScopeSummary.Summary ShorCompileStages.resolvedGs 126 ⟨site, []⟩ (targetBody kind) where
  out := (scopedLeaf kind site).1
  after := ⟨(scopedLeaf kind site).2.1, (scopedLeaf kind site).2.2⟩
  records := mWidth (scopedLeaf kind site).1
  scope := by cases kind <;> qppm_kernel_rfl
  width := rfl

def inside : GExpr := mulIndex (.var "k") (.lit 103)

def recordInside (kind : Kind) : Cursor :=
  ⟨.add (.lit 0) (.mul (.var "k")
    (recordPitch "k" (.var "n") (summary kind inside).records)), []⟩

def allocated (kind : Kind) (D R M : Nat) : Circ × GExpr × CMap :=
  (allocCircAt (.lit D) (.lit R) (.lit M) (.lit 0)
    (recordInside kind).base [] (summary kind inside).out).get
      (by cases kind <;> qppm_kernel_rfl)

def allocation (kind : Kind) (dim D R M : Nat) :
    CitedAllocationSummary.Summary ((context dim D R M).cfgAt (.lit 0))
      (recordInside kind) (summary kind inside).out where
  circ := (allocated kind D R M).1
  after := ⟨(allocated kind D R M).2.1, (allocated kind D R M).2.2⟩
  allocation := by cases kind <;> qppm_kernel_rfl

def layout (kind : Kind) (dim D R M : Nat) :
    DownLayout ShorCompileStages.resolvedGs 126 ((context dim D R M).cfgAt (.lit 0))
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ "k" (.var "n") (targetBody kind) :=
  CitedAllocationSummary.downLayout (summary kind (.lit 0)) (.lit 103)
    (by cases kind <;> qppm_kernel_rfl) (by qppm_kernel_rfl) (summary kind inside)
    (by cases kind <;> qppm_kernel_rfl) (allocation kind dim D R M)

noncomputable def bodyDraft (kind : Kind) (dim D R M : Nat) :
    CitedBackwardDraft.Draft (context dim D R M) 16 126
      (layout kind dim D R M).inside (layout kind dim D R M).recordInside (.lit 0)
      (sourceBody kind) (targetBody kind) :=
  (CitedBackwardFrontend.build (context dim D R M)
    (CitedBackwardFrontend.localBodies (context dim D R M))
    (CitedBackwardFrontend.catalog (context dim D R M) []) 16 126
    (layout kind dim D R M).inside (layout kind dim D R M).recordInside (.lit 0)
    (sourceBody kind) (targetBody kind)).get (by cases kind <;> qppm_kernel_rfl)

noncomputable def draft (kind : Kind) (dim D R M : Nat) :
    CitedBackwardDraft.Draft (context dim D R M) 17 127
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) (source kind) (target kind) :=
  CitedBackwardDraft.forRangeDown (layout kind dim D R M) (bodyDraft kind dim D R M)
    (by cases kind <;> qppm_kernel_rfl) (by cases kind <;> qppm_kernel_rfl)
    (fun _ ↦ R) (fun _ ↦ 309)

#verify_clean body_pin
#verify_clean summary
#verify_clean allocation
#verify_clean layout
#verify_clean bodyDraft
#verify_clean draft

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCarryChain
