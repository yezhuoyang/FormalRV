import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMajorityContracts

/-! The retained descending carry chain at the actual ascending chain's exit positions. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorAdderTail

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamPPM.ScopedCalls FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.CitedCallSemantics FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.Audit.Vanilla.CtrlDescend (shGadgetsCtl)
open ShorLocalCallees (context)

def entrySite : GExpr := .mul (.sub (.var "n") (.lit 0)) (.lit 103)

def entryRecord : GExpr := .add (.lit 0) (.mul (.sub (.var "n") (.lit 0))
  (recordPitch "k" (.var "n") (ShorMajorityChain.summary ShorMajorityChain.inside).records))

def inside : GExpr := addIndex entrySite (mulIndex (.var "k") (.lit 103))

def recordInside : Cursor :=
  ⟨.add entryRecord (.mul (.var "k")
    (recordPitch "k" (.var "n") (ShorCarryChain.summary .unmajority inside).records)), []⟩

def leafGadget : GadgetDef := (shGadgetsCtl.find "!ctl!UMA").get (by qppm_kernel_rfl)

def localRun : Circ := ScopedCallBoundary.sourceBody leafGadget ShorCarryChain.args

noncomputable def allocation (dim D R M : Nat) :
    CitedAllocationSummary.Summary ((context dim D R M).cfgAt (.lit 0))
      recordInside (ShorCarryChain.summary .unmajority inside).out := by
  have shape : ScopedCheckedRun.target inside localRun =
      (ShorCarryChain.summary .unmajority inside).out := by qppm_kernel_rfl
  exact shape ▸ CitedAllocationSummary.run ((context dim D R M).cfgAt (.lit 0))
    recordInside inside localRun (by qppm_kernel_rfl)

noncomputable def layout (dim D R M : Nat) :
    DownLayout ShorCompileStages.resolvedGs 126 ((context dim D R M).cfgAt (.lit 0))
      ⟨entrySite, []⟩ ⟨entryRecord, []⟩ "k" (.var "n")
      (ShorCarryChain.targetBody .unmajority) :=
  CitedAllocationSummary.downLayout (ShorCarryChain.summary .unmajority (.lit 0)) (.lit 103)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (ShorCarryChain.summary .unmajority inside)
    (by qppm_kernel_rfl) (allocation dim D R M)

noncomputable def bodyDraft (dim D R M : Nat) :
    CitedBackwardDraft.Draft (context dim D R M) 16 126
      (layout dim D R M).inside (layout dim D R M).recordInside (.lit 0)
      (ShorCarryChain.sourceBody .unmajority) (ShorCarryChain.targetBody .unmajority) :=
  (CitedBackwardFrontend.build (context dim D R M)
    (CitedBackwardFrontend.localBodies (context dim D R M))
    (CitedBackwardFrontend.catalog (context dim D R M) []) 16 126
    (layout dim D R M).inside (layout dim D R M).recordInside (.lit 0)
    (ShorCarryChain.sourceBody .unmajority) (ShorCarryChain.targetBody .unmajority)).get
      (by qppm_kernel_rfl)

noncomputable def draft (dim D R M : Nat) :
    CitedBackwardDraft.Draft (context dim D R M) 17 127
      ⟨entrySite, []⟩ ⟨entryRecord, []⟩ (.lit 0)
      (ShorCarryChain.source .unmajority) (ShorCarryChain.target .unmajority) :=
  CitedBackwardDraft.forRangeDown (layout dim D R M) (bodyDraft dim D R M)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (fun env ↦ R + entryRecord.eval env []) (fun _ ↦ 309)

noncomputable def called (dim D R M : Nat) :
    CitedBackwardDraft.Draft (context dim D R M) 18 128
      ⟨entrySite, []⟩ ⟨entryRecord, []⟩ (.lit 0)
      (ShorCarryChain.parentSource .unmajority) (ShorCarryChain.parentTarget .unmajority) :=
  CitedBackwardDraft.call (g := ShorCarryChain.gadget .unmajority)
    (pg := ShorCarryChain.parentGadget .unmajority)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (draft dim D R M)

#verify_clean allocation
#verify_clean layout
#verify_clean bodyDraft
#verify_clean draft
#verify_clean called

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorAdderTail
