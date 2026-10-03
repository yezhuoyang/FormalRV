import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModularFinal
import FormalRV.QParamSpecPPM.CitedPacketBranch

/-! Actual guarded modular-addition body assembled from its four retained children. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModular

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

def workSource : Circ := .seq ShorModAdd.parentSource
  (.seq ShorModCompare.parentSource
    (.seq ShorModSubtract.parentSource (.seq ShorModCtrlCompare.parentSource copySource)))

def workTarget : QParamPPMAST :=
  .app (.app ShorModAdd.parentTarget
    (.app ShorModCompare.parentTarget
      (.app ShorModSubtract.parentTarget ShorModCtrlCompare.parentTarget))) copyTarget

attribute [local irreducible] ShorModAdd.called ShorModCompare.called
  ShorModSubtract.called ShorModCtrlCompare.called copyFlag

noncomputable def work (dim D R M : Nat) :
    CitedPacketDraft.Draft (context dim D R M) 29 140
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) workSource workTarget :=
  CitedPacketDraft.seqFourRightSuffix
    (CitedPacketDraft.ofDraft (ShorModAdd.called dim D R M))
    (ShorModCompare.called dim D R M)
    (ShorModSubtract.called dim D R M)
    (ShorModCtrlCompare.called dim D R M)
    (CitedPacketDraft.ofDraft (copyFlag dim D R M))

def empty (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 29 140
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) .skip .nop :=
  CitedCallDraft.skip (context dim D R M) 28 139 ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0)

def guard : GPred := .isZero (.var "cst")
def source : Circ := .ite guard .skip workSource
def target : QParamPPMAST := .ite guard .nop workTarget

noncomputable def draft (dim D R M : Nat) :
    CitedPacketDraft.Draft (context dim D R M) 30 141
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) source target :=
  CitedPacketDraft.ite guard (CitedPacketDraft.ofDraft (empty dim D R M)) (work dim D R M)

def parentArgs : List GExpr :=
  [.var "bits", .var "base", .var "N", .var "cst", .var "ctrl", .var "flag",
    .var "__cw", .var "__anc"]

def parentSource : Circ := .call "!ctl!cAddModN" parentArgs MapExpr.idM
def parentTarget : QParamPPMAST := .call "!ctl!cAddModN" parentArgs MapExpr.idM

theorem source_body_pin :
    source = ScopedCallBoundary.sourceBody ShorModAdd.caller parentArgs := by
  qppm_kernel_rfl

theorem target_body_pin :
    target = ScopedCallBoundary.targetBody ShorModAdd.targetCaller parentArgs (.lit 0) := by
  qppm_kernel_rfl

noncomputable def called (dim D R M : Nat) :
    CitedPacketDraft.Draft (context dim D R M) 31 142
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) parentSource parentTarget :=
  CitedPacketDraft.callWithEntryBodies (g := ShorModAdd.caller) (pg := ShorModAdd.targetCaller)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (draft dim D R M)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) source_body_pin target_body_pin

theorem work_conditions (dim D R M bits base N cst ctrl flag control scratch : Nat)
    (hdata : base + 2 * bits < D)
    (hx : ctrl < D) (hf : flag < D) (hc : control < D) (hs : scratch < D)
    (hxf : ctrl ≠ flag) (hxc : ctrl ≠ control) (hfc : flag ≠ control) (hcs : control ≠ scratch)
    (hctrl : ctrl < base ∨ base + 2 * bits < ctrl)
    (hflag : flag < base ∨ base + 2 * bits < flag)
    (hcontrol : control < base ∨ base + 2 * bits < control)
    (hscratch : scratch < base ∨ base + 2 * bits < scratch)
    (hanc : D + 956 * bits + 63 ≤ R) (hrec : R + 2868 * bits + 189 ≤ M) (hfit : M < dim) :
    (work dim D R M).conditions (parameters bits base N cst ctrl flag control scratch) := by
  have h1a : D + 248 * bits ≤ R := by omega
  have h1r : R + 744 * bits ≤ M := by omega
  have h2a : D + 460 * bits + 21 ≤ R := by omega
  have h2r : R + 1380 * bits + 63 ≤ M := by omega
  have h3a : D + 708 * bits + 21 ≤ R := by omega
  have h3r : R + 2124 * bits + 63 ≤ M := by omega
  have h4a : D + 956 * bits + 42 ≤ R := by omega
  have h4r : R + 2868 * bits + 126 ≤ M := by omega
  have h1 := ShorModAdd.conditions dim D R M bits base N cst ctrl flag control scratch
    hdata hx hc hs hxc hcs hctrl hcontrol hscratch h1a h1r hfit
  have h2 := ShorModCompare.conditions dim D R M bits base N cst ctrl flag control scratch
    hdata hf hc hs hfc hcs hflag hcontrol hscratch h2a h2r hfit
  have h3 := ShorModSubtract.conditions dim D R M bits base N cst ctrl flag control scratch
    hdata hf hc hs hfc hcs hflag hcontrol hscratch h3a h3r hfit
  have h4 := ShorModCtrlCompare.conditions dim D R M bits base N cst ctrl flag control scratch
    hdata hf hc hs hx hxc hctrl hfc hcs hflag hcontrol hscratch h4a h4r hfit
  have h5 := copy_conditions dim D R M bits base N cst ctrl flag control scratch
    hx hf hc hxf hxc hfc hanc hrec hfit
  exact ⟨h1, h2, h3, h4, h5,
    ShorModCompare.first_boundary dim D R M bits base N cst ctrl flag control scratch,
    ShorModSubtract.previous_boundary dim D R M bits base N cst ctrl flag control scratch,
    ShorModCtrlCompare.previous_boundary dim D R M bits base N cst ctrl flag control scratch,
    previous_boundary dim D R M bits base N cst ctrl flag control scratch⟩

#verify_clean work
#verify_clean empty
#verify_clean draft
#verify_clean source_body_pin
#verify_clean target_body_pin
#verify_clean called
#verify_clean work_conditions

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModular
