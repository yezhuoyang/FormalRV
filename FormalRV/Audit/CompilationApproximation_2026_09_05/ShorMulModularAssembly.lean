import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulModularFinal
import FormalRV.QParamSpecPPM.CitedPacketBranch

/-! The guarded modular-addition call with multiplication's actual operands and entry. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationModular

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)
open ShorMultiplicationMasked (parameters)

def workSource : Circ := .seq ShorMultiplicationCondAdd.parentSource
  (.seq ShorMultiplicationCompare.parentSource
    (.seq ShorMultiplicationSubtract.parentSource
      (.seq ShorMultiplicationCtrlCompare.parentSource copySource)))

def workTarget : QParamPPMAST := .app (.app ShorMultiplicationCondAdd.parentTarget
  (.app ShorMultiplicationCompare.parentTarget
    (.app ShorMultiplicationSubtract.parentTarget ShorMultiplicationCtrlCompare.parentTarget)))
  copyTarget

attribute [local irreducible] ShorMultiplicationCondAdd.called ShorMultiplicationCompare.called
  ShorMultiplicationSubtract.called ShorMultiplicationCtrlCompare.called copyFlag

noncomputable def work (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedPacketDraft.Draft (context dim D R M) 29 140
      ⟨.var "site", []⟩ ⟨.var "record", cmap⟩ (.var "offset") workSource workTarget :=
  CitedPacketDraft.seqFourRightSuffix (ShorMultiplicationCondAdd.called dim D R M cmap)
    (ShorMultiplicationCompare.called dim D R M cmap)
    (ShorMultiplicationSubtract.called dim D R M cmap)
    (ShorMultiplicationCtrlCompare.called dim D R M cmap)
    (copyFlag dim D R M cmap)

def empty (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedCallDraft.Draft (context dim D R M) 29 140
      ⟨.var "site", []⟩ ⟨.var "record", cmap⟩ (.var "offset") .skip .nop :=
  CitedCallDraft.skip (context dim D R M) 28 139
    ⟨.var "site", []⟩ ⟨.var "record", cmap⟩ (.var "offset")

def guard : GPred := .isZero ShorMultiplicationMasked.operands.value

def source : Circ := .ite guard .skip workSource

def target : QParamPPMAST := .ite guard .nop workTarget

noncomputable def draft (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedPacketDraft.Draft (context dim D R M) 30 141
      ⟨.var "site", []⟩ ⟨.var "record", cmap⟩ (.var "offset") source target :=
  CitedPacketDraft.ite guard (CitedPacketDraft.ofDraft (empty dim D R M cmap))
    (work dim D R M cmap)

theorem source_body_pin :
    source = ScopedCallBoundary.sourceBody ShorModAdd.caller ShorMultiplication.addArgs := by
  qppm_kernel_rfl

theorem target_body_pin :
    target = ScopedCallBoundary.targetBody ShorModAdd.targetCaller
      ShorMultiplication.addArgs (.var "site") := by
  qppm_kernel_rfl

noncomputable def called (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedPacketDraft.Draft (context dim D R M) 31 142
      ⟨.var "site", []⟩ ⟨.var "record", cmap⟩ (.var "offset")
      ShorMultiplication.addSource ShorMultiplication.addTarget :=
  CitedPacketDraft.callWithEntryBodies (g := ShorModAdd.caller) (pg := ShorModAdd.targetCaller)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (draft dim D R M cmap)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) source_body_pin target_body_pin

#verify_clean work
#verify_clean empty
#verify_clean draft
#verify_clean source_body_pin
#verify_clean target_body_pin
#verify_clean called

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationModular
