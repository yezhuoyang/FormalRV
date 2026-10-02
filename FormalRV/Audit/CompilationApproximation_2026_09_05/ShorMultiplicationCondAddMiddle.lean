import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationLeavesContracts

/-! Retained adder after multiplication's actual masked-preparation exit. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCondAdd

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

def args : List GExpr := ShorMultiplicationAdder.args

noncomputable def prepFirst (dim D R M : Nat) (cmap : ToCirc.CMap) :=
  ShorMultiplicationMasked.draft dim D R M cmap

def majoritySource : Circ := .call "!ctl!majChain" args MapExpr.idM
def majorityTarget : QParamPPMAST := .call "!ctl!majChain" args MapExpr.idM
def umaSource : Circ := .call "!ctl!umaChainRev" args MapExpr.idM
def umaTarget : QParamPPMAST := .call "!ctl!umaChainRev" args MapExpr.idM

noncomputable def majority (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedCallDraft.Draft (context dim D R M) 23 133
      (prepFirst dim D R M cmap).after (prepFirst dim D R M cmap).records (.var "offset")
      majoritySource majorityTarget :=
  CitedCallDraft.callWithEntryBodies
    (g := ShorMajorityChain.gadget) (pg := ShorMajorityChain.parentGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (ShorMultiplicationCarry.ascending (ShorMultiplicationCarry.standard
      (prepFirst dim D R M cmap).records.cmap) dim D R M (.var "offset") (.var "bits")
      (prepFirst dim D R M cmap).after.next (prepFirst dim D R M cmap).records.base
      (by qppm_kernel_rfl))
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)

noncomputable def unmajority (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedCallDraft.Draft (context dim D R M) 23 133
      (majority dim D R M cmap).after (majority dim D R M cmap).records (.var "offset")
      umaSource umaTarget :=
  CitedCallDraft.ofBackward
    (CitedBackwardDraft.callWithEntryBodies (g := ShorCarryChain.gadget .unmajority)
      (pg := ShorCarryChain.parentGadget .unmajority)
      (by qppm_kernel_rfl) (by qppm_kernel_rfl)
      (ShorMultiplicationCarry.descending
        (ShorMultiplicationCarry.standard (majority dim D R M cmap).records.cmap) .uma
        dim D R M (.var "offset") (.var "bits")
        (majority dim D R M cmap).after.next (majority dim D R M cmap).records.base
        (by qppm_kernel_rfl))
      (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl))

def adderSource : Circ := .call "!ctl!adder" args MapExpr.idM
def adderTarget : QParamPPMAST := .call "!ctl!adder" args MapExpr.idM

noncomputable def middle (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedCallDraft.Draft (context dim D R M) 25 135
      (prepFirst dim D R M cmap).after (prepFirst dim D R M cmap).records (.var "offset")
      adderSource adderTarget :=
  CitedCallDraft.callWithEntryBodies (g := ShorAdder.gadget) (pg := ShorAdder.targetGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (CitedCallDraft.seq (majority dim D R M cmap) (unmajority dim D R M cmap))
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)

#verify_clean prepFirst
#verify_clean majority
#verify_clean unmajority
#verify_clean middle

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCondAdd
