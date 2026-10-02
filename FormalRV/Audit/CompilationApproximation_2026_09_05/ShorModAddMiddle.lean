import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModAddPreparation
import FormalRV.QParamSpecPPM.CitedCallBodyTransport

/-! The actual adder call with bits substituted for n, after masked preparation. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModAdd

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

def carryCapacity : ShorCarryCapacity.Capacity where
  sf := 20
  tf := 130
  runScope := by intro kind site; cases kind <;> qppm_kernel_rfl
  leafScope := by intro kind site; cases kind <;> qppm_kernel_rfl

def carryArgs : List GExpr := [.var "bits", .var "base", .var "__cw", .var "__anc"]

def majoritySource : Circ := .call "!ctl!majChain" carryArgs MapExpr.idM
def majorityTarget : QParamPPMAST := .call "!ctl!majChain" carryArgs MapExpr.idM
def umaSource : Circ := .call "!ctl!umaChainRev" carryArgs MapExpr.idM
def umaTarget : QParamPPMAST := .call "!ctl!umaChainRev" carryArgs MapExpr.idM

noncomputable def majority (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 23 133
      (prepFirst dim D R M).after (prepFirst dim D R M).records (.lit 0)
      majoritySource majorityTarget :=
  CitedCallDraft.callWithEntryBodies
    (g := ShorMajorityChain.gadget) (pg := ShorMajorityChain.parentGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (ShorCarryCapacity.ascending carryCapacity dim D R M (.var "bits")
      (prepFirst dim D R M).after.next (prepFirst dim D R M).records.base
      (by qppm_kernel_rfl))
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)

noncomputable def unmajority (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 23 133
      (majority dim D R M).after (majority dim D R M).records (.lit 0)
      umaSource umaTarget :=
  CitedCallDraft.ofBackward
    (CitedBackwardDraft.callWithEntryBodies (g := ShorCarryChain.gadget .unmajority)
      (pg := ShorCarryChain.parentGadget .unmajority)
      (by qppm_kernel_rfl) (by qppm_kernel_rfl)
      (ShorCarryCapacity.descending carryCapacity .uma dim D R M (.var "bits")
        (majority dim D R M).after.next (majority dim D R M).records.base
        (by qppm_kernel_rfl))
      (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl))

def adderSource : Circ := .call "!ctl!adder" carryArgs MapExpr.idM
def adderTarget : QParamPPMAST := .call "!ctl!adder" carryArgs MapExpr.idM

noncomputable def middle (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 25 135
      (prepFirst dim D R M).after (prepFirst dim D R M).records (.lit 0)
      adderSource adderTarget :=
  CitedCallDraft.callWithEntryBodies (g := ShorAdder.gadget) (pg := ShorAdder.targetGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (CitedCallDraft.seq (majority dim D R M) (unmajority dim D R M))
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)

#verify_clean carryCapacity
#verify_clean majority
#verify_clean unmajority
#verify_clean middle

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModAdd
