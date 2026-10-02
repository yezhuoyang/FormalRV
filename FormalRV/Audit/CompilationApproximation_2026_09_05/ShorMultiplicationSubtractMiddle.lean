import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtractPreparation

/-! The retained base-two adder at subtraction's actual preparation exit. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtract

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

def carryCapacity (cmap : ToCirc.CMap) : ShorMultiplicationCarry.Capacity where
  sf := 17
  tf := 127
  cmap := cmap
  runScope := by intro kind site; cases kind <;> qppm_kernel_rfl
  leafScope := by intro kind site; cases kind <;> qppm_kernel_rfl

noncomputable def majority (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedCallDraft.Draft (context dim D R M) 20 130
      (prepFirst dim D R M cmap).after (prepFirst dim D R M cmap).records (.var "offset")
      ShorMultiplicationAdder.majoritySource ShorMultiplicationAdder.majorityTarget :=
  CitedCallDraft.callWithEntryBodies
    (g := ShorMajorityChain.gadget) (pg := ShorMajorityChain.parentGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (ShorMultiplicationCarry.ascending (carryCapacity (prepFirst dim D R M cmap).records.cmap)
      dim D R M (.var "offset") (.var "bits")
      (prepFirst dim D R M cmap).after.next (prepFirst dim D R M cmap).records.base
      (by qppm_kernel_rfl))
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)

noncomputable def unmajority (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedCallDraft.Draft (context dim D R M) 20 130
      (majority dim D R M cmap).after (majority dim D R M cmap).records (.var "offset")
      ShorMultiplicationAdder.umaSource ShorMultiplicationAdder.umaTarget :=
  CitedCallDraft.ofBackward
    (CitedBackwardDraft.callWithEntryBodies (g := ShorCarryChain.gadget .unmajority)
      (pg := ShorCarryChain.parentGadget .unmajority)
      (by qppm_kernel_rfl) (by qppm_kernel_rfl)
      (ShorMultiplicationCarry.descending
        (carryCapacity (majority dim D R M cmap).records.cmap) .uma dim D R M
        (.var "offset") (.var "bits")
        (majority dim D R M cmap).after.next (majority dim D R M cmap).records.base
        (by qppm_kernel_rfl))
      (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl))

def adderSource : Circ := .call "!ctl!adder" ShorMultiplicationAdder.args MapExpr.idM
def adderTarget : QParamPPMAST := .call "!ctl!adder" ShorMultiplicationAdder.args MapExpr.idM

noncomputable def middle (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedCallDraft.Draft (context dim D R M) 22 132
      (prepFirst dim D R M cmap).after (prepFirst dim D R M cmap).records (.var "offset")
      adderSource adderTarget :=
  CitedCallDraft.callWithEntryBodies (g := ShorAdder.gadget) (pg := ShorAdder.targetGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (CitedCallDraft.seq (majority dim D R M cmap) (unmajority dim D R M cmap))
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)

#verify_clean carryCapacity
#verify_clean majority
#verify_clean unmajority
#verify_clean middle

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtract
