import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCondAddContracts

/-! Constant preparation and majority at the actual multiplication comparison entry. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCompare

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

def args : List GExpr := ShorConstantInstance.args ShorMultiplicationConstant.operands

def prepSource : Circ := .call "!ctl!prepConst" args MapExpr.idM
def prepTarget : QParamPPMAST := .call "!ctl!prepConst" args MapExpr.idM

noncomputable def prior (dim D R M : Nat) (cmap : ToCirc.CMap) :=
  ShorMultiplicationCondAdd.called dim D R M cmap

def majorityCapacity (cmap : ToCirc.CMap) : ShorMultiplicationCarry.Capacity where
  sf := 21
  tf := 131
  cmap := cmap
  runScope := by intro kind site; cases kind <;> qppm_kernel_rfl
  leafScope := by intro kind site; cases kind <;> qppm_kernel_rfl

noncomputable def prepFirst (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedPacketDraft.Draft (context dim D R M) 25 135
      (prior dim D R M cmap).after (prior dim D R M cmap).records
      (.var "offset") prepSource prepTarget :=
  CitedPacketDraft.atEntry
    (ShorConstantInstance.called
      (ShorConstantInstance.comparisonPrefix (prior dim D R M cmap).records.cmap)
      ShorMultiplicationConstant.operands dim D R M (.var "offset")
      (prior dim D R M cmap).after.next (prior dim D R M cmap).records.base
      (by qppm_kernel_rfl) ShorMultiplicationConstant.operand_hygiene
      (by exact of_decide_eq_true (by qppm_kernel_rfl)))
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)

noncomputable def majority (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedCallDraft.Draft (context dim D R M) 24 134
      (prepFirst dim D R M cmap).after (prepFirst dim D R M cmap).records (.var "offset")
      ShorMultiplicationAdder.majoritySource ShorMultiplicationAdder.majorityTarget :=
  CitedCallDraft.callWithEntryBodies
    (g := ShorMajorityChain.gadget) (pg := ShorMajorityChain.parentGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (ShorMultiplicationCarry.ascending (majorityCapacity (prepFirst dim D R M cmap).records.cmap)
      dim D R M (.var "offset") (.var "bits")
      (prepFirst dim D R M cmap).after.next (prepFirst dim D R M cmap).records.base
      (by qppm_kernel_rfl))
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)

#verify_clean prior
#verify_clean majorityCapacity
#verify_clean prepFirst
#verify_clean majority

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCompare
