import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtractContracts

/-! Complement-masked comparison at multiplication's actual subtraction exit. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCtrlCompare

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

def operands : ShorMaskedInstance.Operands :=
  { ShorMultiplicationMasked.operands with
    value := .sub (.pow (.lit 2) (.var "bits")) ShorMultiplicationMasked.operands.value }

theorem operand_hygiene : ShorMaskedInstance.Hygiene operands := by
  simp [ShorMaskedInstance.Hygiene, ShorMaskedInstance.args, operands,
    ShorMultiplicationMasked.operands, FormalRV.Symbolic.NExpr.freeVars]

def args : List GExpr := ShorMaskedInstance.args operands
def prepSource : Circ := .call "!ctl!prepMasked" args MapExpr.idM
def prepTarget : QParamPPMAST := .call "!ctl!prepMasked" args MapExpr.idM

noncomputable def prior (dim D R M : Nat) (cmap : ToCirc.CMap) :=
  ShorMultiplicationSubtract.called dim D R M cmap

def prepCapacity (cmap : ToCirc.CMap) : ShorMaskedInstance.Capacity where
  sf := 20
  tf := 131
  cmap := cmap
  runScope := by intro op site; qppm_kernel_rfl
  skipScope := by intro site; qppm_kernel_rfl

def majorityCapacity (cmap : ToCirc.CMap) : ShorMultiplicationCarry.Capacity where
  sf := 19
  tf := 130
  cmap := cmap
  runScope := by intro kind site; cases kind <;> qppm_kernel_rfl
  leafScope := by intro kind site; cases kind <;> qppm_kernel_rfl

noncomputable def prepFirst (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedPacketDraft.Draft (context dim D R M) 23 134
      (prior dim D R M cmap).after (prior dim D R M cmap).records
      (.var "offset") prepSource prepTarget :=
  CitedPacketDraft.atEntry
    (ShorMaskedInstance.called (prepCapacity (prior dim D R M cmap).records.cmap)
      operands dim D R M (.var "offset")
      (prior dim D R M cmap).after.next (prior dim D R M cmap).records.base
      (by qppm_kernel_rfl) operand_hygiene
      (by exact of_decide_eq_true (by qppm_kernel_rfl)))
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)

noncomputable def majority (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedCallDraft.Draft (context dim D R M) 22 133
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

#verify_clean operand_hygiene
#verify_clean prior
#verify_clean prepCapacity
#verify_clean majorityCapacity
#verify_clean prepFirst
#verify_clean majority

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCtrlCompare
