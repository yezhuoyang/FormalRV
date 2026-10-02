import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtractMiddle

/-! Actual multiplication subtraction, preserving its nested conditional-addition call. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtract

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

def tailCapacity (cmap : ToCirc.CMap) : ShorMaskedInstance.Capacity where
  sf := 19
  tf := 129
  cmap := cmap
  runScope := by intro op site; qppm_kernel_rfl
  skipScope := by intro site; qppm_kernel_rfl

noncomputable def prepLast (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedPacketDraft.Draft (context dim D R M) 22 132
      (middle dim D R M cmap).after (middle dim D R M cmap).records (.var "offset")
      prepSource prepTarget :=
  CitedPacketDraft.atEntry
    (ShorMaskedInstance.called (tailCapacity (middle dim D R M cmap).records.cmap)
      operands dim D R M (.var "offset")
      (middle dim D R M cmap).after.next (middle dim D R M cmap).records.base
      (by qppm_kernel_rfl) operand_hygiene
      (by exact of_decide_eq_true (by qppm_kernel_rfl)))
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)

def source : Circ := .seq prepSource (.seq adderSource prepSource)
def target : QParamPPMAST := .app prepTarget (.app adderTarget prepTarget)

attribute [local irreducible] prepFirst middle prepLast

noncomputable def draft (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedPacketDraft.Draft (context dim D R M) 24 134
      (prior dim D R M cmap).after (prior dim D R M cmap).records (.var "offset")
      source target :=
  CitedPacketDraft.seq (prepFirst dim D R M cmap)
    (CitedPacketDraft.seq (CitedPacketDraft.ofDraft (middle dim D R M cmap))
      (prepLast dim D R M cmap))

def additionSource : Circ := .call "!ctl!condAdd" prepArgs MapExpr.idM
def additionTarget : QParamPPMAST := .call "!ctl!condAdd" prepArgs MapExpr.idM

noncomputable def addition (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedPacketDraft.Draft (context dim D R M) 25 135
      (prior dim D R M cmap).after (prior dim D R M cmap).records (.var "offset")
      additionSource additionTarget :=
  CitedPacketDraft.callWithEntryBodies (g := ShorCondAdd.gadget)
    (pg := ShorCondAdd.targetGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (draft dim D R M cmap)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)

def parentArgs : List GExpr := ShorMultiplicationCompare.parentArgs
def parentSource : Circ := .call "!ctl!condSub" parentArgs MapExpr.idM
def parentTarget : QParamPPMAST := .call "!ctl!condSub" parentArgs MapExpr.idM

noncomputable def called (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedPacketDraft.Draft (context dim D R M) 26 136
      (prior dim D R M cmap).after (prior dim D R M cmap).records (.var "offset")
      parentSource parentTarget :=
  CitedPacketDraft.callWithEntryBodies (g := ShorModSubtract.gadget)
    (pg := ShorModSubtract.targetGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (addition dim D R M cmap)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)

theorem actual_call_pin :
    ShorModSubtract.parentSource.substE
      (ShorModAdd.caller.params.zip ShorMultiplication.addArgs) = parentSource := by
  qppm_kernel_rfl

theorem error_zero (dim D R M : Nat) (cmap : ToCirc.CMap) (env : VarEnv) :
    ((called dim D R M cmap).bounds env).error = 0 :=
  (called dim D R M cmap).error_zero (by qppm_kernel_rfl) env

#verify_clean tailCapacity
#verify_clean prepLast
#verify_clean draft
#verify_clean addition
#verify_clean called
#verify_clean actual_call_pin
#verify_clean error_zero

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtract
