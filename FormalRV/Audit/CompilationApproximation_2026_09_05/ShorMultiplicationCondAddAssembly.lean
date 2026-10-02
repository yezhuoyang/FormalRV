import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCondAddMiddle
import FormalRV.QParamSpecPPM.CitedPacketEntryTransport

/-! Actual multiplication conditional-addition body with all three retained child calls. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCondAdd

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

def prepArgs : List GExpr := ShorMaskedInstance.args ShorMultiplicationMasked.operands

def prepSource : Circ := .call "!ctl!prepMasked" prepArgs MapExpr.idM
def prepTarget : QParamPPMAST := .call "!ctl!prepMasked" prepArgs MapExpr.idM

def tailCapacity (cmap : ToCirc.CMap) : ShorMaskedInstance.Capacity where
  sf := 22
  tf := 132
  cmap := cmap
  runScope := by intro op site; qppm_kernel_rfl
  skipScope := by intro site; qppm_kernel_rfl

noncomputable def prepLast (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedPacketDraft.Draft (context dim D R M) 25 135
      (middle dim D R M cmap).after (middle dim D R M cmap).records (.var "offset")
      prepSource prepTarget :=
  CitedPacketDraft.atEntry
    (ShorMaskedInstance.called (tailCapacity (middle dim D R M cmap).records.cmap)
      ShorMultiplicationMasked.operands dim D R M (.var "offset")
      (middle dim D R M cmap).after.next (middle dim D R M cmap).records.base
      (by qppm_kernel_rfl) ShorMultiplicationMasked.operand_hygiene
      (by exact of_decide_eq_true (by qppm_kernel_rfl)))
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)

def source : Circ := .seq prepSource (.seq adderSource prepSource)
def target : QParamPPMAST := .app prepTarget (.app adderTarget prepTarget)

attribute [local irreducible] prepFirst middle prepLast

noncomputable def draft (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedPacketDraft.Draft (context dim D R M) 27 137
      ⟨.var "site", []⟩ ⟨.var "record", cmap⟩ (.var "offset") source target :=
  CitedPacketDraft.seq (prepFirst dim D R M cmap)
    (CitedPacketDraft.seq (CitedPacketDraft.ofDraft (middle dim D R M cmap))
      (prepLast dim D R M cmap))

def parentSource : Circ := .call "!ctl!condAdd" prepArgs MapExpr.idM
def parentTarget : QParamPPMAST := .call "!ctl!condAdd" prepArgs MapExpr.idM

noncomputable def called (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedPacketDraft.Draft (context dim D R M) 28 138
      ⟨.var "site", []⟩ ⟨.var "record", cmap⟩ (.var "offset") parentSource parentTarget :=
  CitedPacketDraft.callWithEntryBodies (g := ShorModAdd.gadget) (pg := ShorModAdd.targetGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (draft dim D R M cmap)
    rfl rfl (by qppm_kernel_rfl) (by qppm_kernel_rfl)

theorem actual_call_pin :
    ShorModAdd.parentSource.substE
      (ShorModAdd.caller.params.zip ShorMultiplication.addArgs) = parentSource := by
  qppm_kernel_rfl

theorem error_zero (dim D R M : Nat) (cmap : ToCirc.CMap) (env : VarEnv) :
    ((called dim D R M cmap).bounds env).error = 0 :=
  (called dim D R M cmap).error_zero (by qppm_kernel_rfl) env

#verify_clean tailCapacity
#verify_clean prepLast
#verify_clean draft
#verify_clean called
#verify_clean actual_call_pin
#verify_clean error_zero

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCondAdd
