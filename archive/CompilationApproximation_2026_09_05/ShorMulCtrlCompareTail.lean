import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulCtrlCompareStages

/-! The multiplication comparison's flag copy and inverse carry at exact preceding entries. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCtrlCompare

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

def copySource : Circ :=
  .CCX (.var "__cw") (.add (.lit 2) (.mul (.lit 2) (.var "bits"))) (.lit 1)

def copyTarget : QParamPPMAST :=
  ShorModCtrlCompare.copyTarget.substEWithAvoid [] [("base", .lit 2), ("flag", .lit 1)]

noncomputable def copyFlag (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedCallDraft.Draft (context dim D R M) 21 131
      (majority dim D R M cmap).after (majority dim D R M cmap).records (.var "offset")
      copySource copyTarget :=
  (CitedCallFrontend.localDraft (context dim D R M) 21 131
    (majority dim D R M cmap).after (majority dim D R M cmap).records (.var "offset")
    copySource copyTarget).get (by qppm_kernel_rfl)

def inverseSource : Circ := .call "!ctl!majChainInv" ShorMultiplicationAdder.args MapExpr.idM

def inverseTarget : QParamPPMAST :=
  .call "!ctl!majChainInv" ShorMultiplicationAdder.args MapExpr.idM

def inverseCapacity (cmap : ToCirc.CMap) : ShorMultiplicationCarry.Capacity where
  sf := 17
  tf := 128
  cmap := cmap
  runScope := by intro kind site; cases kind <;> qppm_kernel_rfl
  leafScope := by intro kind site; cases kind <;> qppm_kernel_rfl

noncomputable def inverse (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedCallDraft.Draft (context dim D R M) 20 131
      (copyFlag dim D R M cmap).after (copyFlag dim D R M cmap).records (.var "offset")
      inverseSource inverseTarget :=
  CitedCallDraft.ofBackward
    (CitedBackwardDraft.callWithEntryBodies (g := ShorCarryChain.gadget .inverse)
      (pg := ShorCarryChain.parentGadget .inverse)
      (by qppm_kernel_rfl) (by qppm_kernel_rfl)
      (ShorMultiplicationCarry.descending
        (inverseCapacity (copyFlag dim D R M cmap).records.cmap) .majInv dim D R M
        (.var "offset") (.var "bits")
        (copyFlag dim D R M cmap).after.next (copyFlag dim D R M cmap).records.base
        (by qppm_kernel_rfl))
      (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl))

def tailCapacity (cmap : ToCirc.CMap) : ShorMaskedInstance.Capacity where
  sf := 17
  tf := 129
  cmap := cmap
  runScope := by intro op site; qppm_kernel_rfl
  skipScope := by intro site; qppm_kernel_rfl

noncomputable def prepLast (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedPacketDraft.Draft (context dim D R M) 20 132
      (inverse dim D R M cmap).after (inverse dim D R M cmap).records (.var "offset")
      prepSource prepTarget :=
  CitedPacketDraft.atEntry
    (ShorMaskedInstance.called
      (tailCapacity (inverse dim D R M cmap).records.cmap)
      operands dim D R M (.var "offset")
      (inverse dim D R M cmap).after.next (inverse dim D R M cmap).records.base
      (by qppm_kernel_rfl) operand_hygiene
      (by exact of_decide_eq_true (by qppm_kernel_rfl)))
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)

#verify_clean copyFlag
#verify_clean inverseCapacity
#verify_clean inverse
#verify_clean tailCapacity
#verify_clean prepLast

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCtrlCompare
