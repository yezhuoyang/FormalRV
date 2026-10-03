import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModCtrlCompareConditions

/-! Controlled carry-to-flag copy and retained inverse-majority at their actual entries. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModCtrlCompare

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

def copySource : Circ :=
  .CCX (.var "__cw") (.add (.var "base") (.mul (.lit 2) (.var "bits"))) (.var "flag")

def compiledParent : PPMGadget :=
  (ShorCompileStages.resolvedGs.find? (fun g ↦ g.name == "!ctl!ctrlCompare")).get
    (by qppm_kernel_rfl)

def copyTarget : QParamPPMAST :=
  (match compiledParent.body with
    | .app _ (.app _ (.app (.app block _) _)) => some block
    | _ => none).get (by qppm_kernel_rfl)

noncomputable def copyFlag (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 21 131
      (majority dim D R M).after (majority dim D R M).records (.lit 0)
      copySource copyTarget :=
  (CitedCallFrontend.localDraft (context dim D R M) 21 131
    (majority dim D R M).after (majority dim D R M).records (.lit 0)
    copySource copyTarget).get (by qppm_kernel_rfl)

def inverseSource : Circ := .call "!ctl!majChainInv" ShorCondAdd.carryArgs MapExpr.idM

def inverseTarget : QParamPPMAST :=
  .call "!ctl!majChainInv" ShorCondAdd.carryArgs MapExpr.idM

def inverseCapacity (cmap : ToCirc.CMap) : ShorCarryCapacity.Capacity where
  sf := 17
  tf := 128
  cmap := cmap
  runScope := by intro kind site; cases kind <;> qppm_kernel_rfl
  leafScope := by intro kind site; cases kind <;> qppm_kernel_rfl

noncomputable def inverse (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 20 131
      (copyFlag dim D R M).after (copyFlag dim D R M).records (.lit 0)
      inverseSource inverseTarget :=
  CitedCallDraft.ofBackward
    (CitedBackwardDraft.callWithEntryBodies (g := ShorCarryChain.gadget .inverse)
      (pg := ShorCarryChain.parentGadget .inverse)
      (by qppm_kernel_rfl) (by qppm_kernel_rfl)
      (ShorCarryCapacity.descending
        (inverseCapacity (copyFlag dim D R M).records.cmap) .majInv dim D R M
        (.var "bits")
        (copyFlag dim D R M).after.next (copyFlag dim D R M).records.base
        (by qppm_kernel_rfl))
      (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl))

#verify_clean copyFlag
#verify_clean inverseCapacity
#verify_clean inverse

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModCtrlCompare
