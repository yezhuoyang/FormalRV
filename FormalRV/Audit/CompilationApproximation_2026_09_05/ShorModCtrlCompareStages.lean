import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModSubtractContracts
import FormalRV.QParamSpecPPM.CitedDraftEntry

/-! Actual masked-comparison preparation and retained majority stage. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModCtrlCompare

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

def complement : GExpr := .sub (.pow (.lit 2) (.var "bits")) (.var "cst")

def args : List GExpr :=
  [.var "bits", .var "base", complement, .var "ctrl", .var "__cw", .var "__anc"]

def prepSource : Circ := .call "!ctl!prepMasked" args MapExpr.idM

def prepTarget : QParamPPMAST := .call "!ctl!prepMasked" args MapExpr.idM

def parameters (bits base N cst ctrl flag control scratch : Nat) : VarEnv :=
  [("bits", bits), ("base", base), ("N", N), ("cst", cst), ("ctrl", ctrl), ("flag", flag),
    ("__cw", control), ("__anc", scratch)]

def prepCapacity (cmap : ToCirc.CMap) : ShorMaskedFamily.Capacity where
  sf := 20
  tf := 131
  cmap := cmap
  runScope := by intro role site; cases role <;> qppm_kernel_rfl
  skipScope := by intro site; qppm_kernel_rfl

def majorityCapacity (cmap : ToCirc.CMap) : ShorCarryCapacity.Capacity where
  sf := 19
  tf := 130
  cmap := cmap
  runScope := by intro kind site; cases kind <;> qppm_kernel_rfl
  leafScope := by intro kind site; cases kind <;> qppm_kernel_rfl

noncomputable def prepFirst (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 23 134
      (ShorModSubtract.called dim D R M).after (ShorModSubtract.called dim D R M).records
      (.lit 0) prepSource prepTarget :=
  CitedCallDraft.atEntry
    (ShorMaskedFamily.called (prepCapacity (ShorModSubtract.called dim D R M).records.cmap)
      .ctrl dim D R M complement (ShorModSubtract.called dim D R M).after.next
      (ShorModSubtract.called dim D R M).records.base
      (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl))
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)

noncomputable def majority (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 22 133
      (prepFirst dim D R M).after (prepFirst dim D R M).records (.lit 0)
      ShorCondAdd.majoritySource ShorCondAdd.majorityTarget :=
  CitedCallDraft.callWithEntryBodies
    (g := ShorMajorityChain.gadget) (pg := ShorMajorityChain.parentGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (ShorCarryCapacity.ascending (majorityCapacity (prepFirst dim D R M).records.cmap)
      dim D R M (.var "bits")
      (prepFirst dim D R M).after.next (prepFirst dim D R M).records.base
      (by qppm_kernel_rfl))
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)

#verify_clean prepCapacity
#verify_clean majorityCapacity
#verify_clean prepFirst
#verify_clean majority

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModCtrlCompare
