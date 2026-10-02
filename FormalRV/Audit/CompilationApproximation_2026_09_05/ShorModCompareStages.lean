import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantCallFamily
import FormalRV.QParamSpecPPM.CitedDraftEntry

/-! Actual constant-comparison preparation and retained majority stage. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModCompare

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

def complement : GExpr := .sub (.pow (.lit 2) (.var "bits")) (.var "N")

def args : List GExpr :=
  [.var "bits", .var "base", complement, .var "__cw", .var "__anc"]

def prepSource : Circ := .call "!ctl!prepConst" args MapExpr.idM

def prepTarget : QParamPPMAST := .call "!ctl!prepConst" args MapExpr.idM

def parameters (bits base N cst ctrl flag control scratch : Nat) : VarEnv :=
  [("bits", bits), ("base", base), ("N", N), ("cst", cst), ("ctrl", ctrl), ("flag", flag),
    ("__cw", control), ("__anc", scratch)]

def majorityCapacity : ShorCarryCapacity.Capacity where
  sf := 21
  tf := 131
  runScope := by intro kind site; cases kind <;> qppm_kernel_rfl
  leafScope := by intro kind site; cases kind <;> qppm_kernel_rfl

noncomputable def prepFirst (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 25 135
      (ShorModAdd.called dim D R M).after (ShorModAdd.called dim D R M).records
      (.lit 0) prepSource prepTarget :=
  CitedCallDraft.atEntry
    (ShorConstantFamily.called
      (ShorConstantFamily.comparisonPrefix (ShorModAdd.called dim D R M).records.cmap)
      dim D R M complement (ShorModAdd.called dim D R M).after.next
      (ShorModAdd.called dim D R M).records.base
      (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl))
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)

noncomputable def majority (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 24 134
      (prepFirst dim D R M).after (prepFirst dim D R M).records (.lit 0)
      ShorCondAdd.majoritySource ShorCondAdd.majorityTarget :=
  CitedCallDraft.callWithEntryBodies
    (g := ShorMajorityChain.gadget) (pg := ShorMajorityChain.parentGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (ShorCarryCapacity.ascending majorityCapacity dim D R M (.var "bits")
      (prepFirst dim D R M).after.next (prepFirst dim D R M).records.base
      (by qppm_kernel_rfl))
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)

#verify_clean majorityCapacity
#verify_clean prepFirst
#verify_clean majority

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModCompare
