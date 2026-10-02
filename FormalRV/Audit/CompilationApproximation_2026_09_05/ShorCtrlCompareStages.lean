import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCompareContracts
import FormalRV.QParamSpecPPM.CitedDraftEntry

/-! Actual masked-comparison preparation and retained majority stage. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCtrlCompare

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

def complement : GExpr := .sub (.pow (.lit 2) (.var "bits")) (.var "cst")

def args : List GExpr :=
  [.var "bits", .var "base", complement, .var "ctrl", .var "__cw", .var "__anc"]

def prepSource : Circ := .call "!ctl!prepMasked" args MapExpr.idM

def prepTarget : QParamPPMAST := .call "!ctl!prepMasked" args MapExpr.idM

def parameters (bits base cst ctrl flag control scratch : Nat) : VarEnv :=
  [("bits", bits), ("base", base), ("cst", cst), ("ctrl", ctrl), ("flag", flag),
    ("__cw", control), ("__anc", scratch)]

noncomputable def prepFirst (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 21 131
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) prepSource prepTarget :=
  CitedCallDraft.call (ShorControlledPrep.source_lookup .masked)
    (ShorControlledPrep.target_lookup .masked)
    ((CitedCallFrontend.localDraft (context dim D R M) 20 130
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0)
      (ScopedCallBoundary.sourceBody (ShorControlledPrep.gadget .masked) args)
      (ScopedCallBoundary.targetBody (ShorControlledPrep.targetGadget .masked)
        args (.lit 0))).get
      (by qppm_kernel_rfl))

noncomputable def majority (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 20 130
      (prepFirst dim D R M).after (prepFirst dim D R M).records (.lit 0)
      ShorCondAdd.majoritySource ShorCondAdd.majorityTarget :=
  CitedCallDraft.callWithEntryBodies
    (g := ShorMajorityChain.gadget) (pg := ShorMajorityChain.parentGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (ShorCarryCapacity.ascending ShorCarryCapacity.comparison dim D R M (.var "bits")
      (prepFirst dim D R M).after.next (prepFirst dim D R M).records.base
      (by qppm_kernel_rfl))
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)

#verify_clean prepFirst
#verify_clean majority

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCtrlCompare
