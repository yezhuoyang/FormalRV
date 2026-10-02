import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCondAddContracts
import FormalRV.QParamSpecPPM.CitedDraftEntry

/-! Actual complement-constant preparation and checked reuse of the conditional adder stage. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCondSub

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

def complement : GExpr := .sub (.pow (.lit 2) (.var "bits")) (.var "N")

def args : List GExpr :=
  [.var "bits", .var "base", complement, .var "flag", .var "__cw", .var "__anc"]

def prepSource : Circ := .call "!ctl!prepMasked" args MapExpr.idM

def prepTarget : QParamPPMAST := .call "!ctl!prepMasked" args MapExpr.idM

def parameters (bits base N flag control scratch : Nat) : VarEnv :=
  [("bits", bits), ("base", base), ("N", N), ("flag", flag),
    ("__cw", control), ("__anc", scratch)]

noncomputable def prepFirst (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 21 131
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) prepSource prepTarget :=
  CitedCallDraft.call (ShorControlledPrep.source_lookup .masked)
    (ShorControlledPrep.target_lookup .masked)
    ((CitedCallFrontend.localDraft (context dim D R M) 20 130
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0)
      (ScopedCallBoundary.sourceBody (ShorControlledPrep.gadget .masked) args)
      (ScopedCallBoundary.targetBody (ShorControlledPrep.targetGadget .masked) args (.lit 0))).get
      (by qppm_kernel_rfl))

noncomputable def middle (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 20 130
      (prepFirst dim D R M).after (prepFirst dim D R M).records (.lit 0)
      ShorCondAdd.adderSource ShorCondAdd.adderTarget :=
  CitedCallDraft.atEntry (ShorCondAdd.middle dim D R M)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)

#verify_clean prepFirst
#verify_clean middle

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCondSub
