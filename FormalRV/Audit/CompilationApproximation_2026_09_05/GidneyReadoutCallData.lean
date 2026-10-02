import FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutLayout

/-! Link the actual readout definitions at a retained call. The compiler library contains
raw compiler output; the separately parsed saved library supplies the target artifact. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutCallData

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open GidneyReadoutProduction

def sourceG (xBasis : Bool) : GadgetDef := if xBasis then mx_source else mz_source

def savedG (xBasis : Bool) : PPMGadget := if xBasis then mx_target else mz_target

def rawG (xBasis : Bool) : PPMGadget :=
  ⟨(sourceG xBasis).name, (sourceG xBasis).params,
    (Circ.toQParamPPMAST (sourceG xBasis).body).get (by cases xBasis <;> qppm_kernel_rfl)⟩

def resolvedG (xBasis : Bool) : PPMGadgetEnv :=
  (Synthesis.resolveGadgets Synthesis.truncate [rawG xBasis]).get
    (by cases xBasis <;> qppm_kernel_rfl)

def args : List GExpr := [.var "W",.var "base",.var "stride",.var "cb"]

def sourceCall (xBasis : Bool) : Circ := .call (sourceG xBasis).name args MapExpr.idM

def savedCall (xBasis : Bool) : QParamPPMAST := .call (savedG xBasis).name args MapExpr.idM

theorem linked (xBasis : Bool) :
    ScopedCallBoundary.Linked [sourceG xBasis] [rawG xBasis] (sourceG xBasis).name
      args (sourceG xBasis) (rawG xBasis) := by
  cases xBasis <;> constructor <;> qppm_kernel_rfl

theorem source_body (xBasis : Bool) :
    ScopedCallBoundary.sourceBody (sourceG xBasis) args = source xBasis := by
  cases xBasis <;> qppm_kernel_rfl

theorem capture_checked (xBasis : Bool) :
    SourceScopedSubstitution.avoidsCheck ((sourceG xBasis).params.zip args)
      (sourceG xBasis).body = true := by
  cases xBasis <;> qppm_kernel_rfl

theorem forward (xBasis : Bool) (gs : GadgetEnv) :
    SourceScopedSubstitution.forwardCalls gs (sourceG xBasis).body = true := by
  cases xBasis <;> qppm_kernel_rfl

theorem depth (xBasis : Bool) : FormalRV.QParam.depth (sourceG xBasis).body ≤ 8 := by
  cases xBasis <;> decide +kernel

theorem saved_scope (xBasis : Bool) :
    ClosedBranchScoping.inlineCallsScoped [savedG xBasis] 128 (savedCall xBasis) =
      ClosedBranchScoping.inlineCallsScoped [] 128 (target xBasis) := by
  cases xBasis <;> qppm_kernel_rfl

#verify_clean linked
#verify_clean source_body
#verify_clean capture_checked
#verify_clean forward
#verify_clean depth
#verify_clean saved_scope

end FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutCallData
