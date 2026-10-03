import FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromPins
import FormalRV.QParamSpecPPM.ClosedProductionConditions
import FormalRV.QParamSpecPPM.KernelSyntax

/-! Automatic certificate drafts for the actual saved QROM, at a complete non-base call.
Width and table data are symbolic. Cached syntax avoids re-running the top-level compiler
while constructing the draft. No child quantum certificate is input. This file proves draft
construction only; its generated conditions and quantum conclusion remain outstanding. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromGenerated

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ClosedProductionFrontend
open ClosedQromData

noncomputable def draft (dim W : Nat) (ae : ArrEnv) :
    GuardedProductionDraft.Draft (context dim W ae) 32 ⟨.lit 0, []⟩ source :=
  (buildDraft (context dim W ae) 32 ⟨.lit 0, []⟩ (.lit 0) source
    (some (cached_targetOut, cached_targetWidth))).get (by qppm_kernel_rfl)

noncomputable def generated (dim W : Nat) (ae : ArrEnv) :
    Generated (context dim W ae) 32 source [lookup_target] target :=
  ⟨compiled dim W ae, staged dim W ae, draft dim W ae,
    by qppm_kernel_rfl, by qppm_kernel_rfl⟩

#verify_clean draft
#verify_clean generated

end FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromGenerated



