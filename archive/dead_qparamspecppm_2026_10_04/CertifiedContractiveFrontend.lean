import FormalRV.QParamSpecPPM.CertifiedFrontend
import FormalRV.QParamSpecPPM.CertifiedPacketRun

/-! Reuse the proved unit bound for supported coherent regions. Structural descent retains
the error of approximate leaves and the declared callee certificates. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CertifiedContractiveFrontend

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open CitedCallSemantics ContextualAllocation ScopedCalls ToCirc CertifiedPacket
open ProductionDraft (Context)

noncomputable def coherent (ctx : Context) : CertifiedFrontend.Local ctx :=
  fun sf tf s0 r0 off src target ↦
    if ProductionFrontend.coherent src then
      if hc : callFree target = true then
        match hs : inlineAt ctx.pgs tf s0.next s0.names target with
        | none => none
        | some (out, next, names) =>
          if shape : ScopedCheckedRun.target s0.next src = out then
            if backend : ScopedCheckedRunIntervals.backendCheck src = true then
              some (CertifiedPacket.run s0.next
                (CitedScopeSummary.Summary.local (after := ⟨next, names⟩) hc hs)
                hc shape backend)
            else none
          else none
      else none
    else none

noncomputable def leaf (ctx : Context) : CertifiedFrontend.Local ctx :=
  fun sf tf s0 r0 off src target ↦
    match coherent ctx sf tf s0 r0 off src target with
    | some c => some c
    | none => match src with
      | .seq .. | .ite .. | .forRange .. | .forRangeH .. | .embed .. => none
      | atom => CertifiedFrontend.localCertificate ctx sf tf s0 r0 off atom target

noncomputable def build (ctx : Context) (bodies : CertifiedFrontend.Bodies ctx) :
    CertifiedFrontend.Local ctx := fun sf tf s0 r0 off src target ↦
  match CertifiedFrontend.buildWith ctx (leaf ctx) bodies sf tf s0 r0 off src target with
  | some c => some c
  | none => CertifiedFrontend.build ctx bodies sf tf s0 r0 off src target

#verify_clean coherent
#verify_clean leaf
#verify_clean build

end FormalRV.QParamSpecPPM.CertifiedContractiveFrontend
