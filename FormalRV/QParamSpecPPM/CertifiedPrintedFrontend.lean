import FormalRV.QParamSpecPPM.CertifiedContractiveFrontend
import FormalRV.QParamSpecPPM.CertifiedNormalizedBackward
import FormalRV.QParamSpecPPM.CertifiedPrintedMeasurement

/-! Recognize the renderer's normalized coherent leaves before structural descent. Loops,
branches and calls use their actual printed bodies and the existing certificate constructors. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CertifiedPrintedFrontend

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open ContextualAllocation CitedCallSemantics ScopedCalls
open ProductionDraft (Context)

noncomputable def coherent (ctx : Context) : CertifiedFrontend.Local ctx :=
  fun sf tf s0 r0 off src target ↦
    if ProductionFrontend.coherent src then
      if hc : callFree target = true then
        match hs : inlineAt ctx.pgs tf s0.next s0.names target with
        | none => none
        | some (out, next, names) =>
          if shape : DJTransport.normApp (ScopedCheckedRun.target s0.next src) = out then
            if backend : ScopedCheckedRunIntervals.backendCheck src = true then
              if fragment :
                  AllocatedNormalization.runFragment (ScopedCheckedRun.target s0.next src) =
                    true then
                some (CertifiedNormalizedRun.certificate s0.next
                  (CitedScopeSummary.Summary.local (after := ⟨next, names⟩) hc hs)
                  hc shape backend fragment)
              else none
            else none
          else none
      else none
    else none

noncomputable def leaf (ctx : Context) : CertifiedFrontend.Local ctx :=
  fun sf tf s0 r0 off src target ↦
    match CertifiedPrintedMeasurement.leaf ctx sf tf s0 r0 off src target with
    | some c => some c
    | none => match coherent ctx sf tf s0 r0 off src target with
      | some c => some c
      | none => match CertifiedNormalizedBackward.loop ctx sf tf s0 r0 off src target with
        | some c => some c
        | none => CertifiedContractiveFrontend.leaf ctx sf tf s0 r0 off src target

noncomputable def build (ctx : Context) (bodies : CertifiedFrontend.Bodies ctx) :
    CertifiedFrontend.Local ctx :=
  CertifiedFrontend.buildWith ctx (leaf ctx) bodies

/-- Recursive library checking retains exact callee bodies and supports typed cached entries. -/
noncomputable def bodies (ctx : Context) (cached : CertifiedFrontend.Bodies ctx) :
    Nat → CertifiedFrontend.Bodies ctx
  | 0 => cached
  | depth + 1 => fun sf tf s0 r0 off g pg args ↦
      match cached sf tf s0 r0 off g pg args with
      | some c => some c
      | none => build ctx (bodies ctx cached depth) sf tf ⟨s0.next, []⟩ r0 off
          (ScopedCallBoundary.sourceBody g args)
          (ScopedCallBoundary.targetBody pg args s0.next)

#verify_clean bodies
#verify_clean coherent
#verify_clean leaf
#verify_clean build

end FormalRV.QParamSpecPPM.CertifiedPrintedFrontend
