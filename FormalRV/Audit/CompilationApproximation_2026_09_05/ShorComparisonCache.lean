import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationConcrete
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorDescendingTypedCache

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorComparisonCache
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc
open ShorLocalCallees (context)
open ShorMultiplicationCompareEntry

noncomputable def certificate (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :=
  CertifiedPacket.ofSummaries (body dim D R M cmap off site record hb hk)
    (bodyScope cmap site hb hk) (bodyAllocation dim D R M cmap off site record hb hk)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)

theorem ground (dim D R M : Nat) :
    FormalRV.QParam.groundAfter (context dim D R M).gs 26
      ShorMultiplicationCompare.source = true := by
  qppm_kernel_rfl

noncomputable def reuse (dim D R M sf tf : Nat) (cmap : CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars [])
    (g : GadgetDef) (pg : PPMGadget) (args : List GExpr) :
    Option (CertifiedPacket.Certificate (context dim D R M) sf tf
      ⟨site, []⟩ ⟨record, cmap⟩ off
      (ScopedCallBoundary.sourceBody g args) (ScopedCallBoundary.targetBody pg args site)) :=
  if hf : 26 ≤ sf then
    if ht : 136 ≤ tf then
      if hp : ShorMultiplicationCompare.source = ScopedCallBoundary.sourceBody g args then
        if hq : ShorMultiplicationCompare.target =
            ScopedCallBoundary.targetBody pg args site then
          some (by
            rw [← hp, ← hq]
            exact CertifiedFuel.increase (certificate dim D R M cmap off site record hb hk)
              (ground dim D R M) hf ht)
        else none
      else none
    else none
  else none

noncomputable def provider (dim D R M : Nat) :
    CertifiedFrontend.Bodies (context dim D R M) :=
  fun sf tf s0 r0 off g pg args ↦
    let old := ShorDescendingTypedCache.provider dim D R M sf tf s0 r0 off g pg args
    if g.name == "!ctl!compareConst" then
      if hb : "b" ∉ s0.next.freeVars [] then
        if hk : "k" ∉ s0.next.freeVars [] then
          (reuse dim D R M sf tf r0.cmap off s0.next r0.base hb hk g pg args).orElse
            (fun _ ↦ old)
        else old
      else old
    else old

#verify_clean certificate
#verify_clean ground
#verify_clean reuse
#verify_clean provider
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorComparisonCache
