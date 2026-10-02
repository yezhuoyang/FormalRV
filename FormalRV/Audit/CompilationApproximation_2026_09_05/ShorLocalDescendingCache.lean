import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorLocalMultiplicationCarry
import FormalRV.QParamSpecPPM.CertifiedFuelCatalog
import FormalRV.QParamSpecPPM.CertifiedRecursiveFrontend

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorLocalDescendingCache
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc
open ShorLocalCallees (context)
open ShorControlledCarry (Kind)
open ShorLocalMultiplicationCarry

theorem hygiene (site : GExpr) (hs : "k" ∉ site.freeVars []) :
    loopLayoutOK "k" (.lit 0) site (.lit 103) = true := by
  simp [loopLayoutOK, FormalRV.Symbolic.NExpr.freeVars, hs]

noncomputable def certificate (kind : Kind) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) :=
  let cap := standard cmap
  let hy := hygiene site hs
  CertifiedPacket.ofSummaries
    (CitedPacketDraft.ofDraft (CitedCallDraft.ofBackward
      (descending cap kind dim D R M off (.var "bits") site record hy)))
    (descendingSummary cap kind (.var "bits") site hy)
    (descendingAllocation cap kind dim D R M off (.var "bits") site record hy)
    (descending_scope_matches cap kind dim D R M off (.var "bits") site record hy)
    (descending_allocation_matches cap kind dim D R M off (.var "bits") site record hy)

noncomputable def entry (kind : Kind) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) :
    CertifiedCatalog.Entry (context dim D R M) :=
  CertifiedCatalog.entry (s0 := ⟨site, []⟩)
    (certificate kind dim D R M cmap off site record hs) rfl rfl

theorem ground (kind : Kind) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) :
    FormalRV.QParam.groundAfter (context dim D R M).gs
      (entry kind dim D R M cmap off site record hs).key.sourceFuel
      (entry kind dim D R M cmap off site record hs).key.source = true := by
  cases kind <;> qppm_kernel_rfl

noncomputable def ready (kind : Kind) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) :
    CertifiedFuelCatalog.ReadyEntry (context dim D R M) :=
  ⟨entry kind dim D R M cmap off site record hs,
    ground kind dim D R M cmap off site record hs⟩

noncomputable def reuse (kind : Kind) (dim D R M sf tf : Nat) (cmap : CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars [])
    (g : GadgetDef) (pg : PPMGadget) (args : List GExpr) :
    Option (CertifiedPacket.Certificate (context dim D R M) sf tf
      ⟨site, []⟩ ⟨record, cmap⟩ off
      (ScopedCallBoundary.sourceBody g args) (ScopedCallBoundary.targetBody pg args site)) :=
  if hf : 22 ≤ sf then
    if ht : 132 ≤ tf then
      if hp : Circ.forRangeDown "k" (.var "bits") (source kind) =
          ScopedCallBoundary.sourceBody g args then
        if hq : QParamPPMAST.forRangeDown "k" (.var "bits") (target kind) =
            ScopedCallBoundary.targetBody pg args site then
          some (by
            rw [← hp, ← hq]
            exact CertifiedFuel.increase (certificate kind dim D R M cmap off site record hs)
              (ground kind dim D R M cmap off site record hs) hf ht)
        else none
      else none
    else none
  else none

noncomputable def provider (dim D R M : Nat) :
    CertifiedFrontend.Bodies (context dim D R M) :=
  fun sf tf s0 r0 off g pg args ↦
    if hs : "k" ∉ s0.next.freeVars [] then
      if g.name == "!ctl!umaChainRev" then
        reuse .uma dim D R M sf tf r0.cmap off s0.next r0.base hs g pg args
      else if g.name == "!ctl!majChainInv" then
        reuse .majInv dim D R M sf tf r0.cmap off s0.next r0.base hs g pg args
      else none
    else none

#verify_clean reuse
#verify_clean provider
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorLocalDescendingCache