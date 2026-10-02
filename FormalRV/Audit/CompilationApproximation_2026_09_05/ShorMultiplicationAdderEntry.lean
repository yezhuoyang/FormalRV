import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationChainEntry

/-! Retained multiplication adder at arbitrary caller expressions. The second chain consumes
the first chain's exact exit, while binder hygiene is derived from the original entry. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationAdderEntry

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc
open ShorLocalCallees (context)
open ShorMultiplicationCarry (Capacity)
open ShorMultiplicationChain

def nextSite (site : GExpr) : GExpr :=
  addIndex site (.mul (.sub (.var "bits") (.lit 0)) (.lit 103))

theorem site_hygiene (site : GExpr) (hs : "k" ∉ site.freeVars []) :
    loopLayoutOK "k" (.lit 0) site (.lit 103) = true := by
  simp [loopLayoutOK, FormalRV.Symbolic.NExpr.freeVars, hs]

theorem nextSite_free (site : GExpr) (hs : "k" ∉ site.freeVars []) :
    "k" ∉ (nextSite site).freeVars [] := by
  unfold nextSite addIndex
  split <;> simp_all [FormalRV.Symbolic.NExpr.freeVars]

noncomputable def first (cap : Capacity) (dim D R M : Nat) (off site record : GExpr)
    (hs : "k" ∉ site.freeVars []) :=
  majority cap dim D R M off site record (site_hygiene site hs) hs

theorem first_site (cap : Capacity) (dim D R M : Nat) (off site record : GExpr)
    (hs : "k" ∉ site.freeVars []) :
    (first cap dim D R M off site record hs).after.next = nextSite site := by
  qppm_kernel_rfl

noncomputable def second (cap : Capacity) (dim D R M : Nat) (off site record : GExpr)
    (hs : "k" ∉ site.freeVars []) :
    CitedPacketDraft.Draft (context dim D R M) (cap.sf + 3) (cap.tf + 3)
      (first cap dim D R M off site record hs).after
      (first cap dim D R M off site record hs).records off
      ShorMultiplicationAdder.umaSource ShorMultiplicationAdder.umaTarget :=
  unmajority cap dim D R M off (nextSite site)
    (first cap dim D R M off site record hs).records.base
    (site_hygiene _ (nextSite_free site hs)) (nextSite_free site hs)

def bodySource : Circ :=
  .seq ShorMultiplicationAdder.majoritySource ShorMultiplicationAdder.umaSource

def bodyTarget : QParamPPMAST :=
  .app ShorMultiplicationAdder.majorityTarget ShorMultiplicationAdder.umaTarget

theorem source_pin : bodySource =
    ScopedCallBoundary.sourceBody ShorAdder.gadget ShorMultiplicationAdder.args := by
  qppm_kernel_rfl

theorem target_pin (site : GExpr) : bodyTarget =
    ScopedCallBoundary.targetBody ShorAdder.targetGadget ShorMultiplicationAdder.args site := by
  qppm_kernel_rfl

noncomputable def body (cap : Capacity) (dim D R M : Nat) (off site record : GExpr)
    (hs : "k" ∉ site.freeVars []) :
    CitedPacketDraft.Draft (context dim D R M) (cap.sf + 4) (cap.tf + 4)
      ⟨site, []⟩ ⟨record, cap.cmap⟩ off bodySource bodyTarget :=
  CitedPacketDraft.seq (first cap dim D R M off site record hs)
    (second cap dim D R M off site record hs)

noncomputable def called (cap : Capacity) (dim D R M : Nat) (off site record : GExpr)
    (hs : "k" ∉ site.freeVars []) :
    CitedPacketDraft.Draft (context dim D R M) (cap.sf + 5) (cap.tf + 5)
      ⟨site, []⟩ ⟨record, cap.cmap⟩ off
      ShorMultiplicationAdder.source ShorMultiplicationAdder.target :=
  CitedPacketDraft.callWithEntryBodies (g := ShorAdder.gadget) (pg := ShorAdder.targetGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (body cap dim D R M off site record hs)
    rfl rfl source_pin (target_pin site)

#verify_clean site_hygiene
#verify_clean nextSite_free
#verify_clean first
#verify_clean first_site
#verify_clean second
#verify_clean source_pin
#verify_clean target_pin
#verify_clean body
#verify_clean called

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationAdderEntry
