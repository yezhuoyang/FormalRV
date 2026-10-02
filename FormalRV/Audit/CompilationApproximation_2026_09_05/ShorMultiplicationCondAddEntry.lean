import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationChainContracts

/-! Multiplication conditional addition at arbitrary syntactic entries. All three retained
children share the actual caller offset and consume the exact preceding allocation exit. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCondAddEntry

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc
open ShorLocalCallees (context)

def prepExit (site : GExpr) : GExpr :=
  addIndex site (.mul (.sub (.var "bits") (.lit 0)) (.lit 21))

def adderExit (site : GExpr) : GExpr :=
  addIndex (ShorMultiplicationAdderEntry.nextSite (prepExit site))
    (.mul (.var "bits") (.lit 103))

theorem addIndex_free (a b : GExpr) (v : String)
    (ha : v ∉ a.freeVars []) (hb : v ∉ b.freeVars []) :
    v ∉ (addIndex a b).freeVars [] := by
  unfold addIndex
  split <;> simp_all [FormalRV.Symbolic.NExpr.freeVars]

theorem prepExit_free (site : GExpr) (v : String) (hv : v ≠ "bits")
    (hs : v ∉ site.freeVars []) : v ∉ (prepExit site).freeVars [] := by
  apply addIndex_free _ _ _ hs
  simp [FormalRV.Symbolic.NExpr.freeVars, hv]

theorem adderExit_free (site : GExpr) (v : String) (hv : v ≠ "bits")
    (hs : v ∉ site.freeVars []) : v ∉ (adderExit site).freeVars [] := by
  apply addIndex_free
  · apply addIndex_free _ _ _ (prepExit_free site v hv hs)
    simp [FormalRV.Symbolic.NExpr.freeVars, hv]
  · simp [FormalRV.Symbolic.NExpr.freeVars, hv]

theorem prep_hygiene (site : GExpr) (hb : "b" ∉ site.freeVars []) :
    loopLayoutOK "b" (.lit 0) site (.lit 21) = true := by
  simp [loopLayoutOK, FormalRV.Symbolic.NExpr.freeVars, hb]

noncomputable def first (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) :=
  ShorMultiplicationMasked.draftAt (ShorMaskedInstance.standard 23 cmap)
    dim D R M off site record (prep_hygiene site hb) hb

noncomputable def middle (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedPacketDraft.Draft (context dim D R M) 25 135
      (first dim D R M cmap off site record hb).after
      (first dim D R M cmap off site record hb).records off
      ShorMultiplicationAdder.source ShorMultiplicationAdder.target :=
  ShorMultiplicationAdderEntry.called (ShorMultiplicationCarry.standard cmap)
    dim D R M off (prepExit site) (first dim D R M cmap off site record hb).records.base
    (prepExit_free site "k" (by decide) hk)

noncomputable def last (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedPacketDraft.Draft (context dim D R M) 25 135
      (middle dim D R M cmap off site record hb hk).after
      (middle dim D R M cmap off site record hb hk).records off
      ShorMultiplicationCondAdd.prepSource ShorMultiplicationCondAdd.prepTarget :=
  ShorMultiplicationMasked.draftAt (ShorMultiplicationCondAdd.tailCapacity cmap)
    dim D R M off (adderExit site) (middle dim D R M cmap off site record hb hk).records.base
    (prep_hygiene _ (adderExit_free site "b" (by decide) hb))
    (adderExit_free site "b" (by decide) hb)

noncomputable def body (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedPacketDraft.Draft (context dim D R M) 27 137
      ⟨site, []⟩ ⟨record, cmap⟩ off
      ShorMultiplicationCondAdd.source ShorMultiplicationCondAdd.target :=
  CitedPacketDraft.seq (first dim D R M cmap off site record hb)
    (CitedPacketDraft.seq (middle dim D R M cmap off site record hb hk)
      (last dim D R M cmap off site record hb hk))

theorem source_pin : ShorMultiplicationCondAdd.source =
    ScopedCallBoundary.sourceBody ShorModAdd.gadget ShorMultiplicationCondAdd.prepArgs := by
  qppm_kernel_rfl

theorem target_pin (site : GExpr) : ShorMultiplicationCondAdd.target =
    ScopedCallBoundary.targetBody ShorModAdd.targetGadget
      ShorMultiplicationCondAdd.prepArgs site := by
  qppm_kernel_rfl

noncomputable def called (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedPacketDraft.Draft (context dim D R M) 28 138
      ⟨site, []⟩ ⟨record, cmap⟩ off
      ShorMultiplicationCondAdd.parentSource ShorMultiplicationCondAdd.parentTarget :=
  CitedPacketDraft.callWithEntryBodies (g := ShorModAdd.gadget) (pg := ShorModAdd.targetGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (body dim D R M cmap off site record hb hk)
    rfl rfl source_pin (target_pin site)

#verify_clean addIndex_free
#verify_clean prepExit_free
#verify_clean adderExit_free
#verify_clean prep_hygiene
#verify_clean first
#verify_clean middle
#verify_clean last
#verify_clean body
#verify_clean source_pin
#verify_clean target_pin
#verify_clean called

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCondAddEntry
