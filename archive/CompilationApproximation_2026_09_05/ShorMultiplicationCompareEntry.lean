import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCopyEntry

/-! Actual constant comparison at arbitrary entries. The exposed copy's complete record map
and ancilla scope are passed to the inverse chain; no unchanged-lookup convention is assumed. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCompareEntry

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc
open ShorLocalCallees (context)
open ShorMultiplicationCondAddEntry (addIndex_free)

def prepExit (site : GExpr) : GExpr :=
  addIndex site (.mul (.sub (.var "bits") (.lit 0)) (.lit 3))

def majorityExit (site : GExpr) : GExpr :=
  ShorMultiplicationAdderEntry.nextSite (prepExit site)

def copyExit (site : GExpr) : GExpr :=
  (ShorMultiplicationCopyEntry.scope (majorityExit site)).after.next

def inverseExit (site : GExpr) : GExpr :=
  addIndex (copyExit site) (.mul (.var "bits") (.lit 103))

theorem prepExit_free (site : GExpr) (v : String) (hv : v ≠ "bits")
    (hs : v ∉ site.freeVars []) : v ∉ (prepExit site).freeVars [] := by
  apply addIndex_free _ _ _ hs
  simp [FormalRV.Symbolic.NExpr.freeVars, hv]

theorem majorityExit_free (site : GExpr) (v : String) (hv : v ≠ "bits")
    (hs : v ∉ site.freeVars []) : v ∉ (majorityExit site).freeVars [] := by
  apply addIndex_free _ _ _ (prepExit_free site v hv hs)
  simp [FormalRV.Symbolic.NExpr.freeVars, hv]

theorem copyExit_free (site : GExpr) (v : String) (hv : v ≠ "bits")
    (hs : v ∉ site.freeVars []) : v ∉ (copyExit site).freeVars [] := by
  rw [copyExit, ShorMultiplicationCopyEntry.site_freeVars]
  exact majorityExit_free site v hv hs

theorem inverseExit_free (site : GExpr) (v : String) (hv : v ≠ "bits")
    (hs : v ∉ site.freeVars []) : v ∉ (inverseExit site).freeVars [] := by
  apply addIndex_free _ _ _ (copyExit_free site v hv hs)
  simp [FormalRV.Symbolic.NExpr.freeVars, hv]

theorem prep_hygiene (site : GExpr) (hb : "b" ∉ site.freeVars []) :
    loopLayoutOK "b" (.lit 0) site (.lit 3) = true := by
  simp [loopLayoutOK, FormalRV.Symbolic.NExpr.freeVars, hb]

noncomputable def first (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) :=
  ShorConstantInstance.called (ShorConstantInstance.comparisonPrefix cmap)
    ShorMultiplicationConstant.operands dim D R M off site record (prep_hygiene site hb)
    ShorMultiplicationConstant.operand_hygiene hb

noncomputable def majority (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedPacketDraft.Draft (context dim D R M) 24 134
      (first dim D R M cmap off site record hb).after
      (first dim D R M cmap off site record hb).records off
      ShorMultiplicationAdder.majoritySource ShorMultiplicationAdder.majorityTarget :=
  ShorMultiplicationChain.majority (ShorMultiplicationCompare.majorityCapacity cmap)
    dim D R M off (prepExit site) (first dim D R M cmap off site record hb).records.base
    (ShorMultiplicationAdderEntry.site_hygiene _ (prepExit_free site "k" (by decide) hk))
    (prepExit_free site "k" (by decide) hk)

noncomputable def copy (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedPacketDraft.Draft (context dim D R M) 23 132
      (majority dim D R M cmap off site record hb hk).after
      (majority dim D R M cmap off site record hb hk).records off
      ShorMultiplicationCompare.copySource ShorMultiplicationCompare.copyTarget :=
  ShorMultiplicationCopyEntry.draft dim D R M cmap off (majorityExit site)
    (majority dim D R M cmap off site record hb hk).records.base

noncomputable def inverse (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedPacketDraft.Draft (context dim D R M) 22 132
      (copy dim D R M cmap off site record hb hk).after
      (copy dim D R M cmap off site record hb hk).records off
      ShorMultiplicationCompare.inverseSource ShorMultiplicationCompare.inverseTarget :=
  ShorMultiplicationInverseEntry.called
    (ShorMultiplicationCompare.inverseCapacity
      (copy dim D R M cmap off site record hb hk).records.cmap)
    dim D R M off (copyExit site) (copy dim D R M cmap off site record hb hk).records.base
    (copy dim D R M cmap off site record hb hk).after.names
    (copyExit_free site "k" (by decide) hk)

noncomputable def last (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedPacketDraft.Draft (context dim D R M) 22 133
      (inverse dim D R M cmap off site record hb hk).after
      (inverse dim D R M cmap off site record hb hk).records off
      ShorMultiplicationCompare.prepSource ShorMultiplicationCompare.prepTarget :=
  ShorConstantInstance.called
    (ShorConstantInstance.comparisonTail
      (inverse dim D R M cmap off site record hb hk).records.cmap)
    ShorMultiplicationConstant.operands dim D R M off (inverseExit site)
    (inverse dim D R M cmap off site record hb hk).records.base
    (prep_hygiene _ (inverseExit_free site "b" (by decide) hb))
    ShorMultiplicationConstant.operand_hygiene (inverseExit_free site "b" (by decide) hb)

noncomputable def body (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedPacketDraft.Draft (context dim D R M) 26 136 ⟨site, []⟩ ⟨record, cmap⟩ off
      ShorMultiplicationCompare.source ShorMultiplicationCompare.target :=
  CitedPacketDraft.seq (first dim D R M cmap off site record hb)
    (CitedPacketDraft.seq (majority dim D R M cmap off site record hb hk)
      (CitedPacketDraft.seqRightLeft (copy dim D R M cmap off site record hb hk)
        (inverse dim D R M cmap off site record hb hk)
        (last dim D R M cmap off site record hb hk)))

theorem source_pin : ShorMultiplicationCompare.source =
    ScopedCallBoundary.sourceBody ShorModCompare.gadget ShorMultiplicationCompare.parentArgs := by
  qppm_kernel_rfl

theorem target_pin (site : GExpr) : ShorMultiplicationCompare.target =
    ScopedCallBoundary.targetBody ShorModCompare.targetGadget
      ShorMultiplicationCompare.parentArgs site := by
  qppm_kernel_rfl

noncomputable def called (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedPacketDraft.Draft (context dim D R M) 27 137 ⟨site, []⟩ ⟨record, cmap⟩ off
      ShorMultiplicationCompare.parentSource ShorMultiplicationCompare.parentTarget :=
  CitedPacketDraft.callWithEntryBodies (g := ShorModCompare.gadget)
    (pg := ShorModCompare.targetGadget) (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (body dim D R M cmap off site record hb hk) rfl rfl source_pin (target_pin site)

#verify_clean prepExit_free
#verify_clean majorityExit_free
#verify_clean copyExit_free
#verify_clean inverseExit_free
#verify_clean prep_hygiene
#verify_clean first
#verify_clean majority
#verify_clean copy
#verify_clean inverse
#verify_clean last
#verify_clean body
#verify_clean source_pin
#verify_clean target_pin
#verify_clean called

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCompareEntry
