import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCompareEntryContracts

/-! Multiplication subtraction at arbitrary syntactic entries. All three retained
children share the actual caller offset and consume the exact preceding allocation exit. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtractEntry

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc
open ShorLocalCallees (context)

open ShorMultiplicationCondAddEntry
  (prepExit adderExit prepExit_free adderExit_free prep_hygiene)

noncomputable def first (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) :=
  ShorMaskedInstance.called (ShorMultiplicationSubtract.prepCapacity cmap)
    ShorMultiplicationSubtract.operands dim D R M off site record (prep_hygiene site hb)
    ShorMultiplicationSubtract.operand_hygiene hb

noncomputable def middle (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedPacketDraft.Draft (context dim D R M) 22 132
      (first dim D R M cmap off site record hb).after
      (first dim D R M cmap off site record hb).records off
      ShorMultiplicationAdder.source ShorMultiplicationAdder.target :=
  ShorMultiplicationAdderEntry.called (ShorMultiplicationSubtract.carryCapacity cmap)
    dim D R M off (prepExit site) (first dim D R M cmap off site record hb).records.base
    (prepExit_free site "k" (by decide) hk)

noncomputable def last (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedPacketDraft.Draft (context dim D R M) 22 132
      (middle dim D R M cmap off site record hb hk).after
      (middle dim D R M cmap off site record hb hk).records off
      ShorMultiplicationSubtract.prepSource ShorMultiplicationSubtract.prepTarget :=
  ShorMaskedInstance.called (ShorMultiplicationSubtract.tailCapacity cmap)
    ShorMultiplicationSubtract.operands dim D R M off (adderExit site)
    (middle dim D R M cmap off site record hb hk).records.base
    (prep_hygiene _ (adderExit_free site "b" (by decide) hb))
    ShorMultiplicationSubtract.operand_hygiene (adderExit_free site "b" (by decide) hb)

noncomputable def body (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedPacketDraft.Draft (context dim D R M) 24 134
      ⟨site, []⟩ ⟨record, cmap⟩ off
      ShorMultiplicationSubtract.source ShorMultiplicationSubtract.target :=
  CitedPacketDraft.seq (first dim D R M cmap off site record hb)
    (CitedPacketDraft.seq (middle dim D R M cmap off site record hb hk)
      (last dim D R M cmap off site record hb hk))

theorem source_pin : ShorMultiplicationSubtract.source =
    ScopedCallBoundary.sourceBody ShorCondAdd.gadget ShorMultiplicationSubtract.prepArgs := by
  qppm_kernel_rfl

theorem target_pin (site : GExpr) : ShorMultiplicationSubtract.target =
    ScopedCallBoundary.targetBody ShorCondAdd.targetGadget
      ShorMultiplicationSubtract.prepArgs site := by
  qppm_kernel_rfl

noncomputable def addition (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedPacketDraft.Draft (context dim D R M) 25 135
      ⟨site, []⟩ ⟨record, cmap⟩ off
      ShorMultiplicationSubtract.additionSource ShorMultiplicationSubtract.additionTarget :=
  CitedPacketDraft.callWithEntryBodies (g := ShorCondAdd.gadget) (pg := ShorCondAdd.targetGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (body dim D R M cmap off site record hb hk)
    rfl rfl source_pin (target_pin site)

theorem addition_source_pin : ShorMultiplicationSubtract.additionSource =
    ScopedCallBoundary.sourceBody ShorModSubtract.gadget
      ShorMultiplicationSubtract.parentArgs := by
  qppm_kernel_rfl

theorem addition_target_pin (site : GExpr) : ShorMultiplicationSubtract.additionTarget =
    ScopedCallBoundary.targetBody ShorModSubtract.targetGadget
      ShorMultiplicationSubtract.parentArgs site := by
  qppm_kernel_rfl

noncomputable def called (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedPacketDraft.Draft (context dim D R M) 26 136
      ⟨site, []⟩ ⟨record, cmap⟩ off
      ShorMultiplicationSubtract.parentSource ShorMultiplicationSubtract.parentTarget :=
  CitedPacketDraft.callWithEntryBodies (g := ShorModSubtract.gadget)
    (pg := ShorModSubtract.targetGadget) (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (addition dim D R M cmap off site record hb hk) rfl rfl
    addition_source_pin (addition_target_pin site)

#verify_clean first
#verify_clean middle
#verify_clean last
#verify_clean body
#verify_clean source_pin
#verify_clean target_pin
#verify_clean addition
#verify_clean addition_source_pin
#verify_clean addition_target_pin
#verify_clean called

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtractEntry
