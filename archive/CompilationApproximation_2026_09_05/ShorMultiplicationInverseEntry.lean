import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCondAddEntryContracts

/-! Inverse-majority calls at arbitrary entries, including an exposed predecessor's ancilla
name map. The callee enters its own empty name scope and preserves the actual record map. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationInverseEntry

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc ScopedProductionCore
open ShorLocalCallees (context)
open ShorMultiplicationCarry (Capacity)

theorem source_pin :
    Circ.forRangeDown "k" (.var "bits") (ShorMultiplicationCarry.source .majInv) =
      ScopedCallBoundary.sourceBody (ShorCarryChain.gadget .inverse)
        ShorMultiplicationAdder.args := by
  qppm_kernel_rfl

theorem target_pin (site : GExpr) (hs : "k" ∉ site.freeVars []) :
    QParamPPMAST.forRangeDown "k" (.var "bits") (ShorMultiplicationCarry.target .majInv) =
      ScopedCallBoundary.targetBody (ShorCarryChain.parentGadget .inverse)
        ShorMultiplicationAdder.args site := by
  have shape : (ShorCarryChain.parentGadget .inverse).body =
      ShorCarryChain.target .inverse := by qppm_kernel_rfl
  have params : (ShorCarryChain.parentGadget .inverse).params.zip
      ShorMultiplicationAdder.args = ShorMultiplicationChain.bindings := by qppm_kernel_rfl
  unfold ScopedCallBoundary.targetBody
  rw [shape, params]
  have hm : MapExpr.idM.freeVars [] = [] := by qppm_kernel_rfl
  rw [hm, List.append_nil]
  change _ = (ShorCarryChain.target .inverse).substEWithAvoid
    (site.freeVars []) ShorMultiplicationChain.bindings
  unfold ShorCarryChain.target
  rw [QParamPPMAST.substEWithAvoid, ShorMultiplicationChain.binder_pin _ site hs]
  qppm_kernel_rfl

noncomputable def called (cap : Capacity) (dim D R M : Nat) (off site record : GExpr)
    (names : AMap) (hs : "k" ∉ site.freeVars []) :
    CitedPacketDraft.Draft (context dim D R M) (cap.sf + 3) (cap.tf + 3)
      ⟨site, names⟩ ⟨record, cap.cmap⟩ off
      ShorMultiplicationCompare.inverseSource ShorMultiplicationCompare.inverseTarget :=
  CitedPacketDraft.callWithEntryBodies
    (g := ShorCarryChain.gadget .inverse) (pg := ShorCarryChain.parentGadget .inverse)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (CitedPacketDraft.ofDraft (CitedCallDraft.ofBackward
      (ShorMultiplicationCarry.descending cap .majInv dim D R M off (.var "bits") site record
        (ShorMultiplicationAdderEntry.site_hygiene site hs))))
    rfl rfl source_pin (target_pin site hs)

def scope (cap : Capacity) (site : GExpr) (names : AMap) (hs : "k" ∉ site.freeVars []) :
    CitedScopeSummary.Summary ShorCompileStages.resolvedGs (cap.tf + 3)
      ⟨site, names⟩ ShorMultiplicationCompare.inverseTarget where
  out := (ShorMultiplicationCarry.descendingSummary cap .majInv (.var "bits") site
    (ShorMultiplicationAdderEntry.site_hygiene site hs)).out
  after := (ShorMultiplicationCarry.descendingSummary cap .majInv (.var "bits") site
    (ShorMultiplicationAdderEntry.site_hygiene site hs)).after
  records := (ShorMultiplicationCarry.descendingSummary cap .majInv (.var "bits") site
    (ShorMultiplicationAdderEntry.site_hygiene site hs)).records
  scope := ScopedCallBoundary.inline_id _ _ _ _ _ _ _ _
    (ShorCarryChain.parentGadget .inverse) _ (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by
      rw [← target_pin site hs]
      exact (ShorMultiplicationCarry.descendingSummary cap .majInv (.var "bits") site
        (ShorMultiplicationAdderEntry.site_hygiene site hs)).scope)
  width := (ShorMultiplicationCarry.descendingSummary cap .majInv (.var "bits") site
    (ShorMultiplicationAdderEntry.site_hygiene site hs)).width

noncomputable def allocation (cap : Capacity) (dim D R M : Nat) (off site record : GExpr)
    (names : AMap) (hs : "k" ∉ site.freeVars []) :
    CitedAllocationSummary.Summary ((context dim D R M).cfgAt off)
      ⟨record, cap.cmap⟩ (scope cap site names hs).out :=
  ShorMultiplicationCarry.descendingAllocation cap .majInv dim D R M
    off (.var "bits") site record (ShorMultiplicationAdderEntry.site_hygiene site hs)

theorem exits_match (cap : Capacity) (dim D R M : Nat) (off site record : GExpr)
    (names : AMap) (hs : "k" ∉ site.freeVars []) :
    (scope cap site names hs).after = (called cap dim D R M off site record names hs).after ∧
    (allocation cap dim D R M off site record names hs).after =
      (called cap dim D R M off site record names hs).records := by
  constructor <;> qppm_kernel_rfl

theorem bounds_exact (cap : Capacity) (dim D R M : Nat) (off site record : GExpr)
    (names : AMap) (hs : "k" ∉ site.freeVars []) (env : VarEnv) :
    (called cap dim D R M off site record names hs).bounds env = Bounds.exact :=
  ShorMultiplicationCarry.descending_bounds_exact cap .majInv dim D R M
    off (.var "bits") site record (ShorMultiplicationAdderEntry.site_hygiene site hs) env

#verify_clean source_pin
#verify_clean target_pin
#verify_clean called
#verify_clean scope
#verify_clean allocation
#verify_clean exits_match
#verify_clean bounds_exact

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationInverseEntry
