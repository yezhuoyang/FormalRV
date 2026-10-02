import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationAdderSummaries
import FormalRV.QParamSpecPPM.CitedPinnedCatalog

/-! Production frontend selection of the retained adder at its exact symbolic caller entry. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationAdderEntry

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)
open ShorMultiplicationCarry (Capacity)

attribute [local irreducible] body

noncomputable def entry (cap : Capacity) (dim D R M : Nat) (off site record : GExpr)
    (hs : "k" ∉ site.freeVars []) : CitedBodyCatalog.Entry (context dim D R M) :=
  CitedPinnedCatalog.entry (s0 := ⟨site, []⟩)
    (body cap dim D R M off site record hs) rfl rfl

noncomputable def provider (cap : Capacity) (dim D R M : Nat) (off site record : GExpr)
    (hs : "k" ∉ site.freeVars []) : CitedPacketFrontend.Bodies (context dim D R M) :=
  CitedBodyCatalog.catalog (context dim D R M) [entry cap dim D R M off site record hs]

theorem frontend_selects (cap : Capacity) (dim D R M : Nat) (off site record : GExpr)
    (hs : "k" ∉ site.freeVars []) :
    CitedPacketFrontend.build (context dim D R M) (provider cap dim D R M off site record hs)
      (cap.sf + 5) (cap.tf + 5) ⟨site, []⟩ ⟨record, cap.cmap⟩ off
      ShorMultiplicationAdder.source ShorMultiplicationAdder.target =
        some (called cap dim D R M off site record hs) :=
  CitedPinnedCatalog.build (ctx := context dim D R M) (sf := cap.sf + 4) (tf := cap.tf + 4)
    (s0 := ⟨site, []⟩) (r0 := ⟨record, cap.cmap⟩) (off := off)
    (args := ShorMultiplicationAdder.args) (g := ShorAdder.gadget) (pg := ShorAdder.targetGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (body cap dim D R M off site record hs)
    rfl rfl source_pin (target_pin site)

#verify_clean entry
#verify_clean provider
#verify_clean frontend_selects

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationAdderEntry
