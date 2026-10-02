import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtractEntryBounds

/-! Production selection of subtraction at the caller's exact symbolic entry. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtractEntry

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

attribute [local irreducible] addition

noncomputable def entry (dim D R M : Nat) (cmap : ToCirc.CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedBodyCatalog.Entry (context dim D R M) :=
  CitedPinnedCatalog.entry (s0 := ⟨site, []⟩)
    (addition dim D R M cmap off site record hb hk) rfl rfl

noncomputable def provider (dim D R M : Nat) (cmap : ToCirc.CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedPacketFrontend.Bodies (context dim D R M) :=
  CitedBodyCatalog.catalog (context dim D R M) [entry dim D R M cmap off site record hb hk]

theorem frontend_selects (dim D R M : Nat) (cmap : ToCirc.CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedPacketFrontend.build (context dim D R M) (provider dim D R M cmap off site record hb hk)
      26 136 ⟨site, []⟩ ⟨record, cmap⟩ off
      ShorMultiplicationSubtract.parentSource ShorMultiplicationSubtract.parentTarget =
        some (called dim D R M cmap off site record hb hk) :=
  CitedPinnedCatalog.build (ctx := context dim D R M) (sf := 25) (tf := 135)
    (s0 := ⟨site, []⟩) (r0 := ⟨record, cmap⟩) (off := off)
    (args := ShorMultiplicationSubtract.parentArgs) (g := ShorModSubtract.gadget)
    (pg := ShorModSubtract.targetGadget) (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (addition dim D R M cmap off site record hb hk) rfl rfl
    addition_source_pin (addition_target_pin site)

#verify_clean entry
#verify_clean provider
#verify_clean frontend_selects

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtractEntry
