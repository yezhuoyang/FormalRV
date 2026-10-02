import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCondAddSummaries

/-! Production selection of conditional addition at the caller's exact symbolic entry. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCondAddEntry

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

attribute [local irreducible] body

noncomputable def entry (dim D R M : Nat) (cmap : ToCirc.CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedBodyCatalog.Entry (context dim D R M) :=
  CitedPinnedCatalog.entry (s0 := ⟨site, []⟩)
    (body dim D R M cmap off site record hb hk) rfl rfl

noncomputable def provider (dim D R M : Nat) (cmap : ToCirc.CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedPacketFrontend.Bodies (context dim D R M) :=
  CitedBodyCatalog.catalog (context dim D R M) [entry dim D R M cmap off site record hb hk]

theorem frontend_selects (dim D R M : Nat) (cmap : ToCirc.CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedPacketFrontend.build (context dim D R M) (provider dim D R M cmap off site record hb hk)
      28 138 ⟨site, []⟩ ⟨record, cmap⟩ off
      ShorMultiplicationCondAdd.parentSource ShorMultiplicationCondAdd.parentTarget =
        some (called dim D R M cmap off site record hb hk) :=
  CitedPinnedCatalog.build (ctx := context dim D R M) (sf := 27) (tf := 137)
    (s0 := ⟨site, []⟩) (r0 := ⟨record, cmap⟩) (off := off)
    (args := ShorMultiplicationCondAdd.prepArgs) (g := ShorModAdd.gadget)
    (pg := ShorModAdd.targetGadget) (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (body dim D R M cmap off site record hb hk) rfl rfl source_pin (target_pin site)

#verify_clean entry
#verify_clean provider
#verify_clean frontend_selects

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCondAddEntry
