import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCondAddResources

/-! Register the actual multiplication conditional-adder body in the production frontend. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCondAdd

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

attribute [local irreducible] draft

def key (cmap : ToCirc.CMap) : CitedBodyCatalog.Key :=
  ⟨27, 137, .var "site", .var "record", cmap, .var "offset", source, target⟩

noncomputable def entry (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedBodyCatalog.Entry (context dim D R M) :=
  ⟨key cmap, draft dim D R M cmap⟩

theorem key_pin (cmap : ToCirc.CMap) :
    key cmap = CitedBodyCatalog.request 27 137
      ⟨.var "site", []⟩ ⟨.var "record", cmap⟩ (.var "offset")
      ShorModAdd.gadget ShorModAdd.targetGadget prepArgs := by
  qppm_kernel_rfl

noncomputable def provider (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedPacketFrontend.Bodies (context dim D R M) :=
  CitedBodyCatalog.catalog (context dim D R M) [entry dim D R M cmap]

theorem provider_supplies (dim D R M : Nat) (cmap : ToCirc.CMap) :
    provider dim D R M cmap 27 137 ⟨.var "site", []⟩ ⟨.var "record", cmap⟩ (.var "offset")
      ShorModAdd.gadget ShorModAdd.targetGadget prepArgs =
        some (CitedBodyCatalog.rekey (key_pin cmap) (entry dim D R M cmap).certificate) := by
  change CitedBodyCatalog.lookup _ _ [_] = _
  rw [CitedBodyCatalog.lookup]
  dsimp only [entry]
  rw [dif_pos (key_pin cmap)]

theorem frontend_selects (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedPacketFrontend.build (context dim D R M) (provider dim D R M cmap) 28 138
      ⟨.var "site", []⟩ ⟨.var "record", cmap⟩ (.var "offset") parentSource parentTarget =
        some (called dim D R M cmap) := by
  simp only [parentSource, parentTarget, CitedPacketFrontend.build_call]
  exact CitedPacketFrontend.cite_of_body (ctx := context dim D R M)
    (bodies := provider dim D R M cmap) (sf := 27) (tf := 137)
    (s0 := ⟨.var "site", []⟩) (r0 := ⟨.var "record", cmap⟩)
    (off := .var "offset") (args := prepArgs)
    (g := ShorModAdd.gadget) (pg := ShorModAdd.targetGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) _ (provider_supplies dim D R M cmap)

#verify_clean entry
#verify_clean key_pin
#verify_clean provider
#verify_clean provider_supplies
#verify_clean frontend_selects

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCondAdd
