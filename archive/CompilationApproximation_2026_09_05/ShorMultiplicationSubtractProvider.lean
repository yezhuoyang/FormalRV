import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtractResources
import FormalRV.QParamSpecPPM.CitedPinnedCatalog

/-! Production selection of subtraction with its nested conditional-addition certificate. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtract

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

attribute [local irreducible] addition

noncomputable def key (dim D R M : Nat) (cmap : ToCirc.CMap) : CitedBodyCatalog.Key :=
  ⟨25, 135, (prior dim D R M cmap).after.next, (prior dim D R M cmap).records.base,
    (prior dim D R M cmap).records.cmap, .var "offset", additionSource, additionTarget⟩

noncomputable def entry (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedBodyCatalog.Entry (context dim D R M) :=
  CitedPinnedCatalog.entry (s0 := (prior dim D R M cmap).after)
    (addition dim D R M cmap) (by qppm_kernel_rfl) rfl

attribute [local irreducible] prior

theorem key_pin (dim D R M : Nat) (cmap : ToCirc.CMap) :
    key dim D R M cmap = CitedBodyCatalog.request 25 135
      (prior dim D R M cmap).after (prior dim D R M cmap).records (.var "offset")
      ShorModSubtract.gadget ShorModSubtract.targetGadget parentArgs := by
  qppm_kernel_rfl

noncomputable def provider (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedPacketFrontend.Bodies (context dim D R M) :=
  CitedBodyCatalog.catalog (context dim D R M) [entry dim D R M cmap]

theorem provider_supplies (dim D R M : Nat) (cmap : ToCirc.CMap) :
    provider dim D R M cmap 25 135
      (prior dim D R M cmap).after (prior dim D R M cmap).records (.var "offset")
      ShorModSubtract.gadget ShorModSubtract.targetGadget parentArgs =
        some (CitedBodyCatalog.rekey (key_pin dim D R M cmap)
          (entry dim D R M cmap).certificate) := by
  change CitedBodyCatalog.lookup _ _ [_] = _
  exact CitedPinnedCatalog.supplied (entry dim D R M cmap) _ (key_pin dim D R M cmap)

theorem frontend_selects (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedPacketFrontend.build (context dim D R M) (provider dim D R M cmap) 26 136
      (prior dim D R M cmap).after (prior dim D R M cmap).records (.var "offset")
      parentSource parentTarget = some (called dim D R M cmap) := by
  exact CitedPinnedCatalog.build (ctx := context dim D R M) (sf := 25) (tf := 135)
    (s0 := (prior dim D R M cmap).after) (r0 := (prior dim D R M cmap).records)
    (off := .var "offset") (args := parentArgs)
    (g := ShorModSubtract.gadget) (pg := ShorModSubtract.targetGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (addition dim D R M cmap)
    (by qppm_kernel_rfl) rfl (by qppm_kernel_rfl) (by qppm_kernel_rfl)

#verify_clean entry
#verify_clean key_pin
#verify_clean provider
#verify_clean provider_supplies
#verify_clean frontend_selects

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtract
