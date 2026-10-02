import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulModularResources
import FormalRV.QParamSpecPPM.CitedPinnedCatalog

/-! Production selection of multiplication's actual guarded modular-addition call. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationModular

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

attribute [local irreducible] draft

def key (cmap : ToCirc.CMap) : CitedBodyCatalog.Key :=
  ⟨30, 141, .var "site", .var "record", cmap, .var "offset", source, target⟩

noncomputable def entry (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedBodyCatalog.Entry (context dim D R M) :=
  CitedPinnedCatalog.entry (s0 := ⟨.var "site", []⟩)
    (draft dim D R M cmap) rfl rfl

theorem key_pin (cmap : ToCirc.CMap) :
    key cmap = CitedBodyCatalog.request 30 141
      ⟨.var "site", []⟩ ⟨.var "record", cmap⟩ (.var "offset")
      ShorModAdd.caller ShorModAdd.targetCaller ShorMultiplication.addArgs := by
  qppm_kernel_rfl

noncomputable def provider (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedPacketFrontend.Bodies (context dim D R M) :=
  CitedBodyCatalog.catalog (context dim D R M) [entry dim D R M cmap]

theorem provider_supplies (dim D R M : Nat) (cmap : ToCirc.CMap) :
    provider dim D R M cmap 30 141
      ⟨.var "site", []⟩ ⟨.var "record", cmap⟩ (.var "offset")
      ShorModAdd.caller ShorModAdd.targetCaller ShorMultiplication.addArgs =
        some (CitedBodyCatalog.rekey (key_pin cmap) (entry dim D R M cmap).certificate) := by
  change CitedBodyCatalog.lookup _ _ [_] = _
  exact CitedPinnedCatalog.supplied (entry dim D R M cmap) _ (key_pin cmap)

theorem frontend_selects (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedPacketFrontend.build (context dim D R M) (provider dim D R M cmap) 31 142
      ⟨.var "site", []⟩ ⟨.var "record", cmap⟩ (.var "offset")
      ShorMultiplication.addSource ShorMultiplication.addTarget =
        some (called dim D R M cmap) := by
  exact CitedPinnedCatalog.build (ctx := context dim D R M) (sf := 30) (tf := 141)
    (s0 := ⟨.var "site", []⟩) (r0 := ⟨.var "record", cmap⟩)
    (off := .var "offset") (args := ShorMultiplication.addArgs)
    (g := ShorModAdd.caller) (pg := ShorModAdd.targetCaller)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (draft dim D R M cmap)
    rfl rfl source_body_pin target_body_pin

#verify_clean entry
#verify_clean key_pin
#verify_clean provider
#verify_clean provider_supplies
#verify_clean frontend_selects

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationModular
