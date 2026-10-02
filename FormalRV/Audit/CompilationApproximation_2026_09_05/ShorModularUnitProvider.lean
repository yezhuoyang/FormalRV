import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModularUnitPacket
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorApproximationUnitContracts

/-! The production frontend selects the unit-bound modular-addition certificate using
the same exact catalog key as the established arithmetic assembly. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationModular

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

attribute [local irreducible] unitDraft

noncomputable def unitEntry (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedBodyCatalog.Entry (context dim D R M) :=
  CitedPinnedCatalog.entry (s0 := ⟨.var "site", []⟩)
    (unitDraft dim D R M cmap) rfl rfl

noncomputable def unitProvider (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedPacketFrontend.Bodies (context dim D R M) :=
  CitedBodyCatalog.catalog (context dim D R M) [unitEntry dim D R M cmap]

theorem unit_provider_supplies (dim D R M : Nat) (cmap : ToCirc.CMap) :
    unitProvider dim D R M cmap 30 141
      ⟨.var "site", []⟩ ⟨.var "record", cmap⟩ (.var "offset")
      ShorModAdd.caller ShorModAdd.targetCaller ShorMultiplication.addArgs =
        some (CitedBodyCatalog.rekey (key_pin cmap) (unitEntry dim D R M cmap).certificate) := by
  change CitedBodyCatalog.lookup _ _ [_] = _
  exact CitedPinnedCatalog.supplied (unitEntry dim D R M cmap) _ (key_pin cmap)

theorem unit_frontend_selects (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedPacketFrontend.build (context dim D R M) (unitProvider dim D R M cmap) 31 142
      ⟨.var "site", []⟩ ⟨.var "record", cmap⟩ (.var "offset")
      ShorMultiplication.addSource ShorMultiplication.addTarget =
        some (unitCalled dim D R M cmap) := by
  exact CitedPinnedCatalog.build (ctx := context dim D R M) (sf := 30) (tf := 141)
    (s0 := ⟨.var "site", []⟩) (r0 := ⟨.var "record", cmap⟩)
    (off := .var "offset") (args := ShorMultiplication.addArgs)
    (g := ShorModAdd.caller) (pg := ShorModAdd.targetCaller)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (unitDraft dim D R M cmap)
    rfl rfl source_body_pin target_body_pin

#verify_clean unitEntry
#verify_clean unitProvider
#verify_clean unit_provider_supplies
#verify_clean unit_frontend_selects

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationModular
