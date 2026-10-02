import FormalRV.QParamSpecPPM.CertifiedFuelCatalog
import FormalRV.QParamSpecPPM.CertifiedContext
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulModularEntryProvider

/-! Reuse guarded modular addition at the requested allocation entry and larger fuel bounds.
The exact substituted bodies are still checked by the typed catalog. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulModularEntry

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

attribute [local irreducible] bodyCertificate

theorem body_ground (dim D R M : Nat) :
    FormalRV.QParam.groundAfter (context dim D R M).gs 30
      ShorMultiplicationModular.source = true := by
  qppm_kernel_rfl

noncomputable def readyEntry (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CertifiedFuelCatalog.ReadyEntry (context dim D R M) :=
  ⟨entry dim D R M cmap off site record hb hk, body_ground dim D R M⟩

noncomputable def familyProvider (dim D R M : Nat) :
    CertifiedFrontend.Bodies (context dim D R M) :=
  fun sf tf s0 r0 off g pg args ↦
    if hb : "b" ∉ s0.next.freeVars [] then
      if hk : "k" ∉ s0.next.freeVars [] then
        CertifiedFuelCatalog.reuse (CitedBodyCatalog.request sf tf s0 r0 off g pg args)
          (readyEntry dim D R M r0.cmap off s0.next r0.base hb hk)
      else none
    else none

theorem family_selects (dim D R M sf tf : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars [])
    (hs : 30 ≤ sf) (ht : 141 ≤ tf) :
    (familyProvider dim D R M sf tf ⟨site, []⟩ ⟨record, cmap⟩ off ShorModAdd.caller
      ShorModAdd.targetCaller ShorMultiplication.addArgs).isSome = true := by
  let e := readyEntry dim D R M cmap off site record hb hk
  have key : CitedBodyCatalog.request sf tf ⟨site, []⟩ ⟨record, cmap⟩ off
      ShorModAdd.caller ShorModAdd.targetCaller ShorMultiplication.addArgs =
      { e.entry.key with sourceFuel := sf, targetFuel := tf } := by
    change CitedBodyCatalog.request sf tf ⟨site, []⟩ ⟨record, cmap⟩ off
      ShorModAdd.caller ShorModAdd.targetCaller ShorMultiplication.addArgs =
        ⟨sf, tf, site, record, cmap, off,
          ShorMultiplicationModular.source, ShorMultiplicationModular.target⟩
    simp only [CitedBodyCatalog.request, source_pin, target_pin site]
  unfold familyProvider
  rw [dif_pos hb, dif_pos hk]
  change (CertifiedFuelCatalog.reuse _ e).isSome = true
  rw [key, CertifiedFuelCatalog.reuse_increased e sf tf hs ht]
  rfl

noncomputable def familyProviderAtFuel (dim D R M fuel : Nat) :
    CertifiedFrontend.Bodies { context dim D R M with tf := fuel } :=
  CertifiedContext.bodies fuel (familyProvider dim D R M)

theorem family_selects_at_fuel (dim D R M fuel sf tf : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars [])
    (hs : 30 ≤ sf) (ht : 141 ≤ tf) :
    (familyProviderAtFuel dim D R M fuel sf tf ⟨site, []⟩ ⟨record, cmap⟩ off ShorModAdd.caller
      ShorModAdd.targetCaller ShorMultiplication.addArgs).isSome = true := by
  rw [familyProviderAtFuel, CertifiedContext.bodies_isSome]
  exact family_selects dim D R M sf tf cmap off site record hb hk hs ht

#verify_clean body_ground
#verify_clean readyEntry
#verify_clean familyProvider
#verify_clean family_selects
#verify_clean familyProviderAtFuel
#verify_clean family_selects_at_fuel

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulModularEntry
