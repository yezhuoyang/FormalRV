import FormalRV.QParamSpecPPM.CertifiedCatalog
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulModularEntry

/-! Production selection of guarded modular addition at the caller's exact symbolic entry. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulModularEntry

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

attribute [local irreducible] bodyCertificate

noncomputable def entry (dim D R M : Nat) (cmap : ToCirc.CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CertifiedCatalog.Entry (context dim D R M) :=
  CertifiedCatalog.entry (s0 := ⟨site, []⟩)
    (bodyCertificate dim D R M cmap off site record hb hk) rfl rfl

noncomputable def provider (dim D R M : Nat) (cmap : ToCirc.CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CertifiedFrontend.Bodies (context dim D R M) :=
  CertifiedCatalog.catalog (context dim D R M) [entry dim D R M cmap off site record hb hk]

theorem frontend_selects (dim D R M : Nat) (cmap : ToCirc.CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CertifiedFrontend.build (context dim D R M) (provider dim D R M cmap off site record hb hk)
      31 142 ⟨site, []⟩ ⟨record, cmap⟩ off
      ShorMultiplication.addSource ShorMultiplication.addTarget =
        some (calledCertificate dim D R M cmap off site record hb hk) :=
  CertifiedCatalog.build (ctx := context dim D R M) (sf := 30) (tf := 141)
    (s0 := ⟨site, []⟩) (r0 := ⟨record, cmap⟩) (off := off)
    (args := ShorMultiplication.addArgs) (g := ShorModAdd.caller)
    (pg := ShorModAdd.targetCaller) (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (bodyCertificate dim D R M cmap off site record hb hk) rfl rfl source_pin (target_pin site)

#verify_clean entry
#verify_clean provider
#verify_clean frontend_selects

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulModularEntry
