import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualInPlaceChildren
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSyntax

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualInPlace
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)
attribute [local irreducible] body

noncomputable def called (a : Actuals) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars [])
    (hs : "s" ∉ site.freeVars []) :
    CertifiedPacket.Certificate (context dim D R M) 42 151
      ⟨site, []⟩ ⟨record, cmap⟩ off
      (.call "!ctl!modMulInPlace" (args a) MapExpr.idM)
      (.call "!ctl!modMulInPlace" (args a) MapExpr.idM) :=
  CertifiedPacket.callWithEntryBodies
    (g := ShorMultiplication.sourceInPlace) (pg := ShorMultiplication.targetInPlace)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (body a dim D R M cmap off site record hb hk hw hs)
    rfl rfl (by qppm_kernel_rfl) (by qppm_kernel_rfl)

theorem call_conditions (a : Actuals) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars [])
    (hs : "s" ∉ site.freeVars []) (env : VarEnv)
    (h : (body a dim D R M cmap off site record hb hk hw hs).packet.conditions env) :
    (called a dim D R M cmap off site record hb hk hw hs).packet.conditions env := by
  have hb : ShorMultiplication.sourceInPlace.body.loopBinders = [] := by qppm_kernel_rfl
  refine ⟨by qppm_kernel_rfl, by qppm_kernel_rfl, by qppm_kernel_rfl, ?_,
    by qppm_kernel_rfl, by decide, h⟩
  simp [SourceScopedSubstitution.avoidsCheck, hb, List.all_eq_true]

#verify_clean called
#verify_clean call_conditions
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualInPlace
