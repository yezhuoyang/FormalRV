import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPTargetPin
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPChildren

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCP
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)
attribute [local irreducible] body

def args (a : ShorActualInPlace.Actuals) : List GExpr :=
  [.var "bits", .var "N", a.a, a.ainv, ShorMCPEncodeLeaf.control, ShorMCPEncodeLeaf.scratch]

noncomputable def called (a : ShorActualInPlace.Actuals) (dim D R M : Nat)
    (cmap : ToCirc.CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars [])
    (hw : "w" ∉ site.freeVars []) (hs : "s" ∉ site.freeVars [])
    (hr : "r" ∉ site.freeVars []) :
    CertifiedPacket.Certificate (context dim D R M) 48 156
      ⟨site, []⟩ ⟨record, cmap⟩ off
      (.call "!ctl!modMulMCP" (args a) MapExpr.idM)
      (.call "!ctl!modMulMCP" (args a) MapExpr.idM) :=
  CertifiedPacket.callWithEntryBodies
    (g := ShorMultiplication.sourceMCP) (pg := ShorMultiplication.targetMCP)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (body a dim D R M cmap off site record hb hk hw hs hr)
    rfl rfl (by qppm_kernel_rfl) (ShorMCPTarget.pin a site).symm

theorem call_conditions (a : ShorActualInPlace.Actuals) (dim D R M : Nat)
    (cmap : ToCirc.CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars [])
    (hw : "w" ∉ site.freeVars []) (hs : "s" ∉ site.freeVars [])
    (hr : "r" ∉ site.freeVars []) (env : VarEnv)
    (h : (body a dim D R M cmap off site record hb hk hw hs hr).packet.conditions env) :
    (called a dim D R M cmap off site record hb hk hw hs hr).packet.conditions env := by
  have hbind : ShorMultiplication.sourceMCP.body.loopBinders = [] := by qppm_kernel_rfl
  refine ⟨by qppm_kernel_rfl, by qppm_kernel_rfl, by qppm_kernel_rfl, ?_,
    by qppm_kernel_rfl, by decide, h⟩
  simp [SourceScopedSubstitution.avoidsCheck, hbind, List.all_eq_true]

#verify_clean called
#verify_clean call_conditions
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCP
