import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedInPlaceChildren
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSyntax

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedInPlace
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)
attribute [local irreducible] body

def args : List GExpr :=
  [.var "bits", .var "N", .var "a", .var "ainv",
    ShorShiftedCarry.localControl, ShorShiftedCarry.localScratch]

noncomputable def called (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars [])
    (hs : "s" ∉ site.freeVars []) :
    CertifiedPacket.Certificate (context dim D R M) 42 151
      ⟨site, []⟩ ⟨record, cmap⟩ off
      (.call "!ctl!modMulInPlace" args MapExpr.idM)
      (.call "!ctl!modMulInPlace" args MapExpr.idM) :=
  CertifiedPacket.callWithEntryBodies
    (g := ShorMultiplication.sourceInPlace) (pg := ShorMultiplication.targetInPlace)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (body dim D R M cmap off site record hb hk hw hs)
    rfl rfl (by qppm_kernel_rfl) (by qppm_kernel_rfl)

theorem call_conditions (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars [])
    (hs : "s" ∉ site.freeVars []) (env : VarEnv)
    (h : (body dim D R M cmap off site record hb hk hw hs).packet.conditions env) :
    (called dim D R M cmap off site record hb hk hw hs).packet.conditions env := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h⟩
  all_goals first | qppm_kernel_rfl | decide

#verify_clean called
#verify_clean call_conditions
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedInPlace
