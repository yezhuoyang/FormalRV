import FormalRV.QParamSpecPPM.CertifiedCallMetadata
import FormalRV.QParamSpecPPM.CertifiedCallExact
import FormalRV.QParamSpecPPM.CertifiedCallIntervals
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPEncodeCall
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPEncodeLoopOutputs
import FormalRV.QParamSpecPPM.CertifiedCallWidth

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPEncodeCall
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorPrintedMCPEncodeLoop (recordStep)
attribute [local irreducible] ShorPrintedMCPEncodeLoop.certificateAt

theorem exits (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hs : "r" ∉ site.freeVars []) :
    (called dim D R M cmap off site record hs).packet.after =
        ShorPrintedMCPEncodeLoop.finalScope site ∧
      (called dim D R M cmap off site record hs).packet.records =
        ShorPrintedMCPEncodeLoop.finalRecords cmap record := by
  have h := ShorPrintedMCPEncodeLoop.exits dim D R M cmap off site record hs
  constructor
  · unfold called reverseCalled
    rw [CertifiedPacket.call_after, CertifiedPacket.call_after]
    change (⟨_, []⟩ : CitedCallSemantics.Scope) = _
    rw [h.1]
    rfl
  · unfold called reverseCalled
    rw [CertifiedPacket.call_records, CertifiedPacket.call_records]
    exact h.2

#verify_clean exits

theorem width_formula (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hs : "r" ∉ site.freeVars []) :
    (called dim D R M cmap off site record hs).width =
      .mul (.sub (.var "bits") (.lit 0)) recordStep := by
  unfold called reverseCalled
  rw [CertifiedPacket.call_width, CertifiedPacket.call_width]
  exact ShorPrintedMCPEncodeLoop.width_formula dim D R M cmap off site record hs

#verify_clean width_formula

theorem isExact (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hs : "r" ∉ site.freeVars []) :
    (called dim D R M cmap off site record hs).packet.isExact = true := by
  unfold called reverseCalled
  rw [CertifiedPacket.call_isExact, CertifiedPacket.call_isExact]
  exact ShorPrintedMCPEncodeLoop.isExact dim D R M cmap off site record hs

#verify_clean isExact

theorem intervals (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hs : "r" ∉ site.freeVars []) (env : VarEnv) :
    (called dim D R M cmap off site record hs).packet.lo env =
        R + record.eval env [] ∧
      (called dim D R M cmap off site record hs).packet.hi env =
        R + record.eval env [] +
          183 * (GExpr.var "bits").eval env [] := by
  have h := ShorPrintedMCPEncodeLoop.intervals dim D R M cmap off site record hs env
  constructor
  · unfold called reverseCalled
    rw [CertifiedPacket.call_lower, CertifiedPacket.call_lower]
    exact h.1
  · unfold called reverseCalled
    rw [CertifiedPacket.call_upper, CertifiedPacket.call_upper]
    exact h.2

#verify_clean intervals

theorem error_zero (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hs : "r" ∉ site.freeVars []) (env : VarEnv) :
    ((called dim D R M cmap off site record hs).packet.bounds env).error = 0 :=
  (called dim D R M cmap off site record hs).packet.error_zero
    (isExact dim D R M cmap off site record hs) env

#verify_clean error_zero
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPEncodeCall
