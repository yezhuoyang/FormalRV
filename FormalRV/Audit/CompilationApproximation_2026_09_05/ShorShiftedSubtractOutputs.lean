import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedSubtract

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedSubtract
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
attribute [local irreducible] ShorShiftedFlagCondAdd.called

theorem exits (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    (called value dim D R M cmap off site record hv hb hk).packet.after =
        ShorShiftedFlagCondAdd.finalScope site ∧
      (called value dim D R M cmap off site record hv hb hk).packet.records =
        ShorShiftedFlagCondAdd.finalRecords dim D R M cmap off record := by
  have h := ShorShiftedFlagCondAdd.exits (complement value) dim D R M cmap off site record
    (complement_fresh value hv) hb hk
  constructor
  · unfold called
    rw [CertifiedPacket.call_after]
    rw [h.1]
    rfl
  · unfold called
    rw [CertifiedPacket.call_records]
    exact h.2

theorem intervals (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) (env : VarEnv) :
    (called value dim D R M cmap off site record hv hb hk).packet.lo env =
        R + record.eval env [] ∧
      (called value dim D R M cmap off site record hv hb hk).packet.hi env =
        R + record.eval env [] + 744 * (GExpr.var "bits").eval env [] := by
  have h := ShorShiftedFlagCondAdd.intervals (complement value) dim D R M cmap off site record
    (complement_fresh value hv) hb hk env
  constructor
  · unfold called
    rw [CertifiedPacket.call_lower]
    exact h.1
  · unfold called
    rw [CertifiedPacket.call_upper]
    exact h.2

#verify_clean exits
#verify_clean intervals
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedSubtract
