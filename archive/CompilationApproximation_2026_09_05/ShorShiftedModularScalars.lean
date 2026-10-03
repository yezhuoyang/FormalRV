import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedModularOutputs

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedModularComposition
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
attribute [local irreducible] ShorShiftedCondAdd.called ShorShiftedCompare.called
  ShorShiftedSubtract.called ShorShiftedCtrlCompare.called ShorShiftedFinalCopy.certificate

theorem scope_free (v : String) (site : GExpr) (hv : v ≠ "bits")
    (hs : v ∉ site.freeVars []) : v ∉ (finalScope site).next.freeVars [] :=
  ShorShiftedFinalCopy.scope_fresh v (site4 site) (site4_fresh v site hv hs)

theorem record_free (v : String) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off record : GExpr) (hv : v ≠ "bits") (hr : v ∉ record.freeVars []) :
    v ∉ (finalRecords dim D R M cmap off record).base.freeVars [] := by
  apply ShorShiftedFinalCopy.record_fresh
  exact records4_fresh v dim D R M cmap off record hv hr

theorem record_map (dim D R M : Nat) (cmap : ToCirc.CMap) (off record : GExpr) :
    (finalRecords dim D R M cmap off record).cmap = cmap := rfl

theorem intervals (value modulus : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hn : "b" ∉ modulus.freeVars []) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (env : VarEnv) :
    (called value modulus dim D R M cmap off site record hv hn hb hk).packet.lo env =
        R + record.eval env [] ∧
      (called value modulus dim D R M cmap off site record hv hn hb hk).packet.hi env =
        R + record.eval env [] + 2868 * (GExpr.var "bits").eval env [] + 189 := by
  constructor
  · unfold called
    rw [CertifiedPacket.call_lower]
    qppm_kernel_rfl
  · unfold called
    rw [CertifiedPacket.call_upper]
    change (fifth dim D R M cmap off site record).packet.hi env = _
    change (ShorShiftedFinalCopy.certificate dim D R M
      (records4 dim D R M cmap off record).cmap off (site4 site)
      (records4 dim D R M cmap off record).base).packet.hi env = _
    rw [(ShorShiftedFinalCopy.intervals dim D R M
      (records4 dim D R M cmap off record).cmap off (site4 site)
      (records4 dim D R M cmap off record).base env).2, records4_scalar]
    omega

#verify_clean scope_free
#verify_clean record_free
#verify_clean record_map
#verify_clean intervals
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedModularComposition
