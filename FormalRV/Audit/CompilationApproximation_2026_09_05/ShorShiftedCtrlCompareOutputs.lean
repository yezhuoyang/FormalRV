import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCtrlCompare
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedAdderExact
import FormalRV.QParamSpecPPM.CertifiedCallExact

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCtrlCompare
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
attribute [local irreducible] ShorShiftedMasked.certificate ShorShiftedMajorityClosed.called
  ShorShiftedDescendingClosed.called

def finalScope (site : GExpr) : CitedCallSemantics.Scope :=
  ShorShiftedMasked.exitScope (site4 site)

noncomputable def finalRecords (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off record : GExpr) : ContextualAllocation.Cursor :=
  let r := records4 dim D R M cmap off record
  ShorShiftedMasked.exitRecords r.cmap r.base

theorem exits (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    (called value dim D R M cmap off site record hv hb hk).packet.after = finalScope site ∧
      (called value dim D R M cmap off site record hv hb hk).packet.records =
        finalRecords dim D R M cmap off record := by
  have h := ShorShiftedMasked.exits (complement value) dim D R M
    (records4 dim D R M cmap off record).cmap off (site4 site)
    (records4 dim D R M cmap off record).base
      (complement_fresh value hv) (site4_fresh "b" site (by decide) hb)
  constructor
  · unfold called
    rw [CertifiedPacket.call_after]
    change (⟨(fifth value dim D R M cmap off site record hv hb).packet.after.next, []⟩ :
      CitedCallSemantics.Scope) = finalScope site
    unfold fifth
    rw [h.1]
    rfl
  · unfold called
    rw [CertifiedPacket.call_records]
    exact h.2

theorem scope_eval (site : GExpr) (env : VarEnv) :
    (finalScope site).next.eval env [] =
      site.eval env [] + 248 * (GExpr.var "bits").eval env [] + 21 := by
  simp only [finalScope, ShorShiftedMasked.scope_eval, site4_scalar]
  omega

theorem record_eval (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off record : GExpr) (env : VarEnv) :
    (finalRecords dim D R M cmap off record).base.eval env [] =
      record.eval env [] + 744 * (GExpr.var "bits").eval env [] + 63 := by
  simp only [finalRecords, ShorShiftedMasked.record_eval, records4_scalar]
  omega

theorem isExact (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    (called value dim D R M cmap off site record hv hb hk).packet.isExact = true := by
  unfold called
  rw [CertifiedPacket.call_isExact]
  change ((first value dim D R M cmap off site record hv hb).packet.isExact &&
    ((second dim D R M cmap off site record hk).packet.isExact &&
      ((third dim D R M cmap off site record).packet.isExact &&
        ((fourth dim D R M cmap off site record hk).packet.isExact &&
          (fifth value dim D R M cmap off site record hv hb).packet.isExact)))) = true
  simp only [Bool.and_eq_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold first
    qppm_kernel_rfl
  · exact ShorShiftedAdder.majority_exact dim D R M cmap off (site1 site)
      (records1 cmap record).base (site1_fresh "k" site (by decide) hk)
  · unfold third
    qppm_kernel_rfl
  · exact ShorShiftedAdder.descending_exact .inverse dim D R M
      (records3 dim D R M cmap off record).cmap off (site3 site)
      (records3 dim D R M cmap off record).base (site3_fresh "k" site (by decide) hk)
  · unfold fifth
    qppm_kernel_rfl

theorem error_zero (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) (env : VarEnv) :
    ((called value dim D R M cmap off site record hv hb hk).packet.bounds env).error = 0 :=
  (called value dim D R M cmap off site record hv hb hk).packet.error_zero
    (isExact value dim D R M cmap off site record hv hb hk) env

#verify_clean exits
#verify_clean scope_eval
#verify_clean record_eval
#verify_clean isExact
#verify_clean error_zero
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCtrlCompare
