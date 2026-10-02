import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCondAdd
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedAdderExact
import FormalRV.QParamSpecPPM.CertifiedCallExact

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCondAdd
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
attribute [local irreducible] ShorShiftedMasked.certificate ShorShiftedAdder.called

def finalScope (site : GExpr) : CitedCallSemantics.Scope :=
  ShorShiftedMasked.exitScope
    (ShorShiftedAdder.finalScope (ShorShiftedMasked.exitScope site).next).next

noncomputable def finalRecords (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off record : GExpr) : ContextualAllocation.Cursor :=
  ShorShiftedMasked.exitRecords cmap
    (ShorShiftedAdder.finalRecords dim D R M cmap off
      (ShorShiftedMasked.exitRecords cmap record).base).base

theorem exits (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    (called value dim D R M cmap off site record hv hb hk).packet.after = finalScope site ∧
      (called value dim D R M cmap off site record hv hb hk).packet.records =
        finalRecords dim D R M cmap off record := by
  have h := ShorShiftedMasked.exits value dim D R M cmap off
    (ShorShiftedAdder.finalScope (ShorShiftedMasked.exitScope site).next).next
    (ShorShiftedAdder.finalRecords dim D R M cmap off
      (ShorShiftedMasked.exitRecords cmap record).base).base hv
    (ShorShiftedAdder.final_scope_free "b" _ (by decide)
      (ShorShiftedMasked.scope_free "b" site (by decide) hb))
  constructor
  · unfold called
    rw [CertifiedPacket.call_after]
    change (⟨(third value dim D R M cmap off site record hv hb).packet.after.next, []⟩ :
      CitedCallSemantics.Scope) = finalScope site
    unfold third
    rw [h.1]
    rfl
  · unfold called
    rw [CertifiedPacket.call_records]
    exact h.2

theorem scope_eval (site : GExpr) (env : VarEnv) :
    (finalScope site).next.eval env [] =
      site.eval env [] + 248 * (GExpr.var "bits").eval env [] := by
  simp only [finalScope, ShorShiftedMasked.scope_eval, ShorShiftedAdder.final_scope_eval]
  omega

theorem record_eval (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off record : GExpr) (env : VarEnv) :
    (finalRecords dim D R M cmap off record).base.eval env [] =
      record.eval env [] + 744 * (GExpr.var "bits").eval env [] := by
  simp only [finalRecords, ShorShiftedMasked.record_eval, ShorShiftedAdder.final_record_eval]
  omega

theorem isExact (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    (called value dim D R M cmap off site record hv hb hk).packet.isExact = true := by
  unfold called
  rw [CertifiedPacket.call_isExact]
  change ((first value dim D R M cmap off site record hv hb).packet.isExact &&
    ((second dim D R M cmap off site record hk).packet.isExact &&
      (third value dim D R M cmap off site record hv hb).packet.isExact)) = true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · unfold first
    qppm_kernel_rfl
  · apply Bool.and_eq_true_iff.mpr
    constructor
    · exact ShorShiftedAdder.isExact dim D R M cmap off
        (ShorShiftedMasked.exitScope site).next (ShorShiftedMasked.exitRecords cmap record).base
        (ShorShiftedMasked.scope_free "k" site (by decide) hk)
    · unfold third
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
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCondAdd
