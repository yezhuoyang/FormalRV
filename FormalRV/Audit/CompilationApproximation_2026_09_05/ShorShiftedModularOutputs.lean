import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedModularComposition

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedModularComposition
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
attribute [local irreducible] ShorShiftedCondAdd.called ShorShiftedCompare.called
  ShorShiftedSubtract.called ShorShiftedCtrlCompare.called ShorShiftedFinalCopy.certificate

def finalScope (site : GExpr) : CitedCallSemantics.Scope :=
  ShorShiftedFinalCopy.exitScope (site4 site)

noncomputable def finalRecords (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off record : GExpr) : ContextualAllocation.Cursor :=
  let r := records4 dim D R M cmap off record
  ⟨(ShorShiftedFinalCopy.exitRecords dim D R M r.cmap off r.base).base, cmap⟩

theorem exits (value modulus : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hn : "b" ∉ modulus.freeVars []) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) :
    (called value modulus dim D R M cmap off site record hv hn hb hk).packet.after =
        finalScope site ∧
      (called value modulus dim D R M cmap off site record hv hn hb hk).packet.records =
        finalRecords dim D R M cmap off record := by
  have h := ShorShiftedFinalCopy.exits dim D R M
    (records4 dim D R M cmap off record).cmap off (site4 site)
    (records4 dim D R M cmap off record).base
  constructor
  · unfold called
    rw [CertifiedPacket.call_after]
    change (⟨(ShorShiftedFinalCopy.certificate dim D R M
      (records4 dim D R M cmap off record).cmap off (site4 site)
      (records4 dim D R M cmap off record).base).packet.after.next, []⟩ :
      CitedCallSemantics.Scope) = finalScope site
    rw [h.1]
    rfl
  · unfold called
    rw [CertifiedPacket.call_records]
    change (⟨(ShorShiftedFinalCopy.certificate dim D R M
      (records4 dim D R M cmap off record).cmap off (site4 site)
      (records4 dim D R M cmap off record).base).packet.records.base, cmap⟩ :
      ContextualAllocation.Cursor) = finalRecords dim D R M cmap off record
    rw [h.2]
    rfl

theorem scope_eval (site : GExpr) (env : VarEnv) :
    (finalScope site).next.eval env [] =
      site.eval env [] + 956 * (GExpr.var "bits").eval env [] + 63 := by
  simp only [finalScope, ShorShiftedFinalCopy.scope_scalar, site4_scalar]

theorem record_eval (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off record : GExpr) (env : VarEnv) :
    (finalRecords dim D R M cmap off record).base.eval env [] =
      record.eval env [] + 2868 * (GExpr.var "bits").eval env [] + 189 := by
  simp only [finalRecords, ShorShiftedFinalCopy.record_scalar, records4_scalar]

theorem isExact (value modulus : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hn : "b" ∉ modulus.freeVars []) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) :
    (called value modulus dim D R M cmap off site record hv hn hb hk).packet.isExact = true := by
  unfold called
  rw [CertifiedPacket.call_isExact]
  change ((first value dim D R M cmap off site record hv hb hk).packet.isExact &&
    ((second modulus dim D R M cmap off site record hn hb hk).packet.isExact &&
      ((third modulus dim D R M cmap off site record hn hb hk).packet.isExact &&
        ((fourth value dim D R M cmap off site record hv hb hk).packet.isExact &&
          (fifth dim D R M cmap off site record).packet.isExact)))) = true
  simp only [Bool.and_eq_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ShorShiftedCondAdd.isExact value dim D R M cmap off site record hv hb hk
  · exact ShorShiftedCompare.isExact modulus dim D R M
      (records1 dim D R M cmap off record).cmap off (site1 site)
      (records1 dim D R M cmap off record).base hn
      (site1_fresh "b" site (by decide) hb) (site1_fresh "k" site (by decide) hk)
  · exact ShorShiftedSubtract.isExact modulus dim D R M
      (records2 dim D R M cmap off record).cmap off (site2 site)
      (records2 dim D R M cmap off record).base hn
      (site2_fresh "b" site (by decide) hb) (site2_fresh "k" site (by decide) hk)
  · exact ShorShiftedCtrlCompare.isExact value dim D R M
      (records3 dim D R M cmap off record).cmap off (site3 site)
      (records3 dim D R M cmap off record).base hv
      (site3_fresh "b" site (by decide) hb) (site3_fresh "k" site (by decide) hk)
  · unfold fifth ShorShiftedFinalCopy.certificate
    qppm_kernel_rfl

theorem error_zero (value modulus : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hn : "b" ∉ modulus.freeVars []) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (env : VarEnv) :
    ((called value modulus dim D R M cmap off site record hv hn hb hk).packet.bounds env).error =
      0 := (called value modulus dim D R M cmap off site record hv hn hb hk).packet.error_zero
        (isExact value modulus dim D R M cmap off site record hv hn hb hk) env

#verify_clean exits
#verify_clean scope_eval
#verify_clean record_eval
#verify_clean isExact
#verify_clean error_zero
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedModularComposition
