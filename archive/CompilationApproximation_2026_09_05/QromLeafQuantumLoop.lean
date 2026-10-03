import FormalRV.Audit.CompilationApproximation_2026_09_05.QromLeafQuantumLayout

/-! Discharge the parametric leaf loop by reusing its single-iteration compiler certificate. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromLeafQuantumLoop

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open QromTargetParameters ContextualAllocation QromLocalQuantumDrafts QromLeafQuantumDraft
open QromLeafQuantumLayout QromLeafQuantumConditions

theorem pitch (p : Parameters) (base : GExpr) (env : VarEnv) (ae : ArrEnv) :
    (ToCirc.recordPitch "j" p.width.1
      (ToCirc.mWidth (leafResult p (QromTargetOutput.leafInside base)).1)).eval env ae = 9 := by
  qppm_kernel_rfl

theorem conditions (gs : GadgetEnv) (fuel dim D M ab mb : Nat) (ae : ArrEnv)
    (p : Parameters) (base : GExpr) (st : Cursor) (env : VarEnv)
    (hb : closedE base = true) (hs : closedE st.base = true)
    (hc : p.ctl.1.eval env ae < D)
    (ht : ∀ k < p.width.1.eval env ae,
      (QromSourceLeaf.wire p).eval (("j",k)::env) ae < D)
    (hct : ∀ k < p.width.1.eval env ae,
      p.ctl.1.eval env ae ≠ (QromSourceLeaf.wire p).eval (("j",k)::env) ae)
    (hda : D ≤ ab + base.eval env ae)
    (har : ab + base.eval env ae + 3*p.width.1.eval env ae ≤ mb + st.base.eval env ae)
    (hrm : mb + st.base.eval env ae + 9*p.width.1.eval env ae ≤ M) (hdim : M < dim) :
    (loop gs fuel dim D M ab mb ae p base st).conditions env := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · qppm_kernel_rfl
  · qppm_kernel_rfl
  · qppm_kernel_rfl
  · change D ≤ mb + st.base.eval env ae
    omega
  · simpa only [pitch, ScopedRunIntervals.recordStart, context, ProductionDraft.Context.cfg,
    ProductionDraft.Context.cfgAt,
      nexpr_eval, Nat.sub_zero] using hrm
  · exact hdim
  · intro k hk
    have hk' : k < p.width.1.eval env ae := by simpa only [nexpr_eval, Nat.sub_zero] using hk
    simp only [nexpr_eval, Nat.sub_zero, Nat.zero_add] at *
    have hinside : (ScopedPacketProducer.loopInside st "j" (.lit 0) p.width.1
        (leafResult p (QromTargetOutput.leafInside base)).1).base.eval (("j",k)::env) ae =
        st.base.eval env ae + 9*k := inside_eval p base st hs k env ae
    refine ⟨?_, ?_, ?_⟩
    · apply branch_conditions
      · simpa only [eval_cons p.ctl.1 p.ctl.2] using hc
      · exact ht k hk'
      · simpa only [eval_cons p.ctl.1 p.ctl.2] using hct k hk'
      · rw [site_eval base hb]
        omega
      · rw [site_eval base hb, hinside]
        omega
      · rw [hinside]
        omega
      · exact hdim
    · rw [(branch_layout gs fuel dim D M ab mb ae p (QromTargetOutput.leafInside base)
        (inside p base st) (("j",k)::env)).2.1, inside_eval p base st hs]
      simp only [pitch, ScopedRunIntervals.recordStart, context, ProductionDraft.Context.cfg,
        ProductionDraft.Context.cfgAt,
        nexpr_eval, Nat.add_assoc]
    · rw [(branch_layout gs fuel dim D M ab mb ae p (QromTargetOutput.leafInside base)
        (inside p base st) (("j",k)::env)).2.2.1, inside_eval p base st hs]
      simp only [pitch, ScopedRunIntervals.recordStart, context, ProductionDraft.Context.cfg,
        ProductionDraft.Context.cfgAt, nexpr_eval]
      omega
  · intro i j hij hj
    apply ClosedProductionConditions.readsOnly_of_empty
    exact (branch_layout gs fuel dim D M ab mb ae p (QromTargetOutput.leafInside base)
      (inside p base st) (("j",0+i)::env)).2.2.2.1

#verify_clean pitch
#verify_clean conditions

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromLeafQuantumLoop
