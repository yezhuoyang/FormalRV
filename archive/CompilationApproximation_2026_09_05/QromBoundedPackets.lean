import FormalRV.Audit.CompilationApproximation_2026_09_05.QromDraftContinuity
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromLocalQuantum
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromLeafQuantum

/-! The existing local compiler packets with explicit, proved continuity ceilings. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromBoundedPackets

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open QromTargetParameters ContextualAllocation QromLocalQuantumDrafts
open QromLocalQuantumConditions QromLocalQuantumLayout

theorem front (gs : GadgetEnv) (fuel dim D M ab mb : Nat) (ae : ArrEnv)
    (p : Parameters) (base : GExpr) (st : Cursor) (env : VarEnv)
    (hc : p.ctl.1.eval env ae < D)
    (ha : (QromSourceSpine.address p).eval env ae < D)
    (ht : (QromSourceSpine.scratch p).eval env ae < D)
    (hca : p.ctl.1.eval env ae ≠ (QromSourceSpine.address p).eval env ae)
    (hct : p.ctl.1.eval env ae ≠ (QromSourceSpine.scratch p).eval env ae)
    (hat : (QromSourceSpine.address p).eval env ae ≠ (QromSourceSpine.scratch p).eval env ae)
    (hda : D ≤ ab + base.eval env ae)
    (har : ab + base.eval env ae + 21 ≤ mb + st.base.eval env ae)
    (hrm : mb + st.base.eval env ae + 63 ≤ M) (hdim : M < dim) :
    ∃ (after : Cursor) (P S : BaseCom dim) (J : DensityMat dim → DensityMat dim) (K L B : ℝ),
      ScopedGuardedPacket.Packet gs (fuel+32) (context gs dim D M ab mb ae).cfg st after
        ae dim env 0 D M (mb + st.base.eval env ae) (mb + st.base.eval env ae + 63) []
        (QromSourceSpine.front p) (QromTargetSpine.prefixResult p.sigma base).1 P S J 0 K L B ∧
      B ≤ (576 : ℝ)^12 := by
  have hcnd := front_conditions gs fuel dim D M ab mb ae p base st env
    hc ha ht hca hct hat hda har hrm hdim
  obtain ⟨P,S,J,h⟩ :=
    (QromLocalQuantumDrafts.front gs fuel dim D M ab mb ae p base st).produced env hcnd
  have hbnd := QromDraftContinuity.front gs fuel dim D M ab mb ae p base st env hcnd
  obtain ⟨ho,hl,hh,hg,he⟩ := front_layout gs fuel dim D M ab mb ae p base st env
  rw [ho,hl,hh,hg,he] at h
  exact ⟨_,P,S,J,_,_,_,h,hbnd.2⟩

theorem middle (gs : GadgetEnv) (fuel dim D M ab mb : Nat) (ae : ArrEnv)
    (p : Parameters) (base : GExpr) (st : Cursor) (env : VarEnv)
    (hc : p.ctl.1.eval env ae < D)
    (ht : (QromSourceSpine.scratch p).eval env ae < D)
    (hct : p.ctl.1.eval env ae ≠ (QromSourceSpine.scratch p).eval env ae)
    (hda : D ≤ ab + base.eval env ae)
    (har : ab + base.eval env ae + 3 ≤ mb + st.base.eval env ae)
    (hrm : mb + st.base.eval env ae + 9 ≤ M) (hdim : M < dim) :
    ∃ (after : Cursor) (P S : BaseCom dim) (J : DensityMat dim → DensityMat dim) (K L B : ℝ),
      ScopedGuardedPacket.Packet gs (fuel+32) (context gs dim D M ab mb ae).cfg st after
        ae dim env 0 D M (mb + st.base.eval env ae) (mb + st.base.eval env ae + 9) []
        (QromSourceSpine.middle p) (QromTargetSpine.middleResult p.sigma base).1 P S J 0 K L B ∧
      B ≤ (576 : ℝ)^3 := by
  have hcnd := middle_conditions gs fuel dim D M ab mb ae p base st env hc ht hct hda har hrm hdim
  obtain ⟨P,S,J,h⟩ :=
    (QromLocalQuantumDrafts.middle gs fuel dim D M ab mb ae p base st).produced env hcnd
  have hbnd := QromDraftContinuity.middle gs fuel dim D M ab mb ae p base st env hcnd
  obtain ⟨ho,hl,hh,hg,he⟩ := middle_layout gs fuel dim D M ab mb ae p base st env
  rw [ho,hl,hh,hg,he] at h
  exact ⟨_,P,S,J,_,_,_,h,hbnd.2⟩

theorem suffix (gs : GadgetEnv) (fuel dim D M ab mb : Nat) (ae : ArrEnv)
    (p : Parameters) (base : GExpr) (st : Cursor) (env : VarEnv)
    (hc : p.ctl.1.eval env ae < (QromSourceSpine.outcome p).eval env ae)
    (ha : (QromSourceSpine.address p).eval env ae < (QromSourceSpine.outcome p).eval env ae)
    (ht : (QromSourceSpine.scratch p).eval env ae < (QromSourceSpine.outcome p).eval env ae)
    (hr : (QromSourceSpine.outcome p).eval env ae < D)
    (hca : p.ctl.1.eval env ae ≠ (QromSourceSpine.address p).eval env ae)
    (hct : p.ctl.1.eval env ae ≠ (QromSourceSpine.scratch p).eval env ae)
    (hda : D ≤ ab + base.eval env ae)
    (har : ab + base.eval env ae + 15 ≤ mb + st.base.eval env ae)
    (hrm : mb + st.base.eval env ae + 45 ≤ M) (hdim : M < dim) :
    ∃ (after : Cursor) (P S : BaseCom dim) (J : DensityMat dim → DensityMat dim) (K L B : ℝ),
      ScopedGuardedPacket.Packet gs (fuel+32) (context gs dim D M ab mb ae).cfg st after
        ae dim env 0 D M (mb + st.base.eval env ae) (mb + st.base.eval env ae + 45)
        [(QromSourceSpine.outcome p).eval env ae]
        (QromSourceSpine.suffix p) (QromTargetSpine.suffixResult p.sigma base).1 P S J 0 K L B ∧
      B ≤ (576 : ℝ)^17 := by
  have hcnd := suffix_conditions gs fuel dim D M ab mb ae p base st env
    hc ha ht hr hca hct hda har hrm hdim
  obtain ⟨P,S,J,h⟩ :=
    (QromLocalQuantumDrafts.suffix gs fuel dim D M ab mb ae p base st).produced env hcnd
  have hbnd := QromDraftContinuity.suffix gs fuel dim D M ab mb ae p base st env hcnd
  obtain ⟨ho,hl,hh,hg,he⟩ := suffix_layout gs fuel dim D M ab mb ae p base st env
  rw [ho,hl,hh,hg,he] at h
  exact ⟨_,P,S,J,_,_,_,h,hbnd.2⟩

theorem leaf (gs : GadgetEnv) (fuel dim D M ab mb : Nat) (ae : ArrEnv)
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
    ∃ (after : Cursor) (P S : BaseCom dim) (J : DensityMat dim → DensityMat dim) (K L B : ℝ),
      ScopedGuardedPacket.Packet gs (fuel+33) (context gs dim D M ab mb ae).cfg st after
        ae dim env 0 D M (mb + st.base.eval env ae)
        (mb + st.base.eval env ae + 9*p.width.1.eval env ae) []
        (QromSourceSpine.leaf p) (QromTargetOutput.leafOutput p base) P S J 0 K L B ∧
      B ≤ (576 : ℝ)^(3*p.width.1.eval env ae) := by
  have hcnd := QromLeafQuantumLoop.conditions gs fuel dim D M ab mb ae p base st env
      hb hs hc ht hct hda har hrm hdim
  obtain ⟨P,S,J,h⟩ :=
    (QromLeafQuantumDraft.loop gs fuel dim D M ab mb ae p base st).produced env hcnd
  have hbnd := QromDraftContinuity.loop gs fuel dim D M ab mb ae p base st env hcnd
  obtain ⟨ho,hl,hh,hg,he⟩ := QromLeafQuantum.layout gs fuel dim D M ab mb ae p base st env
  rw [ho,hl,hh,hg,he] at h
  exact ⟨_,P,S,J,_,_,_,h,hbnd.2⟩

#verify_clean front
#verify_clean middle
#verify_clean suffix
#verify_clean leaf

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromBoundedPackets
