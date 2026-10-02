import FormalRV.Audit.CompilationApproximation_2026_09_05.QromLocalQuantumLayout

/-! Quantum compiler certificates for the saved Lookup blocks, from scalar input conditions.
The source channel and allocated target channel are constructed by existing compiler rules. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromLocalQuantum

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open QromTargetParameters ContextualAllocation QromLocalQuantumDrafts
open QromLocalQuantumConditions QromLocalQuantumLayout

attribute [local irreducible] QromLocalQuantumDrafts.front QromLocalQuantumDrafts.middle
  QromLocalQuantumDrafts.suffix

theorem front_packet (gs : GadgetEnv) (fuel dim D M ab mb : Nat) (ae : ArrEnv)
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
        (QromSourceSpine.front p) (QromTargetSpine.prefixResult p.sigma base).1 P S J 0 K L B := by
  obtain ⟨P,S,J,h⟩ := (front gs fuel dim D M ab mb ae p base st).produced env
    (front_conditions gs fuel dim D M ab mb ae p base st env hc ha ht hca hct hat hda har hrm hdim)
  obtain ⟨ho,hl,hh,hg,he⟩ := front_layout gs fuel dim D M ab mb ae p base st env
  rw [ho,hl,hh,hg,he] at h
  exact ⟨_,P,S,J,_,_,_,h⟩

theorem middle_packet (gs : GadgetEnv) (fuel dim D M ab mb : Nat) (ae : ArrEnv)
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
        (QromSourceSpine.middle p) (QromTargetSpine.middleResult p.sigma base).1 P S J 0 K L B := by
  obtain ⟨P,S,J,h⟩ := (middle gs fuel dim D M ab mb ae p base st).produced env
    (middle_conditions gs fuel dim D M ab mb ae p base st env hc ht hct hda har hrm hdim)
  obtain ⟨ho,hl,hh,hg,he⟩ := middle_layout gs fuel dim D M ab mb ae p base st env
  rw [ho,hl,hh,hg,he] at h
  exact ⟨_,P,S,J,_,_,_,h⟩

#verify_clean front_packet
#verify_clean middle_packet

theorem suffix_packet (gs : GadgetEnv) (fuel dim D M ab mb : Nat) (ae : ArrEnv)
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
        (QromSourceSpine.suffix p) (QromTargetSpine.suffixResult p.sigma base).1 P S J 0 K L B := by
  obtain ⟨P,S,J,h⟩ := (suffix gs fuel dim D M ab mb ae p base st).produced env
    (suffix_conditions gs fuel dim D M ab mb ae p base st env hc ha ht hr hca hct hda har hrm hdim)
  obtain ⟨ho,hl,hh,hg,he⟩ := suffix_layout gs fuel dim D M ab mb ae p base st env
  rw [ho,hl,hh,hg,he] at h
  exact ⟨_,P,S,J,_,_,_,h⟩

#verify_clean suffix_packet

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromLocalQuantum
