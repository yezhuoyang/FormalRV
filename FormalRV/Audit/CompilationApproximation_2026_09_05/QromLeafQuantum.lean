import FormalRV.Audit.CompilationApproximation_2026_09_05.QromLeafQuantumLoop

/-! The actual saved Lookup leaf has a quantum compiler certificate for every loop count. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromLeafQuantum

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open QromTargetParameters ContextualAllocation QromLocalQuantumDrafts QromLeafQuantumDraft

theorem layout (gs : GadgetEnv) (fuel dim D M ab mb : Nat) (ae : ArrEnv)
    (p : Parameters) (base : GExpr) (st : Cursor) (env : VarEnv) :
    (loop gs fuel dim D M ab mb ae p base st).out = QromTargetOutput.leafOutput p base ∧
    (loop gs fuel dim D M ab mb ae p base st).lo env = mb + st.base.eval env ae ∧
    (loop gs fuel dim D M ab mb ae p base st).hi env =
      mb + st.base.eval env ae + 9*p.width.1.eval env ae ∧
    (loop gs fuel dim D M ab mb ae p base st).guards env = [] ∧
    ((loop gs fuel dim D M ab mb ae p base st).bounds env).error = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · qppm_kernel_rfl
  · qppm_kernel_rfl
  · change mb + st.base.eval env ae +
      (ToCirc.recordPitch "j" p.width.1
        (ToCirc.mWidth (leafResult p (QromTargetOutput.leafInside base)).1)).eval env ae *
          (p.width.1.eval env ae - 0) = _
    rw [QromLeafQuantumLoop.pitch, Nat.sub_zero]
  · change (List.range (p.width.1.eval env ae - 0)).flatMap
      (fun k ↦ (branch gs fuel dim D M ab mb ae p (QromTargetOutput.leafInside base)
        (inside p base st)).guards (("j",0+k)::env)) = []
    have hg (e : VarEnv) := (QromLeafQuantumLayout.branch_layout gs fuel dim D M ab mb ae p
      (QromTargetOutput.leafInside base) (inside p base st) e).2.2.2.1
    simp [hg]
  · exact (loop gs fuel dim D M ab mb ae p base st).error_zero (by qppm_kernel_rfl) env

attribute [local irreducible] QromLeafQuantumDraft.loop

theorem packet (gs : GadgetEnv) (fuel dim D M ab mb : Nat) (ae : ArrEnv)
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
        (QromSourceSpine.leaf p) (QromTargetOutput.leafOutput p base) P S J 0 K L B := by
  obtain ⟨P,S,J,h⟩ := (loop gs fuel dim D M ab mb ae p base st).produced env
    (QromLeafQuantumLoop.conditions gs fuel dim D M ab mb ae p base st env
      hb hs hc ht hct hda har hrm hdim)
  obtain ⟨ho,hl,hh,hg,he⟩ := layout gs fuel dim D M ab mb ae p base st env
  rw [ho,hl,hh,hg,he] at h
  exact ⟨_,P,S,J,_,_,_,h⟩

#verify_clean layout
#verify_clean packet

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromLeafQuantum
