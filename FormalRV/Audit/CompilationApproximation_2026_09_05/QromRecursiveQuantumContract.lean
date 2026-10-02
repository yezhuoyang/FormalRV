import FormalRV.Audit.CompilationApproximation_2026_09_05.QromQuantumGeometry
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthAllocation
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromLocalQuantum
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromLeafQuantum
import FormalRV.QParamSpecPPM.AllocatedCursorFacts
import FormalRV.QParamSpecPPM.ScopedPacketSplicing

/-! The recursive quantum compiler contract. Its inputs are source lookup, scalar geometry,
fuel, and explicit physical reservations. Quantum execution, target allocation, local frames,
cursor effects, and retained-record ranges are conclusions. Zero is the lowering error only;
the existing source-spec transport still includes inherited source approximation error. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromRecursiveQuantumContract

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ContextualAllocation QromTargetParameters QromSourceCallFacts QromQuantumGeometry
open QromAllDepthScoping QromAllDepthAllocation ClosedQromData QromLocalQuantumDrafts

def Certified (d : Nat) (p : Parameters) (base : GExpr) (out : QParamPPMAST) : Prop :=
  ∀ (gs : GadgetEnv) (sf dim dataEnd D M ab mb : Nat) (ae : ArrEnv) (env : VarEnv)
    (st : Cursor),
    gs.find lookup_source.name = some lookup_source → 16*d+64 ≤ sf →
    closedE base = true → closedE st.base = true → Geometry dataEnd D p →
    D ≤ ab + base.eval env ae →
    ab + base.eval env ae + sites d (value p.width) ≤ mb + st.base.eval env ae →
    mb + st.base.eval env ae + slots d (value p.width) ≤ M → M < dim →
    ∃ (after : Cursor) (P S : BaseCom dim) (J : DensityMat dim → DensityMat dim)
      (K L B : ℝ) (guards : List Nat),
      ScopedGuardedPacket.Packet gs sf (context gs dim D M ab mb ae).cfg st after ae dim env
        0 D M (mb + st.base.eval env ae) (mb + st.base.eval env ae + slots d (value p.width))
        guards (.call lookup_source.name p.args MapExpr.idM) out P S J 0 K L B ∧
      closedE after.base = true ∧
      (∀ e a, after.base.eval e a = st.base.eval e a + slots d (value p.width)) ∧
      (∀ r ∈ guards, value p.cb ≤ r ∧ r < value p.cb + (2^d-1))

theorem slots_zero (W : Nat) : slots 0 W = 9*W := by simp [slots]

theorem slots_succ (d W : Nat) : slots (d+1) W = 63+slots d W+9+slots d W+45 := by
  simp only [slots_eq, sites_succ]
  ring

theorem leaf_capsule (p : Parameters) (base : GExpr) :
    RecordAllocationCapsule.Capsule (QromTargetOutput.leafOutput p base) (9*value p.width) := by
  simpa only [QromTargetOutput.leafOutput, nexpr_eval, Nat.sub_zero, Nat.mul_comm, value] using
    RecordAllocationCapsule.loop "j" (.lit 0) p.width.1 rfl p.width.2
      (QromLocalAllocation.leaf_capsule p (QromTargetOutput.leafInside base))
      (QromLocalAllocation.leaf_layout p (QromTargetOutput.leafInside base))

theorem leaf (p : Parameters) (base : GExpr) (hn : value p.depth = 0) :
    Certified 0 p base (.ite (.nonzero p.depth.1) .nop (QromTargetOutput.leafOutput p base)) := by
  intro gs sf dim dataEnd D M ab mb ae env st hfound hf hb hs hgeo hda har hrm hdim
  obtain ⟨f,rfl⟩ : ∃ f, sf = f+35 := ⟨sf-35, by omega⟩
  have hD : dataEnd ≤ D := by
    have := hgeo.public_start
    have := hgeo.public_end
    omega
  rw [sites_zero] at har
  rw [slots_zero] at hrm
  obtain ⟨after,P,S,J,K,L,B,h⟩ := QromLeafQuantum.packet gs f dim D M ab mb ae p base st env
    hb hs (by rw [eval_index]; exact lt_of_lt_of_le hgeo.ctl_bound hD)
    (by intro k hk; rw [wire_eval]; exact lt_of_lt_of_le (hgeo.wire_bound k (by simpa using hk)) hD)
    (by intro k hk; rw [eval_index, wire_eval]; exact hgeo.wire_control k (by simpa using hk))
    hda (by simpa only [eval_index] using har) (by simpa only [eval_index] using hrm) hdim
  have hcur := h.allocated.cursor (leaf_capsule p base) hs
  have hi := h.selected_false (.nonzero p.depth.1)
    (by simp [GPred.eval, eval_index, hn])
    (a := .seq (QromSourceSpine.front p)
      (.seq (.call lookup_source.name p.high.args MapExpr.idM)
        (.seq (QromSourceSpine.middle p)
          (.seq (.call lookup_source.name p.low.args MapExpr.idM) (QromSourceSpine.suffix p)))))
  have hbody : ScopedGuardedPacket.Packet gs (f+34) (context gs dim D M ab mb ae).cfg st
      ⟨after.base,st.cmap⟩ ae dim env 0 D M (mb+st.base.eval env ae)
      (mb+st.base.eval env ae+9*value p.width) [] (QromSourceSpine.body p)
      (.ite (.nonzero p.depth.1) .nop (QromTargetOutput.leafOutput p base)) P S J 0 K L B := by
    rw [QromSourceSpine.body_pin]
    simpa only [eval_index] using hi
  refine ⟨⟨after.base,st.cmap⟩,P,S,J,K,L,B,[],?_,hcur.1,?_,by simp⟩
  · simpa only [slots_zero] using QromSourceCallFacts.packet p hfound (by omega) hbody
  · simpa only [slots_zero] using hcur.2

#verify_clean slots_zero
#verify_clean slots_succ
#verify_clean leaf_capsule
#verify_clean leaf

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromRecursiveQuantumContract
