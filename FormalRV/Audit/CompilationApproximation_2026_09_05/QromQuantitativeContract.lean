import FormalRV.Audit.CompilationApproximation_2026_09_05.QromRecursiveQuantumContract
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromBoundedPackets

/-! A quantitative refinement of the existing recursive compiler contract. The added scalar
predicate is a conclusion about the constructed witness, never an assumed quantum equation. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromQuantitativeContract

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ContextualAllocation QromTargetParameters QromSourceCallFacts QromQuantumGeometry
open QromAllDepthScoping QromAllDepthAllocation ClosedQromData QromLocalQuantumDrafts
open QromRecursiveQuantumContract (slots_zero slots_succ leaf_capsule)

def Certified (limit : ℝ → Prop) (d : Nat) (p : Parameters) (base : GExpr)
    (out : QParamPPMAST) : Prop :=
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
      (∀ r ∈ guards, value p.cb ≤ r ∧ r < value p.cb + (2^d-1)) ∧ limit B

theorem forget {limit : ℝ → Prop} {d : Nat} {p : Parameters} {base : GExpr}
    {out : QParamPPMAST} (h : Certified limit d p base out) :
    QromRecursiveQuantumContract.Certified d p base out := by
  intro gs sf dim dataEnd D M ab mb ae env st hf hsf hb hs hg hda har hrm hm
  obtain ⟨after,P,S,J,K,L,B,G,hp,hc,he,hr,_⟩ :=
    h gs sf dim dataEnd D M ab mb ae env st hf hsf hb hs hg hda har hrm hm
  exact ⟨after,P,S,J,K,L,B,G,hp,hc,he,hr⟩

theorem trivial {d : Nat} {p : Parameters} {base : GExpr} {out : QParamPPMAST}
    (h : QromRecursiveQuantumContract.Certified d p base out) :
    Certified (fun _ ↦ True) d p base out := by
  intro gs sf dim dataEnd D M ab mb ae env st hf hsf hb hs hg hda har hrm hm
  obtain ⟨after,P,S,J,K,L,B,G,hp,hc,he,hr⟩ :=
    h gs sf dim dataEnd D M ab mb ae env st hf hsf hb hs hg hda har hrm hm
  exact ⟨after,P,S,J,K,L,B,G,hp,hc,he,hr,True.intro⟩

theorem leaf (p : Parameters) (base : GExpr) (hn : value p.depth = 0) :
    Certified (fun B ↦ B ≤ (576 : ℝ)^(3*value p.width)) 0 p base
      (.ite (.nonzero p.depth.1) .nop (QromTargetOutput.leafOutput p base)) := by
  intro gs sf dim dataEnd D M ab mb ae env st hfound hf hb hs hgeo hda har hrm hdim
  obtain ⟨f,rfl⟩ : ∃ f, sf = f+35 := ⟨sf-35, by omega⟩
  have hD : dataEnd ≤ D := by
    have := hgeo.public_start
    have := hgeo.public_end
    omega
  rw [sites_zero] at har
  rw [slots_zero] at hrm
  obtain ⟨after,P,S,J,K,L,B,h,hB⟩ := QromBoundedPackets.leaf gs f dim D M ab mb ae p base st env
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
  refine ⟨⟨after.base,st.cmap⟩,P,S,J,K,L,B,[],?_,hcur.1,?_,by simp,
    by simpa only [eval_index] using hB⟩
  · simpa only [slots_zero] using QromSourceCallFacts.packet p hfound (by omega) hbody
  · simpa only [slots_zero] using hcur.2

#verify_clean forget
#verify_clean trivial
#verify_clean leaf

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromQuantitativeContract
