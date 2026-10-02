import FormalRV.Audit.CompilationApproximation_2026_09_05.QromQuantitativeContract
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromQuantumReadOnly

/-! Assemble a complete recursive Lookup node from its two recursively proved children and
the three accepted local compiler packets. Resource cursors and public guard disjointness
are discharged from the actual child offsets and scalar geometry. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromQuantitativeStep

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM ContextualAllocation ScopedGuardedPacket
open QromTargetParameters QromSourceCallFacts QromQuantumGeometry QromQuantumReadOnly
open QromTargetSpine QromAllDepthScoping QromAllDepthAllocation QromQuantitativeContract
open QromRecursiveQuantumContract (slots_succ)
open QromLocalQuantumDrafts ClosedQromData ClosedScopeSpine

theorem step (child parent : ℝ → Prop)
    (hcombine : ∀ Bf B1 Bm B2 Bs : ℝ,
      0 ≤ Bf → 0 ≤ B1 → 0 ≤ Bm → 0 ≤ B2 → 0 ≤ Bs →
      Bf ≤ 576^12 → child B1 → Bm ≤ 576^3 → child B2 → Bs ≤ 576^17 →
      parent (Bs*B2*Bm*B1*Bf)) (d : Nat) (p : Parameters) (base n1 n2 : GExpr)
    (hd : value p.depth = d+1) (hb : closedE base = true)
    (hc1 : closedE n1 = true) (hc2 : closedE n2 = true)
    (hw1 : n1.eval [] [] = base.eval [] []+21+sites d (value p.width))
    (hw2 : n2.eval [] [] = n1.eval [] []+3+sites d (value p.width))
    (ctx : QromTargetOutput.Context p.sigma base n1) (out1 out2 : QParamPPMAST)
    (ih1 : Certified child d p.high (advance base 21) out1)
    (ih2 : Certified child d p.low (advance n1 3) out2) :
    Certified parent (d+1) p base (.ite (.nonzero p.depth.1) (ctx.fill out1 out2 n2) .nop) := by
  intro gs sf dim dataEnd D M ab mb ae env st hfound hFuel _ hs hgeo hda har hrm hdim
  obtain ⟨f,rfl⟩ : ∃ f, sf = f+40 := ⟨sf-40, by omega⟩
  have hD : dataEnd ≤ D := by
    have := hgeo.public_start
    have := hgeo.public_end
    omega
  have hw := local_wires hgeo d hd env ae
  have hpub := hgeo.public_start
  have hend := hgeo.public_end
  have hp : 0 < 2^d := by positivity
  have he := outcome_eval p d hd env ae
  have hr : dataEnd ≤ (QromSourceSpine.outcome p).eval env ae ∧
      (QromSourceSpine.outcome p).eval env ae < D := by
    rw [hd, pow_succ] at hend
    rw [he, pow_succ]
    omega
  have hn1 : n1.eval env ae = base.eval env ae+21+sites d (value p.width) := by
    simpa only [closedE_eval n1 hc1 env ae, closedE_eval base hb env ae] using hw1
  have hn2 : n2.eval env ae = n1.eval env ae+3+sites d (value p.width) := by
    simpa only [closedE_eval n2 hc2 env ae, closedE_eval n1 hc1 env ae] using hw2
  rw [sites_succ] at har
  rw [slots_succ] at hrm
  obtain ⟨s1,Pf,Sf,Jf,Kf,Lf,Bf,hf,hBf⟩ := QromBoundedPackets.front gs (f+5) dim D M ab mb
    ae p base st env (lt_of_lt_of_le hw.1 hD) (lt_of_lt_of_le hw.2.1 hD)
    (lt_of_lt_of_le hw.2.2.1 hD) hw.2.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2
    hda (by omega) (by omega) hdim
  have cs1 := hf.allocated.cursor (QromLocalAllocation.front_capsule p.sigma base) hs
  have es1 := cs1.2 env ae
  obtain ⟨s2,P1,S1,J1,K1,L1,B1,G1,h1,cs2,es2,rg1,hB1⟩ := ih1 gs (f+36) dim dataEnd D M ab mb
    ae env s1 hfound (by omega) (advance_closed base 21 hb) cs1.1 (high_geometry hgeo d hd)
    (by rw [advance_eval]; omega) (by
      change ab+(advance base 21).eval env ae+sites d (value p.width) ≤ mb+s1.base.eval env ae
      rw [advance_eval]
      omega)
    (by change mb+s1.base.eval env ae+slots d (value p.width) ≤ M; omega) hdim
  change ∀ e a, s2.base.eval e a = s1.base.eval e a+slots d (value p.width) at es2
  have es2' := es2 env ae
  obtain ⟨s3,Pm,Sm,Jm,Km,Lm,Bm,hm,hBm⟩ := QromBoundedPackets.middle gs (f+3) dim D M ab mb
    ae p n1 s2 env (lt_of_lt_of_le hw.1 hD) (lt_of_lt_of_le hw.2.2.1 hD) hw.2.2.2.2.1
    (by omega) (by omega) (by omega) hdim
  have cs3 := hm.allocated.cursor (QromLocalAllocation.middle_capsule p.sigma n1) cs2
  have es3 := cs3.2 env ae
  obtain ⟨s4,P2,S2,J2,K2,L2,B2,G2,h2,cs4,es4,rg2,hB2⟩ := ih2 gs (f+34) dim dataEnd D M ab mb
    ae env s3 hfound (by omega) (advance_closed n1 3 hc1) cs3.1 (low_geometry hgeo d hd)
    (by rw [advance_eval]; omega) (by
      change ab+(advance n1 3).eval env ae+sites d (value p.width) ≤ mb+s3.base.eval env ae
      rw [advance_eval]
      omega)
    (by change mb+s3.base.eval env ae+slots d (value p.width) ≤ M; omega) hdim
  change ∀ e a, s4.base.eval e a = s3.base.eval e a+slots d (value p.width) at es4
  have es4' := es4 env ae
  obtain ⟨s5,Ps,Ss,Js,Ks,Ls,Bs,hsuf,hBs⟩ := QromBoundedPackets.suffix gs (f+2) dim D M ab mb
    ae p n2 s4 env (lt_of_lt_of_le hw.1 hr.1) (lt_of_lt_of_le hw.2.1 hr.1)
    (lt_of_lt_of_le hw.2.2.1 hr.1) hr.2 hw.2.2.2.1 hw.2.2.2.2.1
    (by omega) (by omega) (by omega) hdim
  have cs5 := hsuf.allocated.cursor (QromLocalAllocation.suffix_capsule p.sigma n2) cs4
  have g1bounds (r : Nat) (hg : r ∈ G1) :
      dataEnd ≤ r ∧ r < value p.cb+2^d-1 := by
    have h := rg1 r hg
    change value p.cb ≤ r ∧ r < value p.cb+(2^d-1) at h
    omega
  have g2bounds (r : Nat) (hg : r ∈ G2) :
      dataEnd ≤ r ∧ r < (QromSourceSpine.outcome p).eval env ae := by
    have h := rg2 r hg
    change value p.cb+2^(value p.depth-1)-1 ≤ r ∧
      r < (value p.cb+2^(value p.depth-1)-1)+(2^d-1) at h
    rw [hd] at h
    simp only [Nat.add_sub_cancel] at h
    rw [he, pow_succ]
    omega
  have smSupport := middle_supported gs (f+34) dim dataEnd D p env ae hgeo d hd
  have suSupport := suffix_supported gs (f+18) dim dataEnd D p env ae hgeo d hd
  have suffix_read (r : Nat) (hdata : dataEnd ≤ r)
      (hbefore : r < (QromSourceSpine.outcome p).eval env ae) : ClassicalRead.ReadOnly r Ss := by
    have h := suSupport.readOnly r (by omega)
    rw [ScopedProductionCore.source_eq hsuf.source] at h
    exact h
  have read2 : GuardedRegionComposition.ReadsOnly G2 Ss := by
    intro r hg
    exact suffix_read r (g2bounds r hg).1 (g2bounds r hg).2
  have e34 : mb+s4.base.eval env ae = mb+s3.base.eval env ae+slots d (value p.width) := by
    change s4.base.eval env ae = s3.base.eval env ae+slots d (value p.width) at es4'
    omega
  rw [e34] at hsuf
  have two := h2.seq hsuf read2
  have e23 : mb+s3.base.eval env ae = mb+s2.base.eval env ae+9 := by omega
  rw [e23] at two
  rw [ctx.middle_pin] at hm
  have mid := hm.splice ctx.ms two (by intro r hg; cases hg)
  have read1 : GuardedRegionComposition.ReadsOnly G1
      (Com.useq Sm (Com.useq S2 Ss)) := by
    intro r hg
    have hg1 := g1bounds r hg
    have rm := smSupport.readOnly r (by omega)
    rw [ScopedProductionCore.source_eq hm.source] at rm
    have rc := call_readOnly gs (f+34) dim dataEnd D p.low env ae (low_geometry hgeo d hd)
      hfound (by rw [low_depth p d hd]; omega) r hg1.1 (Or.inl (by
        change r < value p.cb+2^(value p.depth-1)-1
        rw [hd]
        simpa only [Nat.add_sub_cancel] using hg1.2))
    rw [ScopedProductionCore.source_eq h2.source] at rc
    exact ⟨rm,rc,suffix_read r hg1.1 (by rw [he, pow_succ]; omega)⟩
  have e12 : mb+s2.base.eval env ae = mb+s1.base.eval env ae+slots d (value p.width) := by
    change s2.base.eval env ae = s1.base.eval env ae+slots d (value p.width) at es2'
    omega
  rw [e12] at mid
  have one := h1.seq mid read1
  have e01 : mb+s1.base.eval env ae = mb+st.base.eval env ae+63 := by omega
  rw [e01] at one
  rw [ctx.front_pin] at hf
  have whole := hf.splice ctx.fs one (by intro r hg; cases hg)
  have end_eq : mb+st.base.eval env ae+63+slots d (value p.width)+9+
      slots d (value p.width)+45 = mb+st.base.eval env ae+slots (d+1) (value p.width) := by
    rw [slots_succ]
    omega
  simp only [mul_zero, zero_mul, add_zero, List.nil_append] at whole
  rw [end_eq] at whole
  have selected := whole.selected_true (.nonzero p.depth.1)
    (by simp [GPred.eval, eval_index, hd]) (b := QromSourceSpine.leaf p)
  have hbody : Packet gs (f+39) (context gs dim D M ab mb ae).cfg st ⟨s5.base,st.cmap⟩
      ae dim env 0 D M (mb+st.base.eval env ae)
      (mb+st.base.eval env ae+slots (d+1) (value p.width))
      (G1 ++ G2 ++ [(QromSourceSpine.outcome p).eval env ae]) (QromSourceSpine.body p)
      (.ite (.nonzero p.depth.1) (ctx.fill out1 out2 n2) .nop)
      (Com.useq Pf (Com.useq P1 (Com.useq Pm (Com.useq P2 Ps))))
      (Com.useq Sf (Com.useq S1 (Com.useq Sm (Com.useq S2 Ss))))
      ((((Js ∘ J2) ∘ Jm) ∘ J1) ∘ Jf) 0 (Ks*K2*Km*K1*Kf)
      (Ls*L2*Lm*L1*Lf) (Bs*B2*Bm*B1*Bf) := by
    rw [QromSourceSpine.body_pin]
    simpa only [QromTargetOutput.Context.fill, List.append_assoc] using selected
  refine ⟨⟨s5.base,st.cmap⟩,_,_,_,_,_,_,_,QromSourceCallFacts.packet p hfound (by omega) hbody,
    cs5.1,?_,?_,hcombine Bf B1 Bm B2 Bs hf.region.junk_amp_nonneg
      h1.region.junk_amp_nonneg hm.region.junk_amp_nonneg h2.region.junk_amp_nonneg
      hsuf.region.junk_amp_nonneg hBf hB1 hBm hB2 hBs⟩
  · intro e a
    have ha1 := cs1.2 e a
    have ha2 := es2 e a
    have ha3 := cs3.2 e a
    have ha4 := es4 e a
    have ha5 := cs5.2 e a
    change s5.base.eval e a = st.base.eval e a+slots (d+1) (value p.width)
    change s2.base.eval e a = s1.base.eval e a+slots d (value p.width) at ha2
    change s4.base.eval e a = s3.base.eval e a+slots d (value p.width) at ha4
    rw [slots_succ]
    omega
  · intro r hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with (hg | hg) | hg
    · have h := rg1 r hg
      change value p.cb ≤ r ∧ r < value p.cb+(2^d-1) at h
      rw [pow_succ]
      omega
    · have h := rg2 r hg
      change value p.cb+2^(value p.depth-1)-1 ≤ r ∧
        r < (value p.cb+2^(value p.depth-1)-1)+(2^d-1) at h
      rw [hd] at h
      simp only [Nat.add_sub_cancel] at h
      rw [pow_succ]
      omega
    · rw [hg,he,pow_succ]
      omega

#verify_clean step

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromQuantitativeStep
