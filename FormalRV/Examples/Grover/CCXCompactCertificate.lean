import FormalRV.Examples.Grover.CCXCompactResources

/-! Exact local CCX lowering on the actual compact resource schedule. The local gate
dictionary, Clifford merger, and each physical quarter/T cell are checked independently. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace FormalRV.Examples.Grover.CCXCompact
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.PrimitiveRotation FormalRV.QParamSpecPPM.PrimitiveRunAllocation
open FormalRV.QParamSpecPPM.ExactRunComposition FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.PendingApproximation FormalRV.QParamSpecPPM.CheckedCompilation
open FormalRV.QParamSpecPPM.RegionComposition

theorem flush_certificate (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim D : Nat) (site a b t : GExpr) (h : Valid cfg st env ae dim D site a b t) :
    FlushCertificate.Certificate dim env ae (cfg.dataOff.eval env ae) (rotations a b t)
      (clean cfg st env ae dim site a b t) (command cfg st env ae dim site a b t)
      (junk cfg st env ae dim site a b t) 0 := by
  rw [← rotation_pin cfg st site a b t]
  have hs := support cfg st env ae dim D site a b t h
  apply PrimitiveItemsCertificate.certificate cfg env ae dim _ (List.range D)
  refine ⟨?_, ?_, ?_, hs.resources, ?_, ?_, hs.cleanBounded, hs.separated⟩
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    exact ⟨(layout_bounds a b t x hx).1, (layout_bounds a b t x hx).2.1⟩
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    exact row_valid cfg st env ae dim D site a b t h x hx
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    simpa only [List.mem_range] using row_data cfg st env ae dim D site a b t h x hx
  · intro i hi w hw hin
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    have hh := row_touched cfg st env ae site a b t x hx w hw
    have := List.mem_range.mp hin
    have := h.data_anc; have := h.anc_rec; omega
  · intro i hi w hw hin
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    have hh := row_clean cfg st env ae site a b t x hx w hw
    have := List.mem_range.mp hin
    have := h.data_anc; have := h.anc_rec; have := h.rec_meas; omega

theorem closed (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim D : Nat) (site a b t : GExpr) (h : Valid cfg st env ae dim D site a b t) :
    PendingCertificate.Certificate dim ae
      (.closed site ⟨CCXCompilerCertificate.rotations a b t,CCXCompilerCertificate.distinct a b t,site⟩)
      env (cfg.dataOff.eval env ae) (.CCX a b t)
      (PendingRun.flush ⟨CCXCompilerCertificate.rotations a b t,CCXCompilerCertificate.distinct a b t,site⟩)
      (clean cfg st env ae dim site a b t) (command cfg st env ae dim site a b t)
      (CCXCompilerCertificate.source dim env ae (cfg.dataOff.eval env ae) a b t)
      (junk cfg st env ae dim site a b t) 0 := by
  have hD : D<dim := by have := h.data_anc; have := h.anc_rec; have := h.rec_meas; have := h.meas_dim; omega
  have ha := lt_trans h.a_data hD
  have hb := lt_trans h.b_data hD
  have ht := lt_trans h.t_data hD
  apply PendingCertificate.Certificate.run_close
    (CCXCompilerCertificate.dictionary dim env ae _ a b t ha hb ht h.ab h.at_ h.bt)
  refine ⟨CCXCompilerSyntax.Axis a b t,?_,CCXCompilerSyntax.good_run a b t,
    CCXCompilerSyntax.axes_commute dim env ae _ a b t ha hb ht h.ab h.at_ h.bt⟩
  simpa only [merge_eq] using flush_certificate cfg st env ae dim D site a b t h

theorem lowering (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim D : Nat) (site a b t : GExpr) (h : Valid cfg st env ae dim D site a b t) :
    LowersUpToJunkOn (clean cfg st env ae dim site a b t)
      (command cfg st env ae dim site a b t)
      (CCXCompilerCertificate.source dim env ae (cfg.dataOff.eval env ae) a b t)
      (junk cfg st env ae dim site a b t) :=
  approxLowersUpToJunkOn_zero_iff.mp (closed cfg st env ae dim D site a b t h).sound

theorem capsule (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim D : Nat) (site a b t : GExpr) (h : Valid cfg st env ae dim D site a b t) :
    Capsule dim D (cfg.measAnc.eval env ae) (slot cfg st env ae 0) (slot cfg st env ae 0+63)
      (command cfg st env ae dim site a b t)
      (CCXCompilerCertificate.source dim env ae (cfg.dataOff.eval env ae) a b t)
      (junk cfg st env ae dim site a b t) := by
  apply PrimitiveItemsRegion.capsule cfg env ae dim D _ _ _ _ _
    (support cfg st env ae dim D site a b t h)
    (by omega) (by have := h.data_anc; have := h.anc_rec; omega) h.rec_meas h.meas_dim
  · intro i hi w hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    exact (mem_pool _ _ _ _).mpr (row_clean cfg st env ae site a b t x hx w hw)
  · intro i hi w hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    have hh := row_touched cfg st env ae site a b t x hx w hw
    have := h.data_anc; have := h.anc_rec; omega
  · intro w hw
    simp only [CCXCompilerCertificate.source,ComFresh,BaseUCom.CCX,BaseUCom.H,BaseUCom.CNOT,BaseUCom.TDAG,BaseUCom.T,BaseUCom.Rz,BaseUCom.is_fresh]
    have := h.a_data; have := h.b_data; have := h.t_data
    omega
  · exact lowering cfg st env ae dim D site a b t h

#verify_clean flush_certificate
#verify_clean closed
#verify_clean lowering
#verify_clean capsule
end FormalRV.Examples.Grover.CCXCompact

