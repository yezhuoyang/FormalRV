import FormalRV.Examples.Grover.CZOccurrences
import FormalRV.QParamSpecPPM.PrimitiveRuns.PrimitiveRunRegion

set_option autoImplicit false

namespace FormalRV.Examples.Grover.CZRegion

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.RegionComposition FormalRV.QParamSpecPPM.PendingApproximation
open FormalRV.QParamSpecPPM.PrimitiveRunAllocation FormalRV.QParamSpecPPM.ExactRunComposition

structure Valid (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim D : Nat) (site a b : GExpr) : Prop where
  a_data : cfg.dataOff.eval env ae+a.eval env ae < D
  b_data : cfg.dataOff.eval env ae+b.eval env ae < D
  distinct : a.eval env ae ≠ b.eval env ae
  data_anc : D ≤ cfg.ancBase.eval env ae+site.eval env ae
  anc_rec : cfg.ancBase.eval env ae+site.eval env ae+3 ≤ cfg.mBase.eval env ae+st.base.eval env ae
  rec_meas : cfg.mBase.eval env ae+st.base.eval env ae+9 ≤ cfg.measAnc.eval env ae
  meas_dim : cfg.measAnc.eval env ae < dim

theorem valid (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim D : Nat) (site a b : GExpr) (h : Valid cfg st env ae dim D site a b) :
    CXCompilerCertificate.Valid cfg st env ae dim site a b :=
  CXCompilerCertificate.valid_of_regions cfg st env ae dim site a b
    (lt_of_lt_of_le h.a_data h.data_anc) (lt_of_lt_of_le h.b_data h.data_anc)
    h.distinct h.anc_rec h.rec_meas h.meas_dim

theorem raw_capsule (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim D : Nat) (site a b : GExpr) (h : Valid cfg st env ae dim D site a b) :
    Capsule dim D (cfg.measAnc.eval env ae)
      (cfg.mBase.eval env ae+st.base.eval env ae) (cfg.mBase.eval env ae+st.base.eval env ae+9)
      (CZCompiled.command cfg st env ae dim site a b)
      (CZCompilerCertificate.source dim env ae (cfg.dataOff.eval env ae) a b)
      (CZCompiled.junk cfg st env ae dim site a b) := by
  have hv := valid cfg st env ae dim D site a b h
  have hab : a ≠ b := fun he => h.distinct (congrArg (GExpr.eval env ae) he)
  have hl := approxLowersUpToJunkOn_zero_iff.mp (CZCompiled.closed cfg st env ae dim site a b hv).sound
  simp only [CZCompiled.command, CZCompiled.junk, CZCompiled.clean, CZCompiled.steps,
    PrimitiveRunCompiler.stageList, CZLocal.merge_eq a b hab] at hl ⊢
  apply PrimitiveRunRegion.capsule cfg st env ae dim D _ _ _ site _ _ _
    (CZLocal.ready cfg st env ae dim site a b hv)
    (by omega) (by have := h.data_anc; have := h.anc_rec; omega) h.rec_meas h.meas_dim
  · apply CZLocal.for_items cfg st site a b
    intro k hk r hr w hw
    rw [CZLocal.clean_eq cfg st env ae a b k r hr] at hw
    simp only [CXCompilerCertificate.pool, CXCompilerCertificate.record_value,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    apply (mem_pool _ _ _ _).mpr
    omega
  · apply CZLocal.for_items cfg st site a b
    intro k hk r hr w hw
    rw [CZLocal.touched_eq cfg st env ae site a b k r hr] at hw
    simp only [CXCompilerCertificate.privateWires, CXCompilerCertificate.ancilla,
      nexpr_eval, CXCompilerCertificate.record_value,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    have := h.data_anc
    have := h.anc_rec
    omega
  · intro w hw
    simp only [CZCompilerCertificate.source, ComFresh, BaseUCom.controlled_Rz, BaseUCom.Rz,
      BaseUCom.CNOT, BaseUCom.is_fresh]
    have := h.a_data
    have := h.b_data
    omega
  · exact hl

theorem command_congr {dim D M lo hi : Nat} {P Q S : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} (h : Capsule dim D M lo hi P S J)
    (he : ∀ ρ, c_eval Q ρ = c_eval P ρ) : Capsule dim D M lo hi Q S J := by
  refine ⟨h.ordered,h.record_after,h.record_before,h.syndrome_lt,?_,h.source_fresh,
    h.commutes,h.preserves_future,h.frame,h.resource_local⟩
  intro ρ hρ
  rw [he, h.lowering ρ hρ]

theorem capsule (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim D : Nat) (site a b : GExpr) (h : Valid cfg st env ae dim D site a b) :
    Capsule dim D (cfg.measAnc.eval env ae)
      (cfg.mBase.eval env ae+st.base.eval env ae) (cfg.mBase.eval env ae+st.base.eval env ae+9)
      (CZCompiled.threeCommand cfg st env ae dim site a b)
      (CZCompilerCertificate.source dim env ae (cfg.dataOff.eval env ae) a b)
      (CXCompilerCertificate.junk cfg st env ae dim site) := by
  have hab : a ≠ b := fun he => h.distinct (congrArg (GExpr.eval env ae) he)
  have hc := raw_capsule cfg st env ae dim D site a b h
  rw [CZCompiled.junk_model cfg st env ae dim site a b hab] at hc
  exact command_congr hc (fun ρ => (CZCompiled.command_model cfg st env ae dim site a b hab ρ).symm)

#verify_clean FormalRV.Examples.Grover.CZRegion.capsule

end FormalRV.Examples.Grover.CZRegion
