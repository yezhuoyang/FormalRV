import FormalRV.Examples.Grover.CompactRelocation
import FormalRV.Examples.Grover.MCZModel

/-! Scalar model bridges for the actual symbolic local cells. These are physical
address equalities; their quantum equations follow from proved relocation. -/
set_option autoImplicit false
namespace FormalRV.Examples.Grover.CompactModelBridge
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.PauliBasisPin FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.ContextualAllocation

theorem ccx (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (site a b t : GExpr) (A B T AB MB M : Nat)
    (ha : cfg.dataOff.eval env ae+a.eval env ae=A)
    (hb : cfg.dataOff.eval env ae+b.eval env ae=B)
    (ht : cfg.dataOff.eval env ae+t.eval env ae=T)
    (hA : cfg.ancBase.eval env ae+site.eval env ae=AB)
    (hR : cfg.mBase.eval env ae+st.base.eval env ae=MB)
    (hM : cfg.measAnc.eval env ae=M) (ρ : DensityMat dim) :
    c_eval (CCXCompact.command cfg st env ae dim site a b t) ρ =
      c_eval (MCZModel.ccx dim A B T AB MB M) ρ := by
  apply CompactRelocation.command
  all_goals simpa only [MCZModel.cfg,MCZModel.cursor,nexpr_eval,Nat.zero_add,Nat.add_zero]
    using (by assumption)

theorem cz_leaf (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (site : GExpr) (AB MB M k : Nat) (r r' : RotSym)
    (hn : r.neg=r'.neg)
    (hP : groundAxis cfg.ancBase cfg.dataOff ae env r.axis =
      groundAxis (.lit AB) (.lit 0) [] [] r'.axis)
    (hA : cfg.ancBase.eval env ae+site.eval env ae=AB)
    (hR : cfg.mBase.eval env ae+st.base.eval env ae=MB)
    (hM : cfg.measAnc.eval env ae=M) :
    CXCompilerCertificate.leafCommand cfg st env ae dim site k r =
      CXCompilerCertificate.leafCommand (MCZModel.cfg AB MB M) MCZModel.cursor [] [] dim (.lit 0) k r' := by
  apply PrimitiveRelocation.quarter _ _ _ _ _ _ _ _ _ _ _ _ _ hn hP
  · simpa only [MCZModel.cfg,nexpr_eval,Nat.zero_add,← Nat.add_assoc] using congrArg (fun a => a+k) hA
  · simpa only [CXCompilerCertificate.stage_base,MCZModel.cfg,MCZModel.cursor,nexpr_eval,
      Nat.zero_add,← Nat.add_assoc] using congrArg (fun a => a+3*k) hR
  · exact hM

theorem cz (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (site a b : GExpr) (A B AB MB M : Nat)
    (ha : cfg.dataOff.eval env ae+a.eval env ae=A)
    (hb : cfg.dataOff.eval env ae+b.eval env ae=B)
    (hA : cfg.ancBase.eval env ae+site.eval env ae=AB)
    (hR : cfg.mBase.eval env ae+st.base.eval env ae=MB)
    (hM : cfg.measAnc.eval env ae=M) (ρ : DensityMat dim) :
    c_eval (CZCompiled.threeCommand cfg st env ae dim site a b) ρ =
      c_eval (MCZModel.cz dim A B AB MB M) ρ := by
  have h0 := cz_leaf cfg st env ae dim site AB MB M 0 (CZLocal.r0 a) (CZLocal.r0 (.lit A)) rfl
    (by simp only [CZLocal.r0,groundAxis,List.map_cons,List.map_nil,wireOf,nexpr_eval,ha,Nat.zero_add]) hA hR hM
  have h1 := cz_leaf cfg st env ae dim site AB MB M 1 (CZLocal.r1 b) (CZLocal.r1 (.lit B)) rfl
    (by simp only [CZLocal.r1,groundAxis,List.map_cons,List.map_nil,wireOf,nexpr_eval,hb,Nat.zero_add]) hA hR hM
  have h2 := cz_leaf cfg st env ae dim site AB MB M 2 (CZLocal.r2 a b) (CZLocal.r2 (.lit A) (.lit B)) rfl
    (by simp only [CZLocal.r2,groundAxis,List.map_cons,List.map_nil,wireOf,nexpr_eval,ha,hb,Nat.zero_add]) hA hR hM
  simp only [CZCompiled.threeCommand,MCZModel.cz,h0,h1,h2]

theorem ccx_ground (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (site a b t : GExpr) (ρ : DensityMat dim) :
    c_eval (CCXCompact.command cfg st env ae dim site a b t) ρ =
      c_eval (MCZModel.ccx dim (cfg.dataOff.eval env ae+a.eval env ae)
        (cfg.dataOff.eval env ae+b.eval env ae) (cfg.dataOff.eval env ae+t.eval env ae)
        (cfg.ancBase.eval env ae+site.eval env ae) (cfg.mBase.eval env ae+st.base.eval env ae)
        (cfg.measAnc.eval env ae)) ρ :=
  ccx cfg st env ae dim site a b t _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl ρ

theorem cz_ground (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (site a b : GExpr) (ρ : DensityMat dim) :
    c_eval (CZCompiled.threeCommand cfg st env ae dim site a b) ρ =
      c_eval (MCZModel.cz dim (cfg.dataOff.eval env ae+a.eval env ae)
        (cfg.dataOff.eval env ae+b.eval env ae)
        (cfg.ancBase.eval env ae+site.eval env ae) (cfg.mBase.eval env ae+st.base.eval env ae)
        (cfg.measAnc.eval env ae)) ρ :=
  cz cfg st env ae dim site a b _ _ _ _ _ rfl rfl rfl rfl rfl ρ

#verify_clean ccx_ground
#verify_clean cz_ground
#verify_clean ccx
#verify_clean cz
end FormalRV.Examples.Grover.CompactModelBridge

