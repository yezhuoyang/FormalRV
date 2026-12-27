import FormalRV.QParamSpecPPM.AllocatorTransport.RotationPlacement
import FormalRV.QParamSpecPPM.Capsules.GenericTLayout
import FormalRV.QParamSpecPPM.PrimitiveRuns.PrimitiveRotation

/-!
# Relocation across placements and parameter environments

This module relocates primitive gadgets across both placements and parameter environments: `frame`,
`quarter`, `injection` and `command`. Only physical-address equalities and the grounded Pauli operator are
required; no channel equality is assumed.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.PrimitiveRelocation
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc FormalRV.QParamPPM.PauliBasisPin
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.FrameDictionary

theorem frame (cfg cfg' : Placement) (ae ae' : ArrEnv) (dim : Nat)
    (env env' : VarEnv) (P P' : List PFactorS)
    (hP : groundAxis cfg.ancBase cfg.dataOff ae env P =
      groundAxis cfg'.ancBase cfg'.dataOff ae' env' P') :
    frameCom ae dim env cfg.ancBase cfg.dataOff P =
      frameCom ae' dim env' cfg'.ancBase cfg'.dataOff P' := by
  rw [RotationPlacement.frame_ground,RotationPlacement.frame_ground,hP]

theorem quarter (cfg cfg' : Placement) (st st' : Cursor) (ae ae' : ArrEnv)
    (dim : Nat) (env env' : VarEnv) (site site' : GExpr) (r r' : RotSym)
    (hneg : r.neg = r'.neg)
    (hP : groundAxis cfg.ancBase cfg.dataOff ae env r.axis =
      groundAxis cfg'.ancBase cfg'.dataOff ae' env' r'.axis)
    (hA : cfg.ancBase.eval env ae + site.eval env ae =
      cfg'.ancBase.eval env' ae' + site'.eval env' ae')
    (hR : cfg.mBase.eval env ae + st.base.eval env ae =
      cfg'.mBase.eval env' ae' + st'.base.eval env' ae')
    (hM : cfg.measAnc.eval env ae = cfg'.measAnc.eval env' ae') :
    GenericQuarterCapsule.signedQuarter cfg st ae dim env site r =
      GenericQuarterCapsule.signedQuarter cfg' st' ae' dim env' site' r' := by
  have hf := frame cfg cfg' ae ae' dim env env' r.axis r'.axis hP
  simp only [GenericQuarterCapsule.signedQuarter,GenericQuarterCapsule.quarterCom_eq,
    ← Nat.add_assoc,hA,hR,hM,hP,hf,hneg]

theorem injection (cfg cfg' : Placement) (st st' : Cursor) (ae ae' : ArrEnv)
    (dim : Nat) (env env' : VarEnv) (a b c a' b' c' : GExpr) (r r' : RotSym)
    (hneg : r.neg = r'.neg)
    (hP : groundAxis cfg.ancBase cfg.dataOff ae env r.axis =
      groundAxis cfg'.ancBase cfg'.dataOff ae' env' r'.axis)
    (hA : cfg.ancBase.eval env ae + a.eval env ae =
      cfg'.ancBase.eval env' ae' + a'.eval env' ae')
    (hB : cfg.ancBase.eval env ae + b.eval env ae =
      cfg'.ancBase.eval env' ae' + b'.eval env' ae')
    (hC : r.neg = true → cfg.ancBase.eval env ae + c.eval env ae =
      cfg'.ancBase.eval env' ae' + c'.eval env' ae')
    (hR : cfg.mBase.eval env ae + st.base.eval env ae =
      cfg'.mBase.eval env' ae' + st'.base.eval env' ae')
    (hM : cfg.measAnc.eval env ae = cfg'.measAnc.eval env' ae') (ρ : DensityMat dim) :
    c_eval (GenericTAllocation.injectionCommand cfg st ae dim env a b c r) ρ =
      c_eval (GenericTAllocation.injectionCommand cfg' st' ae' dim env' a' b' c' r') ρ := by
  have hf := frame cfg cfg' ae ae' dim env env' r.axis r'.axis hP
  cases hn : r.neg with
  | false =>
    have hn' := hneg.symm.trans hn
    rw [GenericTLayout.injection_positive_eq cfg st ae dim env a b c r hn,
      GenericTLayout.injection_positive_eq cfg' st' ae' dim env' a' b' c' r' hn']
    simp only [nexpr_eval,GenericTLayout.record_eval,← Nat.add_assoc,hA,hB,hR,hM,hP,hf]
  | true =>
    have hn' := hneg.symm.trans hn
    rw [GenericTLayout.injection_negative_channel cfg st ae dim env a b c r hn,
      GenericTLayout.injection_negative_channel cfg' st' ae' dim env' a' b' c' r' hn']
    simp only [nexpr_eval,GenericTLayout.record_eval,← Nat.add_assoc,hA,hB,hC hn,hR,hM,hP,hf]

theorem command (cfg cfg' : Placement) (st st' : Cursor) (ae ae' : ArrEnv)
    (dim : Nat) (env env' : VarEnv) (site site' : GExpr) (r r' : RotSym)
    (hdepth : PrimitiveRotation.depth r = PrimitiveRotation.depth r')
    (hneg : r.neg = r'.neg)
    (hP : groundAxis cfg.ancBase cfg.dataOff ae env r.axis =
      groundAxis cfg'.ancBase cfg'.dataOff ae' env' r'.axis)
    (hA : cfg.ancBase.eval env ae + site.eval env ae =
      cfg'.ancBase.eval env' ae' + site'.eval env' ae')
    (hR : cfg.mBase.eval env ae + st.base.eval env ae =
      cfg'.mBase.eval env' ae' + st'.base.eval env' ae')
    (hM : cfg.measAnc.eval env ae = cfg'.measAnc.eval env' ae') (ρ : DensityMat dim) :
    c_eval (PrimitiveRotation.command cfg st env ae site dim r) ρ =
      c_eval (PrimitiveRotation.command cfg' st' env' ae' site' dim r') ρ := by
  unfold PrimitiveRotation.command
  rw [hdepth]
  split
  · rw [frame cfg cfg' ae ae' dim env env' r.axis r'.axis hP]
  · rw [quarter cfg cfg' st st' ae ae' dim env env' site site' r r' hneg hP hA hR hM]
  · apply injection cfg cfg' st st' ae ae' dim env env' _ _ _ _ _ _ r r' hneg hP hA
    · simpa only [nexpr_eval,← Nat.add_assoc] using! congrArg (fun a => a+1) hA
    · intro _
      simpa only [nexpr_eval,← Nat.add_assoc] using! congrArg (fun a => a+2) hA
    · exact hR
    · exact hM
  · rfl

#verify_clean frame
#verify_clean quarter
#verify_clean injection
#verify_clean command
end FormalRV.QParamSpecPPM.PrimitiveRelocation
