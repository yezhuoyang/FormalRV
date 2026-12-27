import FormalRV.QParamSpecPPM.AllocatorTransport.NamedCXAllocation

/-!
# Relocation of local compiler models by wire-address equality

This module relocates local compiler models exactly when their physical wire addresses are equal. The
proof normalizes production gadgets before comparing scalar resource parameters. The results are
`frame_ground`, `quarter_model` and `cx_model`.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.RotationPlacement

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc FormalRV.Descent
open FormalRV.QParamPPM.PauliBasisPin
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.FrameDictionary
open FormalRV.QParamSpecPPM.CXCompilerCertificate

theorem frame_ground (ae : ArrEnv) (dim : Nat) (env : VarEnv)
    (ab off : GExpr) (P : List PFactorS) :
    frameCom ae dim env ab off P = (groundAxis ab off ae env P).foldl
      (fun C f => Com.useq C (pauliCom dim f.qubit f.kind)) Com.cskip := by
  simp only [frameCom, groundAxis, List.foldl_map]

theorem quarter_model (cfg cfg' : Placement) (st st' : Cursor) (ae : ArrEnv)
    (dim : Nat) (env : VarEnv) (site site' : GExpr) (r : RotSym)
    (hq : ∀ f ∈ r.axis, f.reg = .q)
    (hD : cfg.dataOff.eval env ae = cfg'.dataOff.eval env ae)
    (hA : cfg.ancBase.eval env ae + site.eval env ae =
      cfg'.ancBase.eval env ae + site'.eval env ae)
    (hR : cfg.mBase.eval env ae + st.base.eval env ae =
      cfg'.mBase.eval env ae + st'.base.eval env ae)
    (hM : cfg.measAnc.eval env ae = cfg'.measAnc.eval env ae) :
    GenericQuarterCapsule.signedQuarter cfg st ae dim env site r =
      GenericQuarterCapsule.signedQuarter cfg' st' ae dim env site' r := by
  have hg : groundAxis cfg.ancBase cfg.dataOff ae env r.axis =
      groundAxis cfg'.ancBase cfg'.dataOff ae env r.axis := by
    rw [GenericQuarterCapsule.ground_data ae env _ _ _ hq,
      GenericQuarterCapsule.ground_data ae env _ _ _ hq, hD]
  have hf : frameCom ae dim env cfg.ancBase cfg.dataOff r.axis =
      frameCom ae dim env cfg'.ancBase cfg'.dataOff r.axis := by
    rw [frame_ground, frame_ground, hg]
  simp only [GenericQuarterCapsule.signedQuarter, GenericQuarterCapsule.quarterCom_eq,
    ← Nat.add_assoc, hA, hR, hM, hg, hf]

theorem cx_model (cfg cfg' : Placement) (st st' : Cursor) (ae : ArrEnv)
    (dim : Nat) (env : VarEnv) (site site' c t : GExpr)
    (hD : cfg.dataOff.eval env ae = cfg'.dataOff.eval env ae)
    (hA : cfg.ancBase.eval env ae + site.eval env ae =
      cfg'.ancBase.eval env ae + site'.eval env ae)
    (hR : cfg.mBase.eval env ae + st.base.eval env ae =
      cfg'.mBase.eval env ae + st'.base.eval env ae)
    (hM : cfg.measAnc.eval env ae = cfg'.measAnc.eval env ae) :
    command cfg st env ae dim site c t = command cfg' st' env ae dim site' c t := by
  have hi (k : Nat) (r : RotSym) (hq : ∀ f ∈ r.axis, f.reg = .q) :
      leafCommand cfg st env ae dim site k r = leafCommand cfg' st' env ae dim site' k r := by
    apply quarter_model _ _ _ _ _ _ _ _ _ _ hq hD
    · simpa only [nexpr_eval, ← Nat.add_assoc] using! congrArg (fun a => a+k) hA
    · simp only [stage_base, ← Nat.add_assoc, hR]
    · exact hM
  unfold command
  rw [hi 0 (joint c t) (axis_data c t _ (Or.inl rfl)),
    hi 1 (control c) (axis_data c t _ (Or.inr (Or.inl rfl))),
    hi 2 (target t) (axis_data c t _ (Or.inr (Or.inr rfl)))]

#verify_clean FormalRV.QParamSpecPPM.RotationPlacement.quarter_model
#verify_clean FormalRV.QParamSpecPPM.RotationPlacement.cx_model

end FormalRV.QParamSpecPPM.RotationPlacement
