import FormalRV.Examples.Grover.CCXCompact
import FormalRV.QParamSpecPPM.PrimitiveRuns.PrimitiveRelocation

/-! The compact CCX command depends only on physical addresses and evaluated data
operands. This reuses primitive relocation and composes its exact channel conclusions. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Examples.Grover.CompactRelocation

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc FormalRV.QParamPPM.PauliBasisPin
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ExactRunComposition FormalRV.QParamSpecPPM.PrimitiveRunAllocation

theorem commandFrom_congr {dim : Nat} {as bs : List (Step dim)}
    (h : List.Forall₂ (fun a b => ∀ ρ, c_eval a.command ρ = c_eval b.command ρ) as bs)
    (A B : BaseCom dim) (hAB : ∀ ρ, c_eval A ρ = c_eval B ρ) :
    ∀ ρ, c_eval (commandFrom as A) ρ = c_eval (commandFrom bs B) ρ := by
  induction h generalizing A B with
  | nil => exact hAB
  | @cons a b as bs hab h ih =>
    exact ih (Com.useq A a.command) (Com.useq B b.command)
      (fun ρ => by simp only [c_eval_useq, hab, hAB])

theorem command (cfg cfg' : Placement) (st st' : Cursor) (env env' : VarEnv)
    (ae ae' : ArrEnv) (dim : Nat) (site site' a a' b b' t t' : GExpr)
    (ha : cfg.dataOff.eval env ae+a.eval env ae = cfg'.dataOff.eval env' ae'+a'.eval env' ae')
    (hb : cfg.dataOff.eval env ae+b.eval env ae = cfg'.dataOff.eval env' ae'+b'.eval env' ae')
    (ht : cfg.dataOff.eval env ae+t.eval env ae = cfg'.dataOff.eval env' ae'+t'.eval env' ae')
    (hA : cfg.ancBase.eval env ae+site.eval env ae = cfg'.ancBase.eval env' ae'+site'.eval env' ae')
    (hR : cfg.mBase.eval env ae+st.base.eval env ae = cfg'.mBase.eval env' ae'+st'.base.eval env' ae')
    (hM : cfg.measAnc.eval env ae = cfg'.measAnc.eval env' ae') (ρ : DensityMat dim) :
    c_eval (CCXCompact.command cfg st env ae dim site a b t) ρ =
      c_eval (CCXCompact.command cfg' st' env' ae' dim site' a' b' t') ρ := by
  apply commandFrom_congr ?_ Com.cskip Com.cskip (fun _ => rfl) ρ
  simp only [stages, CCXCompact.items, CCXCompact.layout, List.map_cons, List.map_nil]
  repeat' first | apply List.Forall₂.cons | exact List.Forall₂.nil
  all_goals
    intro σ
    dsimp only [PrimitiveRotation.step, CCXCompact.item]
    apply PrimitiveRelocation.command
    · rfl
    · rfl
    · simp only [PrimitiveRotation.step, CCXCompact.item, CCXCompact.qz, CCXCompact.qx,
        CCXCompact.fz, CCXCompact.tz, groundAxis, List.map_cons, List.map_nil,
        wireOf, nexpr_eval, ha, hb, ht]
    · simpa only [CCXCompact.item, nexpr_eval, ← Nat.add_assoc] using
        congrArg (fun a => a+_) hA
    · simpa only [CCXCompact.item, CCXCompact.cursor, nexpr_eval, ← Nat.add_assoc] using
        congrArg (fun r => r+_) hR
    · exact hM

#verify_clean commandFrom_congr
#verify_clean command

end FormalRV.Examples.Grover.CompactRelocation
