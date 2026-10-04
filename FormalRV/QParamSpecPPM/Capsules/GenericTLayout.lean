import FormalRV.QParamSpecPPM.Capsules.GenericTAllocation
import FormalRV.QParamSpecPPM.Capsules.GenericQuarterCapsule
import FormalRV.QParamPPM.GenericTProduction
import FormalRV.QParamPPM.TRecordAllocation

/-!
# The T emitter's symbolic SSA layout equals its proved physical command

All addresses are obtained by evaluating the existing allocator expressions. The child
quarters occupy slots 3–5 and 6–8, including their reset records. These equations keep the
data placement, resource placement, parameter environment, and sign explicit.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.GenericTLayout

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamPPM.TInjectionPin FormalRV.QParamPPM.TActualPrefix
open FormalRV.QParamPPM.QuarterRotEncapsulation FormalRV.QParamPPM.GenericQuarterProduction
open FormalRV.QParamPPM.GenericTProduction FormalRV.QParamPPM.PauliBasisPin
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.FrameDictionary
open FormalRV.QParamSpecPPM.GenericTAllocation FormalRV.QParamSpecPPM.GenericRotationAllocation
open FormalRV.QParamSpecPPM.GenericQuarterCapsule

theorem advance_eval (n : Nat) (base : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    (advance n base).eval env aenv = base.eval env aenv + n :=
  TInjectionPin.advance_eval n base env aenv

theorem record_eval (cfg : Placement) (base : GExpr) (n : Nat) (env : VarEnv) (aenv : ArrEnv) :
    (record cfg base n).eval env aenv = cfg.mBase.eval env aenv + (base.eval env aenv + n) := by
  simpa only [Nat.add_assoc] using TInjectionPin.record_eval cfg base n env aenv

theorem record_advance_eval (cfg : Placement) (base : GExpr) (n k : Nat)
    (env : VarEnv) (aenv : ArrEnv) :
    (record cfg (advance n base) k).eval env aenv = (record cfg base (n + k)).eval env aenv := by
  simp only [record_eval, advance_eval, Nat.add_assoc]

theorem prefixCommand_eq (cfg : Placement) (st : Cursor) (aenv : ArrEnv) (dim : Nat)
    (env : VarEnv) (a : GExpr) (P : List PFactorS) :
    prefixCommand cfg st aenv dim env a P =
      prefixCom dim ((GExpr.add cfg.ancBase a).eval env aenv) (cfg.measAnc.eval env aenv)
        ((record cfg st.base 0).eval env aenv) ((record cfg st.base 1).eval env aenv)
        ((record cfg st.base 2).eval env aenv) (groundAxis cfg.ancBase cfg.dataOff aenv env P)
        (frameCom aenv dim env cfg.ancBase cfg.dataOff P) := by
  simp [prefixCommand, prefixCom, groundAxis, List.map_append, wireOf, nexpr_eval]

/-- A child starts at the exact current cursor and keeps the ancestor's slot numbering. -/
theorem quarterCom_advance_eq (cfg : Placement) (base : GExpr) (cm : CMap) (n : Nat)
    (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (a : GExpr) (P : List PFactorS) :
    quarterCom cfg ⟨advance n base, cm⟩ aenv dim env a P =
      quarterCommand dim ((GExpr.add cfg.ancBase a).eval env aenv) (cfg.measAnc.eval env aenv)
        ((record cfg base n).eval env aenv) ((record cfg base (n+1)).eval env aenv)
        ((record cfg base (n+2)).eval env aenv) (groundAxis cfg.ancBase cfg.dataOff aenv env P)
        (frameCom aenv dim env cfg.ancBase cfg.dataOff P) := by
  rw [quarterCom_eq]
  simp only [record_eval, advance_eval, nexpr_eval, Nat.add_assoc]

section

variable (cfg : Placement) (st : Cursor) (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
variable (a b c : GExpr) (r : RotSym)

local notation "A" => GExpr.eval env aenv (GExpr.add cfg.ancBase a)
local notation "B" => GExpr.eval env aenv (GExpr.add cfg.ancBase b)
local notation "C" => GExpr.eval env aenv (GExpr.add cfg.ancBase c)
local notation "M" => cfg.measAnc.eval env aenv
local notation "P" => groundAxis cfg.ancBase cfg.dataOff aenv env r.axis
local notation "F" => frameCom aenv dim env cfg.ancBase cfg.dataOff r.axis
local notation "s₀" => GExpr.eval env aenv (record cfg st.base 0)
local notation "s₁" => GExpr.eval env aenv (record cfg st.base 1)
local notation "s₂" => GExpr.eval env aenv (record cfg st.base 2)
local notation "s₃" => GExpr.eval env aenv (record cfg st.base 3)
local notation "s₄" => GExpr.eval env aenv (record cfg st.base 4)
local notation "s₅" => GExpr.eval env aenv (record cfg st.base 5)
local notation "s₆" => GExpr.eval env aenv (record cfg st.base 6)
local notation "s₇" => GExpr.eval env aenv (record cfg st.base 7)
local notation "s₈" => GExpr.eval env aenv (record cfg st.base 8)

theorem injection_positive_eq (hn : r.neg = false) :
    injectionCommand cfg st aenv dim env a b c r =
      positiveCommand dim A B M s₀ s₁ s₂ s₃ s₄ s₅ P F := by
  simp only [injectionCommand, hn, Bool.false_eq_true, if_false, positiveCommand,
    prefixCommand_eq, prefixCursor, quarterCursor]
  rw [quarterCom_advance_eq cfg st.base _ 3]

/-- The negative sign appends the physical negative-quarter command after the positive
injection. The association changes only; its final applied frame remains present. -/
theorem injection_negative_channel (hn : r.neg = true) (ρ : DensityMat dim) :
    c_eval (injectionCommand cfg st aenv dim env a b c r) ρ =
      c_eval (Com.useq (positiveCommand dim A B M s₀ s₁ s₂ s₃ s₄ s₅ P F)
        (Com.useq (quarterCommand dim C M s₆ s₇ s₈ P F) F)) ρ := by
  have h6 : advance 3 (advance 3 st.base) = advance 6 st.base := rfl
  simp only [injectionCommand, hn, if_true, positiveCommand, prefixCommand_eq,
    prefixCursor, quarterCursor, h6]
  rw [quarterCom_advance_eq cfg st.base _ 3, quarterCom_advance_eq cfg st.base _ 6]
  simp only [c_eval_useq_rw]

end

#verify_clean FormalRV.QParamSpecPPM.GenericTLayout.advance_eval
#verify_clean FormalRV.QParamSpecPPM.GenericTLayout.prefixCommand_eq
#verify_clean FormalRV.QParamSpecPPM.GenericTLayout.quarterCom_advance_eq
#verify_clean FormalRV.QParamSpecPPM.GenericTLayout.injection_positive_eq
#verify_clean FormalRV.QParamSpecPPM.GenericTLayout.injection_negative_channel

end FormalRV.QParamSpecPPM.GenericTLayout
