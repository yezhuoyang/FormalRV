import FormalRV.QParamSpecPPM.GateDictionary.GateDictionaryBasic
import FormalRV.QParamSpecPPM.GateDictionary.RzDictionary

/-!
# Gate dictionary for production run leaves

This module proves the ideal-rotation dictionary entries for a controlled `Rz` (`ideal_ctrl_rz`) and for
`CCX` (`ideal_ccx`), and defines `ValidRunLeaf`, exactly the address conditions of the source gate
dictionary for `skip`, `X`, `H`, `Rz`, `CX`, `CCX` and controlled `Rz`. `local_rule` gives every valid
leaf a full-register dictionary with a successful interpretation in the source adapter, and
`certified_run` feeds it into the pending compiler's certificate, so that address validation is the only
client premise.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.GateDictionary

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.Descent FormalRV.Descent.AngleDepth
open FormalRV.PauliRotation FormalRV.PPM.Prog
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.PendingApproximation
open Matrix

theorem ideal_ctrl_rz (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (a b k : GExpr) (ha : off + a.eval env aenv < dim)
    (hb : off + b.eval env aenv < dim) (hab : a.eval env aenv ≠ b.eval env aenv)
    (ρ : DensityMat dim) :
    idealRotations dim env aenv off (cpRungSym k a b) ρ =
      c_eval (Com.embedU (BaseUCom.controlled_Rz (off + a.eval env aenv)
        (off + b.eval env aenv) (-(Real.pi / 2 ^ (k.eval env aenv))))) ρ := by
  unfold idealRotations
  rw [cp_symbolic_denote dim env aenv off k a b ha hb hab,
    Matrix.mul_smul, Matrix.smul_mul,
    ← Dictionary.controlled_Rz_dictionary dim _ _ ha hb (by omega),
    RzDictionary.phase_conjugation]
  rfl

theorem ideal_ccx (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (a b t : GExpr)
    (ha : off + a.eval env aenv < dim) (hb : off + b.eval env aenv < dim)
    (ht : off + t.eval env aenv < dim)
    (hab : a.eval env aenv ≠ b.eval env aenv)
    (hat : a.eval env aenv ≠ t.eval env aenv)
    (hbt : b.eval env aenv ≠ t.eval env aenv) (ρ : DensityMat dim) :
    idealRotations dim env aenv off (gateRotsSym (.CCX a b t)) ρ =
      c_eval (Com.embedU (BaseUCom.CCX (off + a.eval env aenv)
        (off + b.eval env aenv) (off + t.eval env aenv))) ρ := by
  unfold idealRotations
  rw [ccx_symbolic_denote dim env aenv off a b t ha hb ht hab hat hbt,
    Matrix.mul_smul, Matrix.smul_mul,
    ← ccx_matrix_dictionary dim _ _ _ ha hb ht (by omega) (by omega) (by omega),
    unit_scalar_conjugation dim (-(phaseC (-(Real.pi / 8)))) (by
      simpa [phaseC] using! FormalRV.QParamSpec.BasisForget.exp_unit (-(Real.pi / 8)))]
  rfl

/-- Exactly the address conditions of the source gate dictionary. No semantic equality or
whole-gadget error bound is an input to this predicate. -/
inductive ValidRunLeaf (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat) : Circ → Prop
  | skip : ValidRunLeaf dim env aenv off .skip
  | x (q : GExpr) (hq : off + q.eval env aenv < dim) :
      ValidRunLeaf dim env aenv off (.X q)
  | h (q : GExpr) (hq : off + q.eval env aenv < dim) :
      ValidRunLeaf dim env aenv off (.H q)
  | rz (q k : GExpr) (hq : off + q.eval env aenv < dim) :
      ValidRunLeaf dim env aenv off (.Rz q k)
  | cx (a b : GExpr) (ha : off + a.eval env aenv < dim)
      (hb : off + b.eval env aenv < dim) (hab : a.eval env aenv ≠ b.eval env aenv) :
      ValidRunLeaf dim env aenv off (.CX a b)
  | ccx (a b t : GExpr) (ha : off + a.eval env aenv < dim)
      (hb : off + b.eval env aenv < dim) (ht : off + t.eval env aenv < dim)
      (hab : a.eval env aenv ≠ b.eval env aenv)
      (hat : a.eval env aenv ≠ t.eval env aenv) (hbt : b.eval env aenv ≠ t.eval env aenv) :
      ValidRunLeaf dim env aenv off (.CCX a b t)
  | ctrlRz (a b k : GExpr) (ha : off + a.eval env aenv < dim)
      (hb : off + b.eval env aenv < dim) (hab : a.eval env aenv ≠ b.eval env aenv) :
      ValidRunLeaf dim env aenv off (.ctrl a (.Rz b k))

/-- Every supported production run leaf has a proved full-register dictionary, with an
explicit successful interpretation in the existing source adapter. -/
theorem local_rule {dim : Nat} {env : VarEnv} {aenv : ArrEnv} {off : Nat} {c : Circ}
    (h : ValidRunLeaf dim env aenv off c) :
    ∃ rs Cs, Circ.runRots c = some rs ∧ c.toBaseCom aenv dim env off = some Cs ∧
      ∀ ρ, idealRotations dim env aenv off rs ρ = c_eval Cs ρ := by
  cases h with
  | skip => exact ⟨[], Com.cskip, rfl, rfl, fun ρ ↦ by simp [c_eval]⟩
  | x q hq => exact ⟨_, _, rfl, rfl, ideal_x dim env aenv off q hq⟩
  | h q hq => exact ⟨_, _, rfl, rfl, ideal_h dim env aenv off q hq⟩
  | rz q k hq =>
    refine ⟨[rzRotSym q k], Com.embedU (BaseUCom.Rz (-(Real.pi / 2 ^ (k.eval env aenv)))
      (off + q.eval env aenv)), rfl, rfl, ?_⟩
    intro ρ
    simpa only [neg_div] using! RzDictionary.ideal_rz dim env aenv off q k hq ρ
  | cx a b ha hb hab => exact ⟨_, _, rfl, rfl, ideal_cx dim env aenv off a b ha hb hab⟩
  | ccx a b t ha hb ht hab hat hbt =>
    exact ⟨_, _, rfl, rfl, ideal_ccx dim env aenv off a b t ha hb ht hab hat hbt⟩
  | ctrlRz a b k ha hb hab =>
    exact ⟨_, _, rfl, rfl, ideal_ctrl_rz dim env aenv off a b k ha hb hab⟩

/-- Feed the complete source rule library into the actual pending compiler's proof tree.
The only client premises are address validation, while approximation enters at the flush. -/
theorem certified_run {dim : Nat} {env : VarEnv} {aenv : ArrEnv} {off : Nat} {c : Circ}
    (h : ValidRunLeaf dim env aenv off c) (pin : PendingRun) (W : List Nat) :
    ∃ rs Cs, Circ.runRots c = some rs ∧ c.toBaseCom aenv dim env off = some Cs ∧
      PendingCertificate.Certificate dim aenv (.pending pin (pin.push c rs))
        env off c .nop W Com.cskip Cs id 0 := by
  obtain ⟨rs, Cs, hr, hs, hd⟩ := local_rule h
  exact ⟨rs, Cs, hr, hs, .run hr hd⟩

#verify_clean FormalRV.QParamSpecPPM.GateDictionary.ideal_x
#verify_clean FormalRV.QParamSpecPPM.GateDictionary.ideal_h
#verify_clean FormalRV.QParamSpecPPM.GateDictionary.ideal_cx
#verify_clean FormalRV.QParamSpecPPM.GateDictionary.ideal_ctrl_rz
#verify_clean FormalRV.QParamSpecPPM.GateDictionary.ideal_ccx
#verify_clean FormalRV.QParamSpecPPM.GateDictionary.certified_run

end FormalRV.QParamSpecPPM.GateDictionary
