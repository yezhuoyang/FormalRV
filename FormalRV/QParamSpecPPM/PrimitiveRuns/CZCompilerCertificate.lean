import FormalRV.QParamSpecPPM.PrimitiveRuns.PrimitiveRunCompiler
import FormalRV.QParamSpecPPM.GateDictionary.AxisProductCommute

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CZCompilerCertificate

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.PauliRotation
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.PrimitiveRunCompiler FormalRV.QParamSpecPPM.ExactRunComposition

def rotations (a b : GExpr) : List RotSym := cpRungSym (.lit 0) a b
def Axis (a b : GExpr) (P : List PFactorS) : Prop :=
  P = [⟨a,.z,.q⟩] ∨ P = [⟨b,.z,.q⟩] ∨ P = [⟨a,.z,.q⟩,⟨b,.z,.q⟩]

theorem good_run (a b : GExpr) : RotMergeSoundness.GoodRun (Axis a b) (rotations a b) := by
  simp [RotMergeSoundness.GoodRun, rotations, cpRungSym, Axis]

theorem axes_commute (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (a b : GExpr) (ha : off + a.eval env aenv < dim) (hb : off + b.eval env aenv < dim)
    (hab : a.eval env aenv ≠ b.eval env aenv) (ds : PauliAlgebra.DistinctWires) :
    RotMergeSoundness.AxesCommute ds (Axis a b) dim env aenv off := by
  intro r s hr hs _
  have hv (v : RotSym) (h : Axis a b v.axis) :
      (v.axis.map (fun f ↦ f.reg.offset off + f.qubit.eval env aenv)).Nodup ∧
      ∀ f ∈ v.axis, f.reg.offset off + f.qubit.eval env aenv < dim := by
    rcases h with h | h | h <;> simp [h, PReg.offset, ha, hb, hab]
  have hk (P : List PFactorS) (h : Axis a b P) : ∀ f ∈ P, f.kind = .z := by
    rcases h with rfl | rfl | rfl <;> simp
  apply AxisProductCommute.axes dim env aenv off r s (hv r hr).1 (hv s hs).1 (hv r hr).2 (hv s hs).2
  intro f hf g hg
  rw [hk _ hr f hf, hk _ hs g hg]
  exact AxisProductCommute.same_kind _ _ _ _

noncomputable def source (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (a b : GExpr) : BaseCom dim :=
  Com.embedU (BaseUCom.controlled_Rz (off + a.eval env aenv) (off + b.eval env aenv)
    (-(Real.pi / 2 ^ (GExpr.eval env aenv (.lit 0)))))

theorem dictionary (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (a b : GExpr) (ha : off + a.eval env aenv < dim) (hb : off + b.eval env aenv < dim)
    (hab : a.eval env aenv ≠ b.eval env aenv) :
    RunDictionary.Certificate dim env aenv off (.ctrl a (.Rz b (.lit 0)))
      (rotations a b) [] (source dim env aenv off a b) :=
  .leaf _ _ _ rfl rfl (GateDictionary.ideal_ctrl_rz dim env aenv off a b (.lit 0) ha hb hab)

theorem closed (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (base a b : GExpr) (data : List Nat)
    (ha : cfg.dataOff.eval env aenv + a.eval env aenv < dim)
    (hb : cfg.dataOff.eval env aenv + b.eval env aenv < dim)
    (hab : a.eval env aenv ≠ b.eval env aenv)
    (hr : PrimitiveRunCertificate.Ready cfg st env aenv dim base
      (RotMerge.mergeCliffords [] (rotations a b)) data) :
    PendingCertificate.Certificate dim aenv (.closed base ⟨rotations a b,[],base⟩)
      env (cfg.dataOff.eval env aenv) (.ctrl a (.Rz b (.lit 0)))
      (PendingRun.flush ⟨rotations a b,[],base⟩)
      (cleanPool (stageList cfg st env aenv dim base (rotations a b) []))
      (commandFrom (stageList cfg st env aenv dim base (rotations a b) []) Com.cskip)
      (source dim env aenv (cfg.dataOff.eval env aenv) a b)
      (junkFrom (stageList cfg st env aenv dim base (rotations a b) []) id) 0 :=
  PrimitiveRunCompiler.closed cfg st env aenv dim base _ _ _ _ data
    (dictionary dim env aenv _ a b ha hb hab) (Axis a b) (good_run a b)
    (axes_commute dim env aenv _ a b ha hb hab []) hr

#verify_clean FormalRV.QParamSpecPPM.CZCompilerCertificate.axes_commute
#verify_clean FormalRV.QParamSpecPPM.CZCompilerCertificate.closed

end FormalRV.QParamSpecPPM.CZCompilerCertificate
