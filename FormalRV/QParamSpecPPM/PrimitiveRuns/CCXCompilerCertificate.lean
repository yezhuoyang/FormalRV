import FormalRV.QParamSpecPPM.PrimitiveRuns.PrimitiveRunCompiler
import FormalRV.QParamSpecPPM.PrimitiveRuns.CCXCompilerSyntax

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CCXCompilerCertificate

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.PrimitiveRunCompiler FormalRV.QParamSpecPPM.ExactRunComposition

def rotations (a b t : GExpr) : List RotSym := gateRotsSym (.CCX a b t)
def distinct (a b t : GExpr) : PauliAlgebra.DistinctWires := [(a,b),(a,t),(b,t)]

noncomputable def source (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (a b t : GExpr) : BaseCom dim :=
  Com.embedU (BaseUCom.CCX (off + a.eval env aenv) (off + b.eval env aenv)
    (off + t.eval env aenv))

theorem dictionary (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (a b t : GExpr) (ha : off + a.eval env aenv < dim) (hb : off + b.eval env aenv < dim)
    (ht : off + t.eval env aenv < dim) (hab : a.eval env aenv ≠ b.eval env aenv)
    (hat : a.eval env aenv ≠ t.eval env aenv) (hbt : b.eval env aenv ≠ t.eval env aenv) :
    RunDictionary.Certificate dim env aenv off (.CCX a b t) (rotations a b t)
      (distinct a b t) (source dim env aenv off a b t) :=
  .leaf _ _ _ rfl rfl (GateDictionary.ideal_ccx dim env aenv off a b t ha hb ht hab hat hbt)

theorem closed (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (base a b t : GExpr) (data : List Nat)
    (ha : cfg.dataOff.eval env aenv + a.eval env aenv < dim)
    (hb : cfg.dataOff.eval env aenv + b.eval env aenv < dim)
    (ht : cfg.dataOff.eval env aenv + t.eval env aenv < dim)
    (hab : a.eval env aenv ≠ b.eval env aenv)
    (hat : a.eval env aenv ≠ t.eval env aenv)
    (hbt : b.eval env aenv ≠ t.eval env aenv)
    (hr : PrimitiveRunCertificate.Ready cfg st env aenv dim base
      (RotMerge.mergeCliffords (distinct a b t) (rotations a b t)) data) :
    PendingCertificate.Certificate dim aenv (.closed base ⟨rotations a b t,distinct a b t,base⟩)
      env (cfg.dataOff.eval env aenv) (.CCX a b t)
      (PendingRun.flush ⟨rotations a b t,distinct a b t,base⟩)
      (cleanPool (stageList cfg st env aenv dim base (rotations a b t) (distinct a b t)))
      (commandFrom (stageList cfg st env aenv dim base (rotations a b t) (distinct a b t)) Com.cskip)
      (source dim env aenv (cfg.dataOff.eval env aenv) a b t)
      (junkFrom (stageList cfg st env aenv dim base (rotations a b t) (distinct a b t)) id) 0 :=
  PrimitiveRunCompiler.closed cfg st env aenv dim base _ _ _ _ data
    (dictionary dim env aenv _ a b t ha hb ht hab hat hbt)
    (CCXCompilerSyntax.Axis a b t) (CCXCompilerSyntax.good_run a b t)
    (CCXCompilerSyntax.axes_commute dim env aenv _ a b t ha hb ht hab hat hbt) hr

#verify_clean FormalRV.QParamSpecPPM.CCXCompilerCertificate.dictionary
#verify_clean FormalRV.QParamSpecPPM.CCXCompilerCertificate.closed

end FormalRV.QParamSpecPPM.CCXCompilerCertificate
