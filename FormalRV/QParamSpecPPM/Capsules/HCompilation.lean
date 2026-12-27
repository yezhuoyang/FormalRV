import FormalRV.QParamSpecPPM.Capsules.XRotationCapsules
import FormalRV.QParamSpecPPM.GateDictionary.GateDictionaryBasic

/-!
# The actual H compilation at an arbitrary allocation cursor

The source identity, each physical quarter allocation, and the complete H channel are reused
from existing proofs. The only hypotheses are bounds and distinctness of the evaluated wires.
The conclusion includes both actual compiler pins and a zero approximation error.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.HCompilation

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang FormalRV.Descent FormalRV.QParamPPM
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.BuiltinRotationCapsules
open FormalRV.QParamSpecPPM.Junk

def after (cfg : Placement) (st : Cursor) : Cursor :=
  quarterAfter cfg (quarterAfter cfg (quarterAfter cfg st))

def axisBlock (site q : GExpr) : QParamPPMAST :=
  (rotsToPPMFrom site (hRotsSym q)).1

def ancilla (cfg : Placement) (env : VarEnv) (aenv : ArrEnv) (site : GExpr) (j : Nat) : Nat :=
  cfg.ancBase.eval env aenv + (site.eval env aenv + j)

def record (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv) (j : Nat) : Nat :=
  cfg.mBase.eval env aenv + (st.base.eval env aenv + j)

def wires (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (site q : GExpr) : List Nat :=
  [cfg.dataOff.eval env aenv + q.eval env aenv, cfg.measAnc.eval env aenv,
    ancilla cfg env aenv site 0, record cfg st env aenv 0,
    record cfg st env aenv 1, record cfg st env aenv 2,
    ancilla cfg env aenv site 1, record cfg st env aenv 3,
    record cfg st env aenv 4, record cfg st env aenv 5,
    ancilla cfg env aenv site 2, record cfg st env aenv 6,
    record cfg st env aenv 7, record cfg st env aenv 8]

def clean (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv) : List Nat :=
  [cfg.measAnc.eval env aenv, record cfg st env aenv 0,
    record cfg st env aenv 1, record cfg st env aenv 2,
    record cfg st env aenv 3, record cfg st env aenv 4, record cfg st env aenv 5,
    record cfg st env aenv 6, record cfg st env aenv 7, record cfg st env aenv 8]

noncomputable def command (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (site q : GExpr) : BaseCom dim :=
  hCellComC dim (cfg.dataOff.eval env aenv + q.eval env aenv) (cfg.measAnc.eval env aenv)
    (ancilla cfg env aenv site 0) (record cfg st env aenv 0)
    (record cfg st env aenv 1) (record cfg st env aenv 2)
    (ancilla cfg env aenv site 1) (record cfg st env aenv 3)
    (record cfg st env aenv 4) (record cfg st env aenv 5)
    (ancilla cfg env aenv site 2) (record cfg st env aenv 6)
    (record cfg st env aenv 7) (record cfg st env aenv 8)

noncomputable def junk (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (site : GExpr) : DensityMat dim → DensityMat dim :=
  hCellJunk dim
    (ancilla cfg env aenv site 0) (record cfg st env aenv 0)
    (record cfg st env aenv 1) (record cfg st env aenv 2)
    (ancilla cfg env aenv site 1) (record cfg st env aenv 3)
    (record cfg st env aenv 4) (record cfg st env aenv 5)
    (ancilla cfg env aenv site 2) (record cfg st env aenv 6)
    (record cfg st env aenv 7) (record cfg st env aenv 8)

/-- Every actual reset, measurement, and applied frame is present in the allocated command. -/
theorem allocated (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (site q : GExpr) :
    AllocatedAs cfg st (after cfg st) aenv dim env (axisBlock site q)
      (command cfg st env aenv dim site q) := by
  have h0 := quarter_z_allocated cfg st aenv dim env (.add site (.lit 0)) q
  have h1 := XRotationCapsules.quarter_x_allocated cfg (quarterAfter cfg st)
    aenv dim env (.add site (.lit 1)) q
  have h2 := quarter_z_allocated cfg (quarterAfter cfg (quarterAfter cfg st))
    aenv dim env (.add site (.lit 2)) q
  have h := h0.app (h1.app h2)
  change AllocatedAs cfg st (after cfg st) aenv dim env (axisBlock site q) _ at h
  simpa only [command, hCellComC, ancilla, record, quarterAfter, nexpr_eval,
    Nat.add_assoc, Nat.add_zero] using! h

/-- The existing exact H-cell proof supplies zero approximation error at arbitrary placement. -/
theorem exact_channel (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (site q : GExpr)
    (hlt : ∀ w ∈ wires cfg st env aenv site q, w < dim)
    (hnd : (wires cfg st env aenv site q).Nodup) :
    LowersUpToJunkOn (clean cfg st env aenv) (command cfg st env aenv dim site q)
      (Com.embedU (BaseUCom.H (cfg.dataOff.eval env aenv + q.eval env aenv)))
      (junk cfg st env aenv dim site) :=
  hCell_encapsulates dim _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlt hnd

theorem zero_error (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (site q : GExpr)
    (hlt : ∀ w ∈ wires cfg st env aenv site q, w < dim)
    (hnd : (wires cfg st env aenv site q).Nodup) :
    ApproxLowersUpToJunkOn (clean cfg st env aenv) (command cfg st env aenv dim site q)
      (Com.embedU (BaseUCom.H (cfg.dataOff.eval env aenv + q.eval env aenv)))
      (junk cfg st env aenv dim site) 0 :=
  approxLowersUpToJunkOn_of_exact (exact_channel cfg st env aenv dim site q hlt hnd)

end FormalRV.QParamSpecPPM.HCompilation

#verify_clean FormalRV.QParamSpecPPM.HCompilation.allocated
#verify_clean FormalRV.QParamSpecPPM.HCompilation.exact_channel
#verify_clean FormalRV.QParamSpecPPM.HCompilation.zero_error
