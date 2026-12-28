import FormalRV.QParamSpecPPM.PrimitiveRuns.PrimitiveRunFrame

/-!
# Primitive run compiler: closure, allocation and frame

This module assembles the facts about flushing a pending rotation run after Clifford merging
(`RotMerge.mergeCliffords`). Over the stage list `stageList`, `closed` gives the closed run
certificate, `allocated` shows that `PendingRun.flush` is allocated as the stage command, and
`frame_closed` shows that the run is frame-closed on its data wires.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.PrimitiveRunCompiler

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.CheckedCompilation FormalRV.QParamSpecPPM.ExactRunComposition
open FormalRV.QParamSpecPPM.PrimitiveRunAllocation FormalRV.QParamSpecPPM.PrimitiveRunCertificate

noncomputable def stageList (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (base : GExpr) (rs : List RotSym) (ds : PauliAlgebra.DistinctWires) :
    List (Step dim) :=
  stages cfg env aenv dim (items cfg base 0 st (RotMerge.mergeCliffords ds rs))

theorem closed (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (base : GExpr) (c : Circ) (rs : List RotSym) (ds : PauliAlgebra.DistinctWires)
    (Cs : BaseCom dim) (data : List Nat)
    (hs : RunDictionary.Certificate dim env aenv (cfg.dataOff.eval env aenv) c rs ds Cs)
    (Good : List PFactorS → Prop) (hg : RotMergeSoundness.GoodRun Good rs)
    (hx : RotMergeSoundness.AxesCommute ds Good dim env aenv (cfg.dataOff.eval env aenv))
    (hr : Ready cfg st env aenv dim base (RotMerge.mergeCliffords ds rs) data) :
    PendingCertificate.Certificate dim aenv (.closed base ⟨rs,ds,base⟩)
      env (cfg.dataOff.eval env aenv) c (PendingRun.flush ⟨rs,ds,base⟩)
      (cleanPool (stageList cfg st env aenv dim base rs ds))
      (commandFrom (stageList cfg st env aenv dim base rs ds) Com.cskip) Cs
      (junkFrom (stageList cfg st env aenv dim base rs ds) id) 0 := by
  apply PendingCertificate.Certificate.run_close hs
  exact ⟨Good, PrimitiveRunCertificate.certificate cfg st env aenv dim base _ data hr, hg, hx⟩

theorem allocated (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (base : GExpr) (rs : List RotSym) (ds : PauliAlgebra.DistinctWires)
    (data : List Nat) (hr : Ready cfg st env aenv dim base (RotMerge.mergeCliffords ds rs) data) :
    AllocatedAs cfg st (PrimitiveRunAllocation.after cfg st (RotMerge.mergeCliffords ds rs))
      aenv dim env (PendingRun.flush ⟨rs,ds,base⟩)
      (commandFrom (stageList cfg st env aenv dim base rs ds) Com.cskip) :=
  PrimitiveRunAllocation.allocated cfg st env aenv dim base _ hr.primitive

theorem frame_closed (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (base : GExpr) (rs : List RotSym) (ds : PauliAlgebra.DistinctWires)
    (data : List Nat) (hr : Ready cfg st env aenv dim base (RotMerge.mergeCliffords ds rs) data) :
    FrameClosedOn dim data (cleanPool (stageList cfg st env aenv dim base rs ds))
      (junkFrom (stageList cfg st env aenv dim base rs ds) id) :=
  PrimitiveRunFrame.frame_closed cfg st env aenv dim base _ data hr

#verify_clean FormalRV.QParamSpecPPM.PrimitiveRunCompiler.closed
#verify_clean FormalRV.QParamSpecPPM.PrimitiveRunCompiler.allocated
#verify_clean FormalRV.QParamSpecPPM.PrimitiveRunCompiler.frame_closed

end FormalRV.QParamSpecPPM.PrimitiveRunCompiler
