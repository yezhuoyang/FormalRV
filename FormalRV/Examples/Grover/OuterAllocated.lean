import FormalRV.Examples.Grover.ProgramLayout
import FormalRV.Examples.DJ.ProgramAllocated
import FormalRV.QParamSpecPPM.Allocator.AllocatedBranches
import FormalRV.QParamSpecPPM.Allocator.AllocatedLoops

/-! Allocation of Grover's surrounding H, frame and readout loops. All cursor expressions
are the actual allocator's expressions; in particular even a zero-width loop retains its
symbolic cursor update. Classical measurement correction remains in the readout command. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Examples.Grover.OuterAllocated

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.Examples.Grover.ProgramLayout

def placement (AB MB M : Nat) : Placement := ⟨.lit AB, .lit MB, .lit M, .lit 0⟩
def start : Cursor := ⟨.lit 0, []⟩
def nval (env : VarEnv) (ae : ArrEnv) : Nat := (GExpr.var "n").eval env ae
def envAt (env : VarEnv) (i : Nat) : VarEnv := ("i",i)::env

def loopBefore (st : Cursor) (v : String) (lo : GExpr) (p : QParamPPMAST) : Cursor :=
  ⟨.add st.base (.mul (.sub (.var v) lo) (mWidth p)), st.cmap⟩
def loopAfter (st : Cursor) (lo hi : GExpr) (p : QParamPPMAST) : Cursor :=
  ⟨.add st.base (.mul (.sub hi lo) (mWidth p)), st.cmap⟩
def layerBefore (st : Cursor) (p : QParamPPMAST) := loopBefore st "i" (.lit 0) p
def layerAfter (st : Cursor) (p : QParamPPMAST) := loopAfter st (.lit 0) (.var "n") p

def hAfter (st : Cursor) (which : Fin 3) : Cursor := layerAfter st (hCell which)
noncomputable def hCommand (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (which : Fin 3) : BaseCom dim :=
  DJ.ProgramAllocated.layerCommand cfg st ae dim env (hCell which) (hNames which)

theorem h_allocated (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (which : Fin 3) :
    AllocatedAs cfg st (hAfter st which) ae dim env (hLayer which)
      (hCommand cfg st ae dim env which) := by
  rw [h_shape]
  exact DJ.ProgramAllocated.layer_allocated cfg st ae dim env _ _ (h_pin which)
    (h_distinct which)

noncomputable def xOne (cfg : Placement) (ae : ArrEnv) (dim : Nat) (env : VarEnv)
    (which : Fin 4) : BaseCom dim :=
  let X := FrameDictionary.frameCom ae dim env cfg.ancBase cfg.dataOff [⟨.var "i", .x, .q⟩]
  if which.val < 2 then if xGuard.eval env ae then Com.cskip else X else X

theorem x_one_allocated (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (which : Fin 4) :
    AllocatedAs cfg st st ae dim env (xCell which) (xOne cfg ae dim env which) := by
  rw [x_pin]
  unfold xOne
  split
  · exact AllocatedAs.ite xGuard
      (AllocatedAs.nop cfg st ae dim env)
      (GenericRotationAllocation.frame_allocated cfg st ae dim env [⟨.var "i", .x, .q⟩])
  · exact GenericRotationAllocation.frame_allocated cfg st ae dim env [⟨.var "i", .x, .q⟩]

def xAfter (st : Cursor) (which : Fin 4) : Cursor := layerAfter st (xCell which)
noncomputable def xCommand (cfg : Placement) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (which : Fin 4) : BaseCom dim :=
  (List.range (nval env ae)).foldl (fun C i =>
    Com.useq C (xOne cfg ae dim (envAt env i) which)) Com.cskip

theorem x_allocated (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (which : Fin 4) :
    AllocatedAs cfg st (xAfter st which) ae dim env (xLayer which)
      (xCommand cfg ae dim env which) := by
  rw [x_shape]
  apply AllocatedAs.forRange_uniform (bodyAfter := layerBefore st (xCell which))
  case hfree => fin_cases which <;> decide
  intro i
  simpa only [nexpr_eval, Nat.zero_add, envAt, layerBefore, loopBefore] using
    x_one_allocated cfg (layerBefore st (xCell which)) ae dim (envAt env i) which

noncomputable def readoutOne (cfg : Placement) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) : BaseCom dim :=
  RecordedReadout.command dim (cfg.dataOff.eval env ae+(GExpr.var "i").eval env ae)
    (cfg.measAnc.eval env ae) (readoutRecord.eval env ae)

theorem readout_one_allocated (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) : AllocatedAs cfg st st ae dim env readoutCell
      (readoutOne cfg ae dim env) := by
  rw [readout_pin]
  exact RecordedReadout.allocated cfg st ae dim env (.var "i") readoutRecord

noncomputable def readoutCommand (cfg : Placement) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) : BaseCom dim :=
  (List.range (nval env ae)).foldl (fun C i =>
    Com.useq C (readoutOne cfg ae dim (envAt env i))) Com.cskip

theorem readout_allocated (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) : AllocatedAs cfg st (layerAfter st readoutCell) ae dim env
      readout (readoutCommand cfg ae dim env) := by
  rw [readout_shape]
  apply AllocatedAs.forRange_uniform (bodyAfter := layerBefore st readoutCell)
  case hfree => decide
  intro i
  simpa only [nexpr_eval, Nat.zero_add, envAt, layerBefore, loopBefore] using
    readout_one_allocated cfg (layerBefore st readoutCell) ae dim (envAt env i)

theorem h_after_base (st : Cursor) (which : Fin 3) (env : VarEnv) (ae : ArrEnv) :
    (hAfter st which).base.eval env ae = st.base.eval env ae+9*nval env ae := by
  simp only [hAfter, layerAfter, loopAfter, nexpr_eval, h_width, Nat.sub_zero, nval]
  omega
theorem x_after_base (st : Cursor) (which : Fin 4) (env : VarEnv) (ae : ArrEnv) :
    (xAfter st which).base.eval env ae = st.base.eval env ae := by
  simp only [xAfter, layerAfter, loopAfter, nexpr_eval, x_width, Nat.mul_zero, Nat.add_zero]

#verify_clean h_allocated
#verify_clean x_one_allocated
#verify_clean x_allocated
#verify_clean readout_allocated
#verify_clean h_after_base
#verify_clean x_after_base

end FormalRV.Examples.Grover.OuterAllocated
