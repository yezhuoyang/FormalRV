import FormalRV.Examples.DJ.HLayout
import FormalRV.Examples.DJ.OracleAllocated
import FormalRV.QParamSpecPPM.ScopedPackets.RecordedReadout
import FormalRV.QParamSpecPPM.Allocator.ScopedInterpretation

/-! Whole-program allocation of the actual scoped DJ artifact. The model is composed
from the checked local H/CX blocks and the actual recorded Pauli measurement. No
whole-program target-channel equality or successful interpreter run is a hypothesis. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Examples.DJ.ProgramAllocated

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamPPM.PauliBasisPin FormalRV.QParamPPM.PauliLadderChannel
open FormalRV.Examples.DJ.ScopedArtifact FormalRV.Examples.DJ.HLayout
open FormalRV.Examples.DJ.OracleLoopCertificate

def hAfter (cfg : Placement) (st : Cursor) (ns : Names) : Cursor :=
  NamedHAllocation.after cfg st ns.m0 ns.m1 ns.m2 ns.m3 ns.m4 ns.m5

noncomputable def hCommand (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (q : GExpr) (ns : Names) : BaseCom dim :=
  NamedHAllocation.command cfg st ae dim env q ns.s0 ns.s1 ns.s2

theorem h_allocated (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (q : GExpr) (ns : Names) (hd : Distinct ns) :
    AllocatedAs cfg st (hAfter cfg st ns) ae dim env (cell q ns)
      (hCommand cfg st ae dim env q ns) :=
  NamedHAllocation.allocated cfg st ae dim env q ns.s0 ns.s1 ns.s2
    ns.m0 ns.m1 ns.m2 ns.m3 ns.m4 ns.m5 hd.1 hd.2.1 hd.2.2

def layerBefore (st : Cursor) (p : QParamPPMAST) : Cursor :=
  ⟨.add st.base (.mul (.sub (.var "i") (.lit 0)) (mWidth p)), st.cmap⟩
def layerAfter (st : Cursor) (p : QParamPPMAST) : Cursor :=
  ⟨.add st.base (.mul (.sub (.var "n") (.lit 0)) (mWidth p)), st.cmap⟩

noncomputable def layerCommand (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (p : QParamPPMAST) (ns : Names) : BaseCom dim :=
  (List.range (nval env ae)).foldl (fun C k => Com.useq C
    (hCommand cfg (layerBefore st p) ae dim (envAt env k) (.var "i") ns)) Com.cskip

theorem layer_allocated (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (p : QParamPPMAST) (ns : Names)
    (hp : p = cell (.var "i") ns) (hd : Distinct ns) :
    AllocatedAs cfg st (layerAfter st p) ae dim env
      (.forRange "i" (.lit 0) (.var "n") p) (layerCommand cfg st ae dim env p ns) := by
  apply AllocatedAs.forRange_uniform (bodyAfter := hAfter cfg (layerBefore st p) ns)
  case hfree =>
    rw [hp]
    change "i" ∉ ([] : List String)
    simp
  intro k
  rw [hp]
  simpa only [nexpr_eval, Nat.zero_add, envAt, layerBefore] using
    h_allocated cfg (layerBefore st (cell (.var "i") ns)) ae dim
      (envAt env k) (.var "i") ns hd

def start : Cursor := ⟨.lit 0, []⟩
def afterFirst : Cursor := layerAfter start firstCell
def afterMiddle (cfg : Placement) : Cursor := hAfter cfg afterFirst middleNames
def afterOracle (cfg : Placement) : Cursor := OracleAllocated.after (afterMiddle cfg)
def afterFinal (cfg : Placement) : Cursor := layerAfter (afterOracle cfg) finalCell

def readoutCell : QParamPPMAST := loopCell readout
def readoutRecord : GExpr := .add (.add (.var "n") (.lit 1)) (.var "i")

theorem readout_shape : readout = .forRange "i" (.lit 0) (.var "n") readoutCell := by decide
theorem readout_leaf : readoutCell = RecordedReadout.body (.var "i") readoutRecord := by decide
theorem readout_record_value (env : VarEnv) (ae : ArrEnv) :
    readoutRecord.eval env ae = (GExpr.var "n").eval env ae + 1 + (GExpr.var "i").eval env ae := rfl

noncomputable def readoutOne (cfg : Placement) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) : BaseCom dim :=
  RecordedReadout.command dim (cfg.dataOff.eval env ae + (GExpr.var "i").eval env ae)
    (cfg.measAnc.eval env ae) (readoutRecord.eval env ae)

theorem readout_one_allocated (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) : AllocatedAs cfg st st ae dim env readoutCell (readoutOne cfg ae dim env) := by
  rw [readout_leaf]
  exact RecordedReadout.allocated cfg st ae dim env (.var "i") readoutRecord

noncomputable def readoutCommand (cfg : Placement) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) : BaseCom dim :=
  (List.range (nval env ae)).foldl (fun C k =>
    Com.useq C (readoutOne cfg ae dim (envAt env k))) Com.cskip

theorem readout_allocated (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) : AllocatedAs cfg st (layerAfter st readoutCell) ae dim env
      readout (readoutCommand cfg ae dim env) := by
  rw [readout_shape]
  apply AllocatedAs.forRange_uniform (bodyAfter := layerBefore st readoutCell)
  case hfree => decide
  intro k
  simpa only [nexpr_eval, Nat.zero_add, envAt, layerBefore] using
    readout_one_allocated cfg (layerBefore st readoutCell) ae dim (envAt env k)

theorem middle_base (AB MB M : Nat) (env : VarEnv) (ae : ArrEnv) (k : Nat) :
    (afterMiddle (placement AB MB M)).base.eval (envAt env k) ae = 9*nval env ae+9 := by
  simp [afterMiddle, hAfter, NamedHAllocation.after, NamedQuarterAllocation.after,
    NamedQuarterAllocation.afterJoint, GenericRotationAllocation.afterPrep, nexpr_eval,
    afterFirst, layerAfter, start, HLayout.first_width, envAt, nval]
  omega

noncomputable def middleXCommand (cfg : Placement) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) : BaseCom dim :=
  FrameDictionary.frameCom ae dim env cfg.ancBase cfg.dataOff [⟨.var "n", .x, .q⟩]

noncomputable def command (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat) : BaseCom dim :=
  let cfg := placement AB MB M
  Com.useq (Com.useq (layerCommand cfg start ae dim env firstCell firstNames)
      (middleXCommand cfg ae dim env))
    (Com.useq (hCommand cfg afterFirst ae dim env (.var "n") middleNames)
      (Com.useq ((List.range (nval env ae)).foldl (fun C k => Com.useq C
        (F env ae dim (AB+3*nval env ae+3) (MB+9*nval env ae+9) M k)) Com.cskip)
        (Com.useq (layerCommand cfg (afterOracle cfg) ae dim env finalCell finalNames)
          (readoutCommand cfg ae dim env))))

theorem middle_pieces : middleCell = .seqAll (pieces middleCell) := by decide

theorem program_shape : body = .seqAll
    ([firstLayer, middleX] ++ (pieces middleCell ++ [oracleBody, finalLayer, readout])) := by decide

theorem allocated (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat) :
    AllocatedAs (placement AB MB M) start
      (layerAfter (afterFinal (placement AB MB M)) readoutCell) ae dim env
      body (command env ae dim AB MB M) := by
  let cfg := placement AB MB M
  have hfirst := layer_allocated cfg start ae dim env firstCell firstNames first_pin first_distinct
  rw [← first_shape] at hfirst
  have hx := GenericRotationAllocation.frame_allocated cfg afterFirst ae dim env
    [⟨.var "n", .x, .q⟩]
  rw [← middle_x_pin] at hx
  have hmiddle := h_allocated cfg afterFirst ae dim env (.var "n") middleNames middle_distinct
  rw [← middle_pin] at hmiddle
  have horacle := OracleAllocated.allocated (afterMiddle cfg) env ae dim AB MB M
    (middle_base AB MB M env ae)
  have hfinal := layer_allocated cfg (afterOracle cfg) ae dim env finalCell finalNames
    final_pin final_distinct
  rw [← final_shape] at hfinal
  have hr := readout_allocated cfg (afterFinal cfg) ae dim env
  rw [middle_pieces] at hmiddle
  have htail := horacle.app (hfinal.app hr)
  have hrest := hmiddle.seqAll_append (pieces middleCell) [oracleBody, finalLayer, readout] htail
  have hall := (hfirst.app hx).seqAll_append [firstLayer, middleX]
    (pieces middleCell ++ [oracleBody, finalLayer, readout]) hrest
  rw [program_shape]
  exact hall

/-- The complete command is the actual exact-fragment interpreter result for this file.
Unused imported synthesis declarations cannot hide a failing whole-file run. -/
theorem denotes (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat) :
    ∃ actual : BaseCom dim,
      ScopedInterpretation.denoteExact body.file.gadgets 1024 ae dim (.lit AB) (.lit MB)
        (.lit M) env body.file.prog = some actual ∧
      ∀ ρ, c_eval actual ρ = c_eval (command env ae dim AB MB M) ρ := by
  apply ScopedInterpretation.RealizesExact.denote
  exact ScopedInterpretation.RealizesExact.of_allocated ScopedArtifact.compilation_pin
    (allocated env ae dim AB MB M)

#verify_clean h_allocated
#verify_clean layer_allocated
#verify_clean readout_one_allocated
#verify_clean readout_allocated
#verify_clean middle_base
#verify_clean allocated
#verify_clean denotes

end FormalRV.Examples.DJ.ProgramAllocated
