import FormalRV.Examples.DJ.ProgramAllocated
import FormalRV.QParamSpecPPM.Regions.HLoopRegion

/-! Numeric region model of the actual complete DJ command. Equalities are established
at the BaseCom model boundary from physical address arithmetic, before channel evaluation. -/

set_option autoImplicit false

namespace FormalRV.Examples.DJ.ProgramModel

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.Examples.DJ.ScopedArtifact FormalRV.Examples.DJ.HLayout
open FormalRV.Examples.DJ.ProgramAllocated FormalRV.Examples.DJ.OracleLoopCertificate

theorem h_model (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (q : GExpr) (ns : Names) (Q AB MB M : Nat)
    (hq : cfg.dataOff.eval env ae + q.eval env ae = Q)
    (h0 : cfg.ancBase.eval env ae + ns.s0.eval env ae = AB)
    (h1 : cfg.ancBase.eval env ae + ns.s1.eval env ae = AB+1)
    (h2 : cfg.ancBase.eval env ae + ns.s2.eval env ae = AB+2)
    (hr : cfg.mBase.eval env ae + st.base.eval env ae = MB)
    (hm : cfg.measAnc.eval env ae = M) :
    hCommand cfg st ae dim env q ns = HRegion.command dim Q AB MB M := by
  simp only [hCommand, NamedHAllocation.command, HRegion.command,
    ← Nat.add_assoc, Nat.add_zero, hq, h0, h1, h2, hr, hm]

#verify_clean h_model

theorem first_base (env : VarEnv) (ae : ArrEnv) (k : Nat) :
    (layerBefore start firstCell).base.eval (envAt env k) ae = 9*k := by
  simp [layerBefore, start, first_width, nexpr_eval, envAt]
  omega

#verify_clean first_base

theorem middle_base (env : VarEnv) (ae : ArrEnv) :
    afterFirst.base.eval env ae = 9*nval env ae := by
  simp [afterFirst, layerAfter, start, first_width, nexpr_eval, nval]
  omega

#verify_clean middle_base

theorem final_base (AB MB M : Nat) (env : VarEnv) (ae : ArrEnv) (k : Nat) :
    (layerBefore (afterOracle (placement AB MB M)) finalCell).base.eval (envAt env k) ae =
      18*nval env ae+9+9*k := by
  simp only [layerBefore, afterOracle, OracleAllocated.after, nexpr_eval,
    ProgramAllocated.middle_base, OracleAllocated.cell_width, final_width]
  simp [envAt, nexpr_eval, nval]
  omega

#verify_clean final_base

theorem first_cell (env : VarEnv) (ae : ArrEnv) (dim AB MB M k : Nat) :
    hCommand (placement AB MB M) (layerBefore start firstCell) ae dim (envAt env k)
      (.var "i") firstNames = HLoopRegion.F dim 0 AB MB M k := by
  have hs := first_sites (envAt env k) ae
  simp only [envAt, eval_i] at hs
  apply h_model
  · simp [placement, envAt, nexpr_eval]
  · simpa [placement, nexpr_eval] using congrArg (fun x => AB+x) hs.1
  · simp only [placement, nexpr_eval, envAt, hs.2.1, hs.1]
    omega
  · simp only [placement, nexpr_eval, envAt, hs.2.2, hs.1]
    omega
  · change MB + (layerBefore start firstCell).base.eval (envAt env k) ae = MB+9*k
    rw [first_base]
  · rfl

theorem middle_cell (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat) :
    hCommand (placement AB MB M) afterFirst ae dim env (.var "n") middleNames =
      HRegion.command dim (nval env ae) (AB+3*nval env ae) (MB+9*nval env ae) M := by
  have hs := middle_sites env ae
  apply h_model
  · simp [placement, nexpr_eval, nval]
  · simpa [placement, nexpr_eval, nval] using congrArg (fun x => AB+x) hs.1
  · simp only [placement, nexpr_eval, hs.2.1, hs.1]
    change AB + (3 * (GExpr.var "n").eval env ae + 1) = AB + 3 * nval env ae + 1
    simp [nval, Nat.add_assoc]
  · simp only [placement, nexpr_eval, hs.2.2, hs.1]
    change AB + (3 * (GExpr.var "n").eval env ae + 2) = AB + 3 * nval env ae + 2
    simp [nval, Nat.add_assoc]
  · change MB + afterFirst.base.eval env ae = MB+9*nval env ae
    rw [middle_base]
  · rfl

theorem final_cell (env : VarEnv) (ae : ArrEnv) (dim AB MB M k : Nat) :
    hCommand (placement AB MB M) (layerBefore (afterOracle (placement AB MB M)) finalCell)
      ae dim (envAt env k) (.var "i") finalNames =
      HLoopRegion.F dim 0 (AB+6*nval env ae+3) (MB+18*nval env ae+9) M k := by
  have hs := final_sites (envAt env k) ae
  simp only [envAt, eval_i, eval_n] at hs
  apply h_model
  · simp [placement, envAt, nexpr_eval]
  · simp only [placement, nexpr_eval, envAt, hs.1]
    omega
  · simp only [placement, nexpr_eval, envAt, hs.2.1, hs.1]
    omega
  · simp only [placement, nexpr_eval, envAt, hs.2.2, hs.1]
    omega
  · change MB + (layerBefore (afterOracle (placement AB MB M)) finalCell).base.eval
      (envAt env k) ae = MB+18*nval env ae+9+9*k
    rw [final_base]
    omega
  · rfl

theorem first_layer (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat) :
    layerCommand (placement AB MB M) start ae dim env firstCell firstNames =
      HLoopRegion.command dim (nval env ae) 0 AB MB M := by
  unfold layerCommand HLoopRegion.command
  congr 1
  funext C k
  rw [first_cell]

theorem final_layer (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat) :
    layerCommand (placement AB MB M) (afterOracle (placement AB MB M)) ae dim env
      finalCell finalNames = HLoopRegion.command dim (nval env ae) 0
        (AB+6*nval env ae+3) (MB+18*nval env ae+9) M := by
  unfold layerCommand HLoopRegion.command
  congr 1
  funext C k
  rw [final_cell]

theorem middle_x (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat) (ρ : DensityMat dim) :
    c_eval (middleXCommand (placement AB MB M) ae dim env) ρ =
      c_eval (Com.embedU (BaseUCom.X (nval env ae))) ρ := by
  simp only [middleXCommand, FrameDictionary.frameCom, FrameDictionary.pauliCom,
    QParamPPM.ToCirc.wireOf, nexpr_eval, List.foldl_cons, List.foldl_nil, placement,
    Nat.zero_add, c_eval_useq, c_eval_skip, nval]

theorem readout_one (env : VarEnv) (ae : ArrEnv) (dim AB MB M k : Nat) :
    readoutOne (placement AB MB M) ae dim (envAt env k) =
      RecordedReadout.command dim k M (nval env ae+1+k) := by
  simp only [readoutOne, readout_record_value, placement, envAt, eval_i, eval_n,
    eval_lit, Nat.zero_add]

theorem readout_model (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat) :
    readoutCommand (placement AB MB M) ae dim env =
      (List.range (nval env ae)).foldl (fun C k => Com.useq C
        (RecordedReadout.command dim k M (nval env ae+1+k))) Com.cskip := by
  simp only [readoutCommand, readout_one]

noncomputable def command (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat) : BaseCom dim :=
  let n := nval env ae
  Com.useq (Com.useq (HLoopRegion.command dim n 0 AB MB M) (Com.embedU (BaseUCom.X n)))
    (Com.useq (HRegion.command dim n (AB+3*n) (MB+9*n) M)
      (Com.useq ((List.range n).foldl (fun C k => Com.useq C
        (OracleLoopCertificate.F env ae dim (AB+3*n+3) (MB+9*n+9) M k)) Com.cskip)
        (Com.useq (HLoopRegion.command dim n 0 (AB+6*n+3) (MB+18*n+9) M)
          ((List.range n).foldl (fun C k => Com.useq C
            (RecordedReadout.command dim k M (n+1+k))) Com.cskip))))

theorem channel (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat) (ρ : DensityMat dim) :
    c_eval (ProgramAllocated.command env ae dim AB MB M) ρ =
      c_eval (command env ae dim AB MB M) ρ := by
  dsimp only [ProgramAllocated.command, command]
  rw [first_layer, middle_cell, final_layer, readout_model]
  exact congrFun (c_useq_congr _ _ _ _
    (c_useq_congr _ _ _ _ rfl (funext (middle_x env ae dim AB MB M))) rfl) ρ

#verify_clean first_cell
#verify_clean middle_cell
#verify_clean final_cell
#verify_clean channel

end FormalRV.Examples.DJ.ProgramModel
