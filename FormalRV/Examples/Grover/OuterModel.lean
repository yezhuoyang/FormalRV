import FormalRV.Examples.Grover.OuterAllocated
import FormalRV.Examples.Grover.ProgramSites
import FormalRV.Examples.Grover.ProgramNumeric
import FormalRV.Examples.DJ.ProgramModel

/-! The actual surrounding Grover layers match their numeric physical model by
address arithmetic and existing local H/frame/readout interpretations. -/

set_option autoImplicit false

namespace FormalRV.Examples.Grover.OuterModel

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.Examples.Grover.OuterAllocated FormalRV.Examples.Grover.ProgramLayout

def hStart (env : VarEnv) (ae : ArrEnv) (w : Fin 3) : Nat := match w.val with
  | 0 => 0
  | 1 => ProgramSites.iterateBase env ae+ProgramSites.width (nval env ae)
  | _ => ProgramSites.iterateBase env ae+2*ProgramSites.width (nval env ae)+3*nval env ae

theorem h_site (env : VarEnv) (ae : ArrEnv) (w : Fin 3) (i : Nat) :
    (hNames w).s0.eval (envAt env i) ae = hStart env ae w+3*i := by
  rw [ProgramSites.h_site]
  fin_cases w <;>
    simp [hStart,ProgramSites.iterateBase,ProgramSites.value,envAt,nexpr_eval,nval]

theorem h_model (st : Cursor) (env : VarEnv) (ae : ArrEnv) (dim AB MB M A R : Nat)
    (w : Fin 3)
    (hR : ∀ i, st.base.eval (envAt env i) ae = R)
    (hS : ∀ i, (hNames w).s0.eval (envAt env i) ae = A+3*i) :
    hCommand (placement AB MB M) st ae dim env w =
      HLoopRegion.command dim (nval env ae) 0 (AB+A) (MB+R) M := by
  unfold hCommand DJ.ProgramAllocated.layerCommand HLoopRegion.command
  congr 1
  funext C i
  congr 1
  have hsites := h_sites w (envAt env i) ae
  apply DJ.ProgramModel.h_model
  · simp [placement,DJ.OracleLoopCertificate.envAt,nexpr_eval]
  · simp only [placement,nexpr_eval,show DJ.OracleLoopCertificate.envAt env i = envAt env i from rfl,hS]
    omega
  · simp only [placement,nexpr_eval,show DJ.OracleLoopCertificate.envAt env i = envAt env i from rfl,hsites.1,hS]
    omega
  · simp only [placement,nexpr_eval,show DJ.OracleLoopCertificate.envAt env i = envAt env i from rfl,hsites.2,hS]
    omega
  · simp only [placement,DJ.ProgramAllocated.layerBefore,nexpr_eval,h_width,
      show DJ.OracleLoopCertificate.envAt env i = envAt env i from rfl,hR]
    simp [envAt,nexpr_eval] <;> omega
  · rfl

theorem h (st : Cursor) (env : VarEnv) (ae : ArrEnv) (dim AB MB M R : Nat)
    (w : Fin 3) (hR : ∀ i, st.base.eval (envAt env i) ae = R) :
    hCommand (placement AB MB M) st ae dim env w =
      HLoopRegion.command dim (nval env ae) 0 (AB+hStart env ae w) (MB+R) M :=
  h_model st env ae dim AB MB M _ R w hR (h_site env ae w)

theorem guard_pin : xGuard = .testBit (.var "s") (.var "i") := by decide

theorem frame_x (env : VarEnv) (ae : ArrEnv) (dim AB MB M i : Nat) (ρ : DensityMat dim) :
    c_eval (FrameDictionary.frameCom ae dim (envAt env i) (placement AB MB M).ancBase
      (placement AB MB M).dataOff [⟨.var "i",.x,.q⟩]) ρ =
      c_eval (Com.embedU (BaseUCom.X i)) ρ := by
  simp only [FrameDictionary.frameCom,FrameDictionary.pauliCom,ToCirc.wireOf,
    nexpr_eval,List.foldl_cons,List.foldl_nil,placement,envAt,Nat.zero_add,
    c_eval_useq,c_eval_skip]
  rfl

theorem x_one (env : VarEnv) (ae : ArrEnv) (dim AB MB M i : Nat) (w : Fin 4)
    (ρ : DensityMat dim) :
    c_eval (xOne (placement AB MB M) ae dim (envAt env i) w) ρ =
      c_eval (if w.val<2 then maskCell dim ((GExpr.var "s").eval env ae) i
        else Com.embedU (BaseUCom.X i)) ρ := by
  unfold xOne
  split
  · rw [guard_pin]
    simp only [GPred.eval,nexpr_eval,envAt]
    change c_eval (if Nat.testBit ((GExpr.var "s").eval env ae) i then Com.cskip else _) ρ = _
    unfold maskCell
    split
    · next hb =>
        simp only [nexpr_eval] at hb
        simp only [hb,if_true]
    · next hb =>
        simp only [nexpr_eval] at hb
        simpa only [hb,if_false] using frame_x env ae dim AB MB M i ρ
  · exact frame_x env ae dim AB MB M i ρ

theorem x (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat) (w : Fin 4)
    (ρ : DensityMat dim) :
    c_eval (xCommand (placement AB MB M) ae dim env w) ρ =
      c_eval (if w.val<2 then maskCom dim ((GExpr.var "s").eval env ae) (nval env ae)
        else xBandCom dim (nval env ae)) ρ := by
  unfold xCommand
  split
  · next hw =>
      apply eval_foldl_congr _ _ _ (fun i _ ρ => ?_) _ _ (fun _ => rfl) ρ
      simpa only [hw,if_pos] using x_one env ae dim AB MB M i w ρ
  · next hw =>
      apply eval_foldl_congr _ _ _ (fun i _ ρ => ?_) _ _ (fun _ => rfl) ρ
      simpa only [hw,if_neg] using x_one env ae dim AB MB M i w ρ

theorem readout_one (env : VarEnv) (ae : ArrEnv) (dim AB MB M i : Nat) :
    readoutOne (placement AB MB M) ae dim (envAt env i) =
      RecordedReadout.command dim i M ((GExpr.var "rec").eval env ae+nval env ae+i) := by
  simp [readoutOne,placement,readoutRecord,envAt,nexpr_eval,nval]

theorem readout (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat) :
    readoutCommand (placement AB MB M) ae dim env =
      ProgramNumeric.readout dim (nval env ae) ((GExpr.var "rec").eval env ae) M := by
  unfold readoutCommand ProgramNumeric.readout
  congr 1
  funext C i
  rw [readout_one]

#verify_clean FormalRV.Examples.Grover.OuterModel.h
#verify_clean FormalRV.Examples.Grover.OuterModel.x
#verify_clean FormalRV.Examples.Grover.OuterModel.readout

end FormalRV.Examples.Grover.OuterModel
