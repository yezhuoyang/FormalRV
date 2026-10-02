import FormalRV.Examples.Grover.ProgramRecords
import FormalRV.Examples.Grover.CompactModelBridge

/-! Actual MCZ chain allocation agrees with the proved numeric region model. The
only temporary cursor premise is a scalar invariance equation under the local loop
binder; the whole-program client discharges it from the actual cursor expressions. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace FormalRV.Examples.Grover.MCZModelBridge

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.Examples.Grover.OuterAllocated FormalRV.Examples.Grover.ProgramAllocated
open FormalRV.Examples.Grover.ProgramSites FormalRV.Examples.Grover.ProgramRecords

def jenv (env : VarEnv) (j : Nat) : VarEnv := ("j",1+j)::env

theorem head_model (AB MB M dim : Nat) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (d : Bool) (ρ : DensityMat dim) :
    c_eval (ccxCommand (placement AB MB M) st ae dim env d 0) ρ =
      c_eval (MCZModel.ccx dim 0 1 (value env ae "anc")
        (AB+mczBase env ae d) (MB+st.base.eval env ae) M) ρ := by
  unfold ccxCommand
  apply CompactModelBridge.ccx
  · rfl
  · rfl
  · simp [placement, nexpr_eval, CCXLayout.target, value]
  · rw [ccx_site]
    simp [placement, nexpr_eval]
  · rfl
  · rfl

#verify_clean head_model

theorem forward_cell (AB MB M dim : Nat) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (d : Bool) (j : Nat) (hst : st.base.eval (jenv env j) ae = st.base.eval env ae)
    (ρ : DensityMat dim) :
    c_eval (ccxCommand (placement AB MB M)
      (chainBefore (afterHead (placement AB MB M) st d) d 1) ae dim (jenv env j) d 1) ρ =
      c_eval (MCZModel.ccx dim (j+2) (value env ae "anc"+j) (value env ae "anc"+j+1)
        (AB+mczBase env ae d+21+21*j) (MB+st.base.eval env ae+63+63*j) M) ρ := by
  unfold ccxCommand
  apply CompactModelBridge.ccx
  · simp [placement, CCXLayout.controlA, nexpr_eval, jenv]; omega
  · simp [placement, CCXLayout.controlB, nexpr_eval, jenv, value]; omega
  · simp [placement, CCXLayout.target, nexpr_eval, jenv, value]; omega
  · rw [ccx_site]
    simp [placement, mczBase, iterateBase, jenv, value, nexpr_eval]
    omega
  · rw [chain_before, afterHead, ccx_after, hst]
    simp [placement, value, jenv, nexpr_eval]
    omega
  · rfl

#verify_clean forward_cell

theorem forward_model (AB MB M dim : Nat) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (d : Bool) (hst : ∀ j, st.base.eval (jenv env j) ae = st.base.eval env ae)
    (ρ : DensityMat dim) :
    c_eval (chainCommand (placement AB MB M) (afterHead (placement AB MB M) st d)
      ae dim env d 1) ρ =
      c_eval (MCZModel.forward dim (value env ae "n"-3) (value env ae "anc")
        (AB+mczBase env ae d) (MB+st.base.eval env ae) M) ρ := by
  dsimp only [chainCommand, MCZModel.forward]
  simp only [Nat.sub_sub, Nat.reduceAdd]
  apply eval_foldl_congr _ _ _ ?_ Com.cskip Com.cskip (fun _ => rfl) ρ
  intro j _ σ
  exact forward_cell AB MB M dim st env ae d j (hst j) σ

#verify_clean forward_model

theorem central_model (AB MB M dim : Nat) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (d : Bool) (hn : 3≤value env ae "n") (ρ : DensityMat dim) :
    c_eval (czCommand (placement AB MB M) (afterForward (placement AB MB M) st d)
      ae dim env d true) ρ =
      c_eval (MCZModel.cz dim (value env ae "anc"+(value env ae "n"-3))
        (value env ae "n"-3+2) (AB+mczBase env ae d+21+21*(value env ae "n"-3))
        (MB+st.base.eval env ae+63+63*(value env ae "n"-3)) M) ρ := by
  unfold czCommand
  apply CompactModelBridge.cz
  · simp only [placement, CZOccurrences.a, ↓reduceIte, nexpr_eval, Nat.zero_add]
    change (value env ae "anc"+value env ae "n")-3 = _
    omega
  · simp only [placement, CZOccurrences.b, ↓reduceIte, nexpr_eval, Nat.zero_add]
    change value env ae "n"-1 = _
    omega
  · rw [cz_site]
    simp only [placement, nexpr_eval, ↓reduceIte]
    omega
  · rw [afterForward, chain_after, afterHead, ccx_after]
    simp only [placement, nexpr_eval]
    omega
  · rfl

#verify_clean central_model

theorem reverse_cell (AB MB M dim : Nat) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (d : Bool) (j : Nat) (hn : 3≤value env ae "n")
    (hst : st.base.eval (jenv env j) ae = st.base.eval env ae) (ρ : DensityMat dim) :
    c_eval (ccxCommand (placement AB MB M)
      (chainBefore (afterCentral (placement AB MB M) st d) d 2) ae dim (jenv env j) d 2) ρ =
      c_eval (MCZModel.ccx dim (value env ae "n"-3+1-j)
        (value env ae "anc"+(value env ae "n"-3)-1-j)
        (value env ae "anc"+(value env ae "n"-3)-j)
        (AB+mczBase env ae d+24+21*(value env ae "n"-3)+21*j)
        (MB+st.base.eval env ae+72+63*(value env ae "n"-3)+63*j) M) ρ := by
  unfold ccxCommand
  apply CompactModelBridge.ccx
  · simp [placement, CCXLayout.controlA, nexpr_eval, jenv, value] at hn ⊢
    omega
  · simp [placement, CCXLayout.controlB, nexpr_eval, jenv, value] at hn ⊢
    omega
  · simp [placement, CCXLayout.target, nexpr_eval, jenv, value] at hn ⊢
    omega
  · rw [ccx_site]
    simp [placement, mczBase, iterateBase, jenv, value, nexpr_eval]
    omega
  · rw [chain_before, afterCentral, cz_after, afterForward, chain_after,
      afterHead, ccx_after, hst]
    simp [placement, value, jenv, nexpr_eval]
    omega
  · rfl

#verify_clean reverse_cell

theorem reverse_model (AB MB M dim : Nat) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (d : Bool) (hn : 3≤value env ae "n")
    (hst : ∀ j, st.base.eval (jenv env j) ae = st.base.eval env ae) (ρ : DensityMat dim) :
    c_eval (chainCommand (placement AB MB M) (afterCentral (placement AB MB M) st d)
      ae dim env d 2) ρ =
      c_eval (MCZModel.reverse dim (value env ae "n"-3) (value env ae "anc")
        (AB+mczBase env ae d) (MB+st.base.eval env ae) M) ρ := by
  dsimp only [chainCommand, MCZModel.reverse]
  rw [show nval env ae-2-1 = value env ae "n"-3 by
    change value env ae "n"-2-1 = value env ae "n"-3
    omega]
  exact eval_foldl_congr (List.range (value env ae "n"-3))
    (fun j => ccxCommand (placement AB MB M)
      (chainBefore (afterCentral (placement AB MB M) st d) d 2)
        ae dim (jenv env j) d 2)
    (fun j => MCZModel.ccx dim (value env ae "n"-3+1-j)
      (value env ae "anc"+(value env ae "n"-3)-1-j)
      (value env ae "anc"+(value env ae "n"-3)-j)
      (AB+mczBase env ae d+24+21*(value env ae "n"-3)+21*j)
      (MB+st.base.eval env ae+72+63*(value env ae "n"-3)+63*j) M)
    (fun j _ σ => reverse_cell AB MB M dim st env ae d j hn (hst j) σ)
    Com.cskip Com.cskip (fun _ => rfl) ρ

theorem tail_model (AB MB M dim : Nat) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (d : Bool) (ρ : DensityMat dim) :
    c_eval (ccxCommand (placement AB MB M) (afterReverse (placement AB MB M) st d)
      ae dim env d 3) ρ =
      c_eval (MCZModel.ccx dim 0 1 (value env ae "anc")
        (AB+mczBase env ae d+24+42*(value env ae "n"-3))
        (MB+st.base.eval env ae+72+126*(value env ae "n"-3)) M) ρ := by
  unfold ccxCommand
  apply CompactModelBridge.ccx
  · rfl
  · rfl
  · simp [placement, nexpr_eval, CCXLayout.target, value]
  · rw [ccx_site]
    simp only [placement, nexpr_eval]
    omega
  · rw [afterReverse, chain_after, afterCentral, cz_after, afterForward,
      chain_after, afterHead, ccx_after]
    simp only [placement, nexpr_eval]
    omega
  · rfl

theorem large_model (AB MB M dim : Nat) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (d : Bool) (hn : 3≤value env ae "n")
    (hst : ∀ j, st.base.eval (jenv env j) ae = st.base.eval env ae) (ρ : DensityMat dim) :
    c_eval (largeCommand (placement AB MB M) st ae dim env d) ρ =
      c_eval (MCZModel.large dim (value env ae "n"-3) (value env ae "anc")
        (AB+mczBase env ae d) (MB+st.base.eval env ae) M) ρ := by
  dsimp only [largeCommand, MCZModel.large]
  exact congrFun (c_useq_congr _ _ _ _ (funext (head_model AB MB M dim st env ae d))
    (c_useq_congr _ _ _ _ (funext (forward_model AB MB M dim st env ae d hst))
      (c_useq_congr _ _ _ _ (funext (central_model AB MB M dim st env ae d hn))
        (c_useq_congr _ _ _ _ (funext (reverse_model AB MB M dim st env ae d hn hst))
          (funext (tail_model AB MB M dim st env ae d)))))) ρ

theorem mcz_model (AB MB M dim : Nat) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (d : Bool) (hn : 2≤value env ae "n")
    (hst : ∀ j, st.base.eval (jenv env j) ae = st.base.eval env ae) (ρ : DensityMat dim) :
    c_eval (mczCommand (placement AB MB M) st ae dim env d) ρ =
      c_eval (MCZModel.command dim (value env ae "n") (value env ae "anc")
        (AB+mczBase env ae d) (MB+st.base.eval env ae) M) ρ := by
  dsimp only [mczCommand, MCZModel.command]
  simp only [GPred.eval, nexpr_eval, bne_iff_ne]
  change c_eval (if value env ae "n"-2 ≠ 0 then
      largeCommand (placement AB MB M) st ae dim env d else
      czCommand (placement AB MB M) (beforeSmall (placement AB MB M) st d)
        ae dim env d false) ρ = _
  by_cases h : value env ae "n"-2=0
  · have hn2 : value env ae "n"=2 := by omega
    simp only [h, ne_eq, not_true_eq_false, ↓reduceIte]
    unfold czCommand
    apply CompactModelBridge.cz
    · rfl
    · rfl
    · rw [cz_site]
      simp only [placement, nexpr_eval, Bool.false_eq_true, ↓reduceIte, hn2]
      omega
    · rw [beforeSmall, large_after]
      simp only [placement, nexpr_eval, hn2]
      omega
    · rfl
  · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
    exact large_model AB MB M dim st env ae d (by omega) hst ρ

#verify_clean forward_model
#verify_clean reverse_model
#verify_clean large_model
#verify_clean mcz_model

end FormalRV.Examples.Grover.MCZModelBridge
