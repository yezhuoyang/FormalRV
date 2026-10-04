import FormalRV.Examples.Grover.MCZModel
import FormalRV.Examples.Grover.CZRegion
import FormalRV.QParamSpecPPM.Regions.RegionLoop
import FormalRV.QParamSpecPPM.Regions.RegionTransport

/-! A whole multi-control cell composed from compact CCX and CZ capsules. Static
space reserved by an unselected branch is explicit and its channel is the identity. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace FormalRV.Examples.Grover.MCZRegion
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.CheckedCompilation
open FormalRV.QParamSpecPPM.RegionComposition FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.Examples.Grover.MCZModel

theorem idle (dim D M lo hi : Nat) (hlo : lo≤hi) (hD : D≤lo) (hhi : hi≤M) (hM : M<dim) :
    Capsule dim D M lo hi Com.cskip Com.cskip id :=
  ⟨hlo,hD,hhi,hM,lowersUpToJunkOn_refl _ _,fun _ _ => trivial,
    fun C _ => junkCommutesWith_id C,fun _ _ _ _ _ h => h,
    fun kept _ => frameClosed_id _ kept _,fun U _ => resourceLocal_id U⟩

theorem ccx_capsule (dim D a b t AB MB M : Nat)
    (ha : a<D) (hb : b<D) (ht : t<D) (hab : a≠b) (hat : a≠t) (hbt : b≠t)
    (hD : D≤AB) (hA : AB+21≤MB) (hR : MB+63≤M) (hM : M<dim) :
    Capsule dim D M MB (MB+63) (ccx dim a b t AB MB M) (ccxCom dim a b t)
      (ccxJ dim a b t AB MB M) := by
  simpa only [ccx,ccxJ,cfg,cursor,PrimitiveRotation.slot,CCXCompilerCertificate.source,
    nexpr_eval,Nat.add_zero,Nat.zero_add] using
    CCXCompact.capsule (cfg AB MB M) cursor [] [] dim D (.lit 0) (.lit a) (.lit b) (.lit t)
      (by constructor <;> simp only [cfg,cursor,nexpr_eval,PrimitiveRotation.ancilla,PrimitiveRotation.slot,Nat.add_zero,Nat.zero_add] <;> assumption)

theorem cz_capsule (dim D a b AB MB M : Nat)
    (ha : a<D) (hb : b<D) (hab : a≠b)
    (hD : D≤AB) (hA : AB+3≤MB) (hR : MB+9≤M) (hM : M<dim) :
    Capsule dim D M MB (MB+9) (cz dim a b AB MB M) (czCom dim a b)
      (czJ dim AB MB M) := by
  simpa only [cz,czJ,cfg,cursor,PrimitiveRotation.slot,CZCompilerCertificate.source,
    nexpr_eval,Nat.add_zero,Nat.zero_add] using
    CZRegion.capsule (cfg AB MB M) cursor [] [] dim D (.lit 0) (.lit a) (.lit b)
      (by constructor <;> simp only [cfg,cursor,nexpr_eval,Nat.add_zero,Nat.zero_add] <;> assumption)

theorem source_fresh (dim D m anc w : Nat) (ha : m+3≤anc) (hd : anc+m+1≤D) (hw : D≤w) :
    ComFresh w (mczCom dim m anc) := by
  have hh : ComFresh w (ccxCom dim 0 1 anc) := by
    simp only [ccxCom,ComFresh,BaseUCom.CCX,BaseUCom.H,BaseUCom.CNOT,BaseUCom.TDAG,BaseUCom.T,BaseUCom.Rz,BaseUCom.is_fresh]
    omega
  have hf : ComFresh w ((List.range m).foldl (fun C i => Com.useq C
      (ccxCom dim (i+2) (anc+i) (anc+i+1))) Com.cskip) := by
    apply ResourceCommutation.fresh_foldl _ _ Com.cskip trivial
    intro i hi
    have := List.mem_range.mp hi
    simp only [ccxCom,ComFresh,BaseUCom.CCX,BaseUCom.H,BaseUCom.CNOT,BaseUCom.TDAG,BaseUCom.T,BaseUCom.Rz,BaseUCom.is_fresh]
    omega
  have hr : ComFresh w ((List.range m).foldl (fun C i => Com.useq C
      (ccxCom dim (m+1-i) (anc+m-1-i) (anc+m-i))) Com.cskip) := by
    apply ResourceCommutation.fresh_foldl _ _ Com.cskip trivial
    intro i hi
    have := List.mem_range.mp hi
    simp only [ccxCom,ComFresh,BaseUCom.CCX,BaseUCom.H,BaseUCom.CNOT,BaseUCom.TDAG,BaseUCom.T,BaseUCom.Rz,BaseUCom.is_fresh]
    omega
  change (ComFresh w (ccxCom dim 0 1 anc) ∧ _) ∧ _
  refine ⟨⟨hh,hf⟩,?_,hr,hh⟩
  simp only [czCom,ComFresh,FormalRV.SQIRPort.controlled_Rz,BaseUCom.controlled_Rz,BaseUCom.Rz,BaseUCom.CNOT,BaseUCom.is_fresh]
  omega

theorem large_capsule (dim D m anc AB MB M : Nat)
    (ha : m+3≤anc) (hd : anc+m+1≤D) (hD : D≤AB)
    (hA : AB+42*m+45≤MB) (hR : MB+126*m+135≤M) (hM : M<dim) :
    ∃ J : DensityMat dim→DensityMat dim,
      Capsule dim D M MB (MB+126*m+135)
        (large dim m anc AB MB M) (mczCom dim m anc) J := by
  have hh := ccx_capsule dim D 0 1 anc AB MB M
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hD (by omega) (by omega) hM
  have hf := RegionComposition.fold dim D M (MB+63) 63 m
    (fun i => ccx dim (i+2) (anc+i) (anc+i+1) (AB+21+21*i) (MB+63+63*i) M)
    (fun i => ccxCom dim (i+2) (anc+i) (anc+i+1))
    (fun i => ccxJ dim (i+2) (anc+i) (anc+i+1) (AB+21+21*i) (MB+63+63*i) M)
    (by omega) (by omega) hM (fun i hi => ?_)
  · have hc := cz_capsule dim D (anc+m) (m+2) (AB+21+21*m) (MB+63+63*m) M
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hM
    rw [show MB+63+63*m+9=MB+72+63*m by omega] at hc
    have hr := RegionComposition.fold dim D M (MB+72+63*m) 63 m
      (fun i => ccx dim (m+1-i) (anc+m-1-i) (anc+m-i)
        (AB+24+21*m+21*i) (MB+72+63*m+63*i) M)
      (fun i => ccxCom dim (m+1-i) (anc+m-1-i) (anc+m-i))
      (fun i => ccxJ dim (m+1-i) (anc+m-1-i) (anc+m-i)
        (AB+24+21*m+21*i) (MB+72+63*m+63*i) M)
      (by omega) (by omega) hM (fun i hi => ?_)
    · rw [show MB+72+63*m+63*m=MB+72+126*m by omega] at hr
      have ht := ccx_capsule dim D 0 1 anc (AB+24+42*m) (MB+72+126*m) M
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) hM
      rw [show MB+72+126*m+63=MB+126*m+135 by omega] at ht
      have hall := hh.seq (hf.seq (hc.seq (hr.seq ht)))
      refine ⟨_,hall.congr ?_ ?_ (fun w hw => source_fresh dim D m anc w ha hd hw)⟩
      · intro ρ; rfl
      · intro ρ
        simp only [mczCom,mczChainCom,mczRevCom,c_eval_useq_rw]
    · convert ccx_capsule dim D (m+1-i) (anc+m-1-i) (anc+m-i)
        (AB+24+21*m+21*i) (MB+72+63*m+63*i) M
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) hM using 1 <;> omega
  · convert ccx_capsule dim D (i+2) (anc+i) (anc+i+1) (AB+21+21*i) (MB+63+63*i) M
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) hM using 1 <;> omega

theorem capsule (dim D n anc AB MB M : Nat) (hn : 2≤n)
    (ha : n≤anc) (hd : anc+(n-2)≤D) (hD : D≤AB)
    (hA : AB+width n≤MB) (hR : MB+3*width n≤M) (hM : M<dim) :
    ∃ J : DensityMat dim→DensityMat dim,
      Capsule dim D M MB (MB+3*width n) (command dim n anc AB MB M) (source dim n anc) J := by
  by_cases hg : n-2≠0
  · have hn3 : 3≤n := by omega
    have hwa : width n=42*(n-3)+48 := rfl
    obtain ⟨J,h⟩ := large_capsule dim D (n-3) anc AB MB M
      (by omega) (by omega) hD (by omega) (by omega) hM
    have hp := idle dim D M (MB+126*(n-3)+135) (MB+3*width n)
      (by omega) (by omega) hR hM
    have hall := h.seq hp
    refine ⟨_,hall.congr ?_ ?_ ?_⟩
    · intro ρ; simp only [command,if_pos hg,c_eval_useq_rw,c_eval_skip_rw]
    · intro ρ; simp only [source,if_pos hg,c_eval_useq_rw,c_eval_skip_rw]
    · intro w hw
      simp only [source,if_pos hg]
      exact source_fresh dim D (n-3) anc w (by omega) (by omega) hw
  · have hn2 : n=2 := by omega
    subst n
    have hw : width 2=48 := rfl
    have hp := idle dim D M MB (MB+135) (by omega) (by omega) (by omega) hM
    have hc := cz_capsule dim D 0 1 (AB+45) (MB+135) M
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hM
    have hall := hp.seq hc
    rw [show MB+135+9=MB+3*width 2 by omega] at hall
    refine ⟨_,hall.congr ?_ ?_ ?_⟩
    · intro ρ; simp only [command,if_neg hg,c_eval_useq_rw,c_eval_skip_rw]
    · intro ρ; simp only [source,if_neg hg,c_eval_useq_rw,c_eval_skip_rw]
    · intro w hw
      simp only [source,if_neg hg]
      exact hc.source_fresh w hw

#verify_clean ccx_capsule
#verify_clean large_capsule
#verify_clean capsule
end FormalRV.Examples.Grover.MCZRegion


