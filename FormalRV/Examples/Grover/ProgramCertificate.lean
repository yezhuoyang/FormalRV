import FormalRV.Examples.Grover.ProgramNumeric
import FormalRV.Examples.Grover.ProgramSource
import FormalRV.Examples.Grover.MCZRegion
import FormalRV.QParamSpecPPM.Regions.HRegionCapsules

/-! The complete Grover compiler proof: local exact gate capsules compose through
both multi-control arms, both iteration loops, and the final recorded readout. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace FormalRV.Examples.Grover.ProgramCertificate
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.CheckedCompilation
open FormalRV.QParamSpecPPM.RegionComposition FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.Examples.Grover.ProgramNumeric

 theorem h_source (dim n : Nat) : HLoopRegion.source dim n 0=FormalRV.QParam.Ex1.hBandCom dim 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [HLoopRegion.source,List.range_succ,List.foldl_append,List.foldl_cons,
      List.foldl_nil,HLoopRegion.S,FormalRV.QParam.Ex1.hBandCom] at ih ⊢
    rw [ih]

noncomputable def sourceReadout (dim n rec : Nat) : BaseCom dim :=
  (List.range n).foldl (fun C i => Com.useq C (mzIntoComC dim i (rec+n+i))) Com.cskip

theorem readout_source (dim n R : Nat) :
    (List.range n).foldl (fun C i => Com.useq C (mzIntoComC dim i (R+i))) Com.cskip =
      Spec.Read.recLoop dim R n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
      Spec.Read.recLoop]
    rw [ih]
    rfl

theorem mask_fresh (dim n s D w : Nat) (hn : n≤D) (hw : D≤w) :
    ComFresh w (maskCom dim s n) := by
  apply ResourceCommutation.fresh_foldl _ _ Com.cskip trivial
  intro i hi
  have := List.mem_range.mp hi
  unfold maskCell
  split <;> simp only [xCom,ComFresh,BaseUCom.X,BaseUCom.is_fresh] <;> omega

theorem x_fresh (dim n D w : Nat) (hn : n≤D) (hw : D≤w) : ComFresh w (xBandCom dim n) := by
  apply ResourceCommutation.fresh_foldl _ _ Com.cskip trivial
  intro i hi
  have := List.mem_range.mp hi
  change w≠i
  omega

theorem readout_capsule (dim n rec M R : Nat) (hr : rec+2*n≤R) (hrM : R≤M) (hM : M<dim) :
    Capsule dim (rec+2*n) M R R (readout dim n rec M) (Spec.Read.recLoop dim (rec+n) n) id := by
  have h : Capsule dim (rec+2*n) M R R (readout dim n rec M) (sourceReadout dim n rec) id := by
    refine ⟨by omega,hr,hrM,hM,?_,?_,fun C _ => junkCommutesWith_id C,
      fun _ _ _ _ _ h => h,fun kept _ => frameClosed_id _ kept _,fun U _ => resourceLocal_id U⟩
    · simpa only [pool,Nat.sub_self,List.range'_zero,readout,sourceReadout] using
        RecordedReadout.loop_lowering dim n M (fun i => i) (fun i => rec+n+i) hM
          (fun i hi => by dsimp; constructor <;> omega)
          (fun i hi => by dsimp; constructor <;> omega)
    · intro w hw
      apply ResourceCommutation.fresh_foldl _ _ Com.cskip trivial
      intro i hi
      have := List.mem_range.mp hi
      change (w≠i ∧ w≠rec+n+i ∧ True) ∧ (w≠rec+n+i ∧ w≠i ∧ True)
      exact ⟨⟨by omega,by omega,trivial⟩,by omega,by omega,trivial⟩
  simpa only [sourceReadout,readout_source] using h

theorem iteration_capsule (dim D n s anc AB MB M : Nat) (hn : 2≤n)
    (ha : n≤anc) (hd : anc+(n-2)≤D) (hD : D≤AB)
    (hA : AB+width n≤MB) (hR : MB+3*width n≤M) (hM : M<dim) :
    ∃ J : DensityMat dim→DensityMat dim,
      Capsule dim D M MB (MB+3*width n)
        (iterate dim n s anc AB MB M) (ProgramSource.iterate dim n s anc) J := by
  have hB : width n=6*n+2*MCZModel.width n := rfl
  have hnD : n≤D := by omega
  have hm0 := exact_operation dim D M MB (by omega) (by omega) hM (maskCom dim s n)
    (fun w hw => mask_fresh dim n s D w hnD hw)
  obtain ⟨Jo,ho⟩ := MCZRegion.capsule dim D n anc AB MB M hn ha hd hD (by omega) (by omega) hM
  have hm1 := exact_operation dim D M (MB+3*MCZModel.width n) (by omega) (by omega) hM
    (maskCom dim s n) (fun w hw => mask_fresh dim n s D w hnD hw)
  have hh1 := HRegionCapsules.layer dim n D 0 (AB+MCZModel.width n) (MB+3*MCZModel.width n) M
    ⟨by omega,by omega,by omega,hM⟩ (by omega) (by omega) (by omega)
  have hx1 := exact_operation dim D M (MB+3*MCZModel.width n+9*n) (by omega) (by omega) hM
    (xBandCom dim n) (fun w hw => x_fresh dim n D w hnD hw)
  obtain ⟨Jd,hdf⟩ := MCZRegion.capsule dim D n anc
    (AB+MCZModel.width n+3*n) (MB+3*MCZModel.width n+9*n) M
    hn ha hd (by omega) (by omega) (by omega) hM
  rw [show MB+3*MCZModel.width n+9*n+3*MCZModel.width n=MB+6*MCZModel.width n+9*n by omega] at hdf
  have hx2 := exact_operation dim D M (MB+6*MCZModel.width n+9*n) (by omega) (by omega) hM
    (xBandCom dim n) (fun w hw => x_fresh dim n D w hnD hw)
  have hh2 := HRegionCapsules.layer dim n D 0
    (AB+2*MCZModel.width n+3*n) (MB+6*MCZModel.width n+9*n) M
    ⟨by omega,by omega,by omega,hM⟩ (by omega) (by omega) (by omega)
  rw [show MB+6*MCZModel.width n+9*n+9*n=MB+3*width n by omega] at hh2
  have hall := hm0.seq (ho.seq (hm1.seq (hh1.seq (hx1.seq (hdf.seq (hx2.seq hh2))))))
  refine ⟨_,hall.congr (fun _ => rfl) ?_ ?_⟩
  · intro ρ
    simp only [ProgramSource.iterate,gdCom,h_source,c_eval_useq_rw]
  · intro w hw
    simpa only [ProgramSource.iterate,gdCom,ComFresh,h_source,and_assoc] using hall.source_fresh w hw

theorem closed (dim n k s anc rec AB MB M : Nat) (hn : 2≤n)
    (ha : n≤anc) (har : anc+(n-2)≤rec) (hD : rec+2*n≤AB)
    (hA : AB+3*n+k*width n≤MB) (hR : MB+3*(3*n+k*width n)≤M) (hM : M<dim) :
    ∃ J : DensityMat dim→DensityMat dim,
      Capsule dim (rec+2*n) M MB (MB+3*(3*n+k*width n))
        (command dim n k s anc rec AB MB M) (ProgramSource.command dim n k s anc rec) J := by
  classical
  have hh := HRegionCapsules.layer dim n (rec+2*n) 0 AB MB M
    ⟨by omega,by omega,by omega,hM⟩ (by omega) hD (by omega)
  have hcell : ∀ i : Fin k, ∃ J : DensityMat dim→DensityMat dim,
      Capsule dim (rec+2*n) M (MB+9*n+3*(i.val*width n)) (MB+9*n+3*(i.val*width n)+3*width n)
        (iterate dim n s anc (AB+3*n+i.val*width n) (MB+9*n+3*(i.val*width n)) M)
        (ProgramSource.iterate dim n s anc) J := by
    intro i
    have hiw : i.val*width n+width n≤k*width n := by
      calc _=(i.val+1)*width n := by ring
           _≤_ := Nat.mul_le_mul_right _ (by omega)
    exact iteration_capsule dim (rec+2*n) n s anc
      (AB+3*n+i.val*width n) (MB+9*n+3*(i.val*width n)) M hn ha (by omega)
      (by omega) (by omega) (by omega) hM
  choose J hJ using hcell
  let Jf : Nat→DensityMat dim→DensityMat dim := fun i => if hi : i<k then J ⟨i,hi⟩ else id
  have hl := RegionComposition.fold dim (rec+2*n) M (MB+9*n) (3*width n) k
    (fun i => iterate dim n s anc (AB+3*n+i*width n) (MB+9*n+3*(i*width n)) M)
    (fun _ => ProgramSource.iterate dim n s anc) Jf (by omega) (by nlinarith) hM (fun i hi => ?_)
  · rw [show MB+9*n+3*width n*k=MB+3*(3*n+k*width n) by ring] at hl
    have hr := readout_capsule dim n rec M (MB+3*(3*n+k*width n)) (by omega) hR hM
    have hall := hh.seq (hl.seq hr)
    refine ⟨_,hall.congr (fun _ => rfl) ?_ ?_⟩
    · intro ρ
      simp only [ProgramSource.command,h_source,c_eval_useq_rw]
    · intro w hw
      simpa only [ProgramSource.command,ComFresh,h_source] using hall.source_fresh w hw
  · simpa only [Jf,dif_pos hi,show MB+9*n+3*width n*i=MB+9*n+3*(i*width n) by ring,
      show MB+9*n+3*width n*(i+1)=MB+9*n+3*(i*width n)+3*width n by ring] using hJ ⟨i,hi⟩

theorem source_and_closed (dim n k s anc rec AB MB M : Nat) (hn : 2≤n)
    (ha : n≤anc) (har : anc+(n-2)≤rec) (hD : rec+2*n≤AB)
    (hA : AB+3*n+k*width n≤MB) (hR : MB+3*(3*n+k*width n)≤M) (hM : M<dim) :
    ∃ (Cs : BaseCom dim) (J : DensityMat dim→DensityMat dim),
      (FormalRV.QParam.elabAt grGadgets [] 32 (Spec.groverEnv n k s anc rec) grProgC).toBaseCom
        [] dim (Spec.groverEnv n k s anc rec) 0=some Cs ∧
      Capsule dim (rec+2*n) M MB (MB+3*(3*n+k*width n))
        (command dim n k s anc rec AB MB M) Cs J := by
  obtain ⟨J,hJ⟩ := closed dim n k s anc rec AB MB M hn ha har hD hA hR hM
  exact ⟨_,J,ProgramSource.lowering dim n k s anc rec hn,hJ⟩

#verify_clean readout_capsule
#verify_clean iteration_capsule
#verify_clean closed
#verify_clean source_and_closed
end FormalRV.Examples.Grover.ProgramCertificate
