import FormalRV.Examples.DJ.ProgramModel
import FormalRV.Examples.DJ.SourceSemantic
import FormalRV.Examples.DJ.OracleRegion
import FormalRV.QParamSpecPPM.Regions.HRegionCapsules
import FormalRV.QParamSpecPPM.Regions.RegionTransport

/-! The complete parametric DJ target is assembled from proved H, CX and recorded
readout rules. Its only premises are physical region bounds; every software frame
is included in the local channel and is discharged before composition. -/
set_option autoImplicit false

namespace FormalRV.Examples.DJ.ProgramCertificate
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.RegionComposition FormalRV.QParamPPM.QuarterRotEncapsulation

theorem n_value (n a : Nat) : OracleLoopCertificate.nval (SourceSemantic.runEnv n a) [] = n := by
  simp [OracleLoopCertificate.nval, SourceSemantic.runEnv, nexpr_eval]

noncomputable def readout (dim n M : Nat) : BaseCom dim :=
  (List.range n).foldl (fun C k => Com.useq C
    (RecordedReadout.command dim k M (n+1+k))) Com.cskip
noncomputable def sourceReadout (dim n : Nat) : BaseCom dim :=
  (List.range n).foldl (fun C k => Com.useq C (mzIntoComC dim k (n+1+k))) Com.cskip

theorem readout_capsule (dim n M r : Nat) (hr : 2*n+1≤r) (hrM : r≤M) (hM : M<dim) :
    Capsule dim (2*n+1) M r r (readout dim n M) (sourceReadout dim n) id := by
  refine ⟨by omega, hr, hrM, hM, ?_, ?_, fun C _ => junkCommutesWith_id C,
    fun _ _ _ _ _ h => h, fun data _ => CheckedCompilation.frameClosed_id _ data _,
    fun U _ => resourceLocal_id U⟩
  · simpa only [pool, Nat.sub_self, List.range'_zero, readout, sourceReadout] using
      RecordedReadout.loop_lowering dim n M (fun k => k) (fun k => n+1+k) hM
      (fun k hk => by dsimp; constructor <;> omega)
      (fun k hk => by dsimp; constructor <;> omega)
  · intro w hw
    apply ResourceCommutation.fresh_foldl (List.range n)
      (fun k => mzIntoComC dim k (n+1+k)) Com.cskip trivial
    intro k hk
    have hk := List.mem_range.mp hk
    change (w≠k ∧ w≠n+1+k ∧ True) ∧ (w≠n+1+k ∧ w≠k ∧ True)
    exact ⟨⟨by omega, by omega, trivial⟩, by omega, by omega, trivial⟩

theorem oracle_source (dim n a : Nat) :
    OracleRegion.source (SourceSemantic.runEnv n a) [] dim =
      (List.range n).foldl (fun C k => Com.useq C
        (if a.testBit k then Com.embedU (BaseUCom.CNOT k n) else Com.cskip)) Com.cskip := by
  simp [OracleRegion.source, OracleLoopCertificate.S, OracleLoopCertificate.nval,
    OracleCompilerCertificate.guard, OracleLoopCertificate.envAt, SourceSemantic.runEnv,
    GPred.eval, nexpr_eval]

/-- Fully closed local-compilation proof for every admitted DJ parameter assignment. -/
theorem closed (dim n a AB MB M : Nat) (hn : 0<n)
    (hdata : 2*n+1≤AB) (hanc : AB+9*n+3≤MB) (hrec : MB+27*n+9≤M) (hM : M<dim) :
    ∃ J : DensityMat dim → DensityMat dim,
      Capsule dim (2*n+1) M MB (MB+27*n+9)
        (ProgramModel.command (SourceSemantic.runEnv n a) [] dim AB MB M)
        (SourceSemantic.model dim n a) J := by
  have hfirst := HRegionCapsules.layer dim n (2*n+1) 0 AB MB M
    ⟨by omega, by omega, by omega, hM⟩ (by omega) hdata (by omega)
  have hx := exact_operation dim (2*n+1) M (MB+9*n) (by omega) (by omega) hM
    (Com.embedU (BaseUCom.X n)) (fun w hw => by change w≠n; omega)
  have hmiddle := HRegionCapsules.single dim (2*n+1) n (AB+3*n) (MB+9*n) M
    (by omega) (by omega) (by omega) (by omega) hM
  have ho := OracleRegion.capsule (SourceSemantic.runEnv n a) [] dim (2*n+1)
    (AB+3*n+3) (MB+9*n+9) M
    ⟨by rw [n_value]; omega, by rw [n_value]; omega, by rw [n_value]; omega, hM⟩
    (by rw [n_value]; omega) (by omega) (by omega)
  rw [n_value, show (MB+9*n+9)+9*n=MB+18*n+9 by omega] at ho
  have hfinal := HRegionCapsules.layer dim n (2*n+1) 0
    (AB+6*n+3) (MB+18*n+9) M
    ⟨by omega, by omega, by omega, hM⟩ (by omega) (by omega) (by omega)
  rw [show (MB+18*n+9)+9*n=MB+27*n+9 by omega] at hfinal
  have hr := readout_capsule dim n M (MB+27*n+9) (by omega) hrec hM
  have hall := (hfirst.seq hx).seq (hmiddle.seq (ho.seq (hfinal.seq hr)))
  refine ⟨_, hall.congr ?_ ?_ (fun w hw => SourceSemantic.source_fresh dim n a w (by omega))⟩
  · intro ρ
    simp only [ProgramModel.command, n_value, OracleRegion.command, readout, n_value]
  · intro ρ
    simp only [SourceSemantic.model, HLoopRegion.source, HLoopRegion.S, Nat.zero_add,
      oracle_source, sourceReadout, FormalRV.Examples.DJ.Spec.recCellCom,
      mzIntoComC, c_eval_useq]

#verify_clean readout_capsule
#verify_clean oracle_source
#verify_clean closed
end FormalRV.Examples.DJ.ProgramCertificate
