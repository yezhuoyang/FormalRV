import FormalRV.QParamSpec.Hoare.Record.RecordMeasurementFrame
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Parameters
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3CoherentCopies

/-!
# Classical saved record of the third-step tail

The actual third-step tail makes its saved record classical for every full input state. `release_classical`
and `back_classical` treat the release and add-back stages, and `command_classical` the whole tail; only the
measurement and its untouched record are used, while active data uses source rows.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop3StepClassical

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.BasisRail (strideWires)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open HoareLoop3LookupContract (StepLayout)
open HoareLoop3A2Lowering
open HoareLoop3CopyContract (copyC)
open RecordPartition RecordMeasurementFrame

theorem release_classical (dim flag rec : Nat) (hr : rec < dim) (hne : rec ≠ flag)
    (rho : DensityMat dim) :
    ClassicalOn dim rec 1 (c_eval (ModAddBackRow.releaseCell dim flag rec) rho) := by
  simp only [ModAddBackRow.releaseCell, c_eval_useq]
  exact meas_classical hr (.embedU _ ((BaseUCom.fresh_X _ _).mp hne)) .cskip _

theorem back_classical (v : String → Nat) (h : StepLayout v)
    (rho : DensityMat (v "dim")) :
    ClassicalOn (v "dim") (v "rslot") 1 (c_eval (backC v) rho) := by
  have hb := HoareLoop3A2Parameters.back_layout v h
  have he := HoareLoop3A2Parameters.persistent v h
  have hr := hb.records_fit
  have hd := hb.records_after
  unfold backC HoareModAddBackPlacement.command
  simp only [c_eval_useq, he]
  apply release_classical
  · omega
  · unfold ModAddBackRow.flagW
    omega

/-- Only the measurement and its untouched record are used here; active data uses source rows. -/
theorem command_classical (v : String → Nat) (h : StepLayout v) (aenv : ArrEnv)
    (rho : DensityMat (v "dim")) :
    ClassicalOn (v "dim") (v "rslot") 1 (c_eval (command v aenv) rho) := by
  have hp := Nat.lt_two_pow_self (n := 2 * v "w3")
  have he := HoareLoop3A2Parameters.persistent v h
  have hr : v "cb" ≤ v "rslot" := by unfold backBase at he; omega
  rw [HoareLoop3A2Parameters.command_eval]
  apply classical_avoids
    (.useq (copyC v false) (copyC v true)) (by
      intro q hq
      have hq' : q = v "rslot" := by simpa [strideWires] using! hq
      subst q
      exact .useq (HoareLoop3CoherentCopies.record_avoids v h false _ hr)
        (HoareLoop3CoherentCopies.record_avoids v h true _ hr))
  simp only [HoareLoop3A2Parameters.middle, c_eval_useq]
  exact back_classical v h _

#verify_clean release_classical
#verify_clean back_classical
#verify_clean command_classical

end FormalRV.Audit.Gidney2025.HoareLoop3StepClassical
