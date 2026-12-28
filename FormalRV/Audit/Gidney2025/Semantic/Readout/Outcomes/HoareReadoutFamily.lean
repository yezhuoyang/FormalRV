import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareReadoutFrame
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareCascadeContract
import FormalRV.QParamSpec.Hoare.Record.RecordMeasurement
import FormalRV.QParamSpec.Hoare.Record.RecordFrame
import FormalRV.QParamSpec.Hoare.Record.RecordPackedSelection

/-!
# Measured families and classical records of the readouts

This module treats measured families and classical records, reusing the existing readout channels:
`cell_classical` and `chain_classical` show that the readout cells and chain leave their records classical,
using only measurement and record locality, and `channel` gives the Z-readout channel on a spectator family.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareReadoutClassical

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)
open HoareReadoutContracts (mxCell mxChain)
open MzOutcomes (mzCell)

theorem cell_avoids (dim base stride cb k q : Nat)
    (hd : q ≠ base + stride * k) (hr : q ≠ cb + k) :
    ComAvoids q (mxCell dim base stride cb k) :=
  .useq (.embedU _ hd)
    (.useq (ComAvoids.writeCell q _ _ hd hr) (ComAvoids.writeCell q _ _ hr hd))

theorem cell_classical (dim base stride cb k : Nat) (hr : cb + k < dim)
    (hd : cb + k ≠ base + stride * k) (rho : DensityMat dim) :
    RecordPartition.ClassicalOn dim (cb + k) 1 (c_eval (mxCell dim base stride cb k) rho) := by
  simp only [mxCell, mzCell, c_eval_useq]
  exact RecordPartition.meas_classical hr
    (.embedU _ ((BaseUCom.fresh_X _ _).mp hd)) .cskip _

/-- Only measurement and record locality are used; active data still uses its source row. -/
theorem chain_classical (dim base stride cb W : Nat) (hr : cb + W ≤ dim)
    (hs : ∀ i j, i < W → j < W → base + stride * i ≠ cb + j)
    (rho : DensityMat dim) :
    ClassicalOnWires dim (strideWires cb 1 W) (c_eval (mxChain dim base stride cb W) rho) := by
  induction W with
  | zero =>
    simp [strideWires, ClassicalOnWires, bandProj]
    convert (one_mul _).symm
    exact Nat.cast_one
  | succ W ih =>
    change ClassicalOnWires dim (strideWires cb 1 (W + 1))
      (c_eval (.useq (mxChain dim base stride cb W) (mxCell dim base stride cb W)) rho)
    rw [c_eval_useq, strideWires_succ, Nat.one_mul]
    apply RecordPackedSelection.classical_append
    · intro q hq
      obtain ⟨k, hk, rfl⟩ := (mem_strideWires_one cb W q).mp hq
      omega
    · intro q hq
      have he : q = cb + W := by simpa using! hq
      omega
    · apply RecordChannelFrame.classical_channel
      · intro q hq
        obtain ⟨k, hk, rfl⟩ := (mem_strideWires_one cb W q).mp hq
        exact cell_avoids dim base stride cb W (cb + k)
          (hs W k (by omega) (by omega)).symm (by omega)
      · exact ih (by omega) (fun i j hi hj ↦ hs i j (by omega) (by omega))
    · have hc := cell_classical dim base stride cb W (by omega)
        (hs W W (by omega) (by omega)).symm (c_eval (mxChain dim base stride cb W) rho)
      have hc' := (classicalOnWires_stride dim (cb + W) 1 _).mpr hc
      simpa only [strideWires, List.range_one, List.map_cons, List.map_nil,
        Nat.mul_zero, Nat.add_zero] using! hc'

#verify_clean cell_avoids
#verify_clean cell_classical
#verify_clean chain_classical

end FormalRV.Audit.Gidney2025.HoareReadoutClassical

namespace FormalRV.Audit.Gidney2025.HoareMzSpectatorFamily

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open HoareReadoutContracts (Geometry mz_comOK)
open MzOutcomes (mzChain mzFold mzFold_succ mzAct mzFold_slot)

theorem channel (v : String → Nat) (h : Geometry v) (x : Nat) {I : Type}
    (S : Finset I) (a : I → ℂ) (f : I → Nat → Bool)
    (hc : ∀ i ∈ S, ∀ k < v "W", f i (v "cb" + k) = false)
    (hx : ∀ i ∈ S, ∀ k < v "W", f i (v "base" + v "stride" * k) = x.testBit k) :
    Triple (fun rho ↦ rho = superOf (v "dim") S a f)
      (mzChain (v "dim") (v "base") (v "stride") (v "cb") (v "W"))
      (fun rho ↦ rho = superOf (v "dim") S a
        (fun i ↦ mzFold (v "base") (v "stride") (v "cb") (v "W") (f i))) := by
  apply Triple.exactState
  apply FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_map
  intro i hi j hj
  rw [HoareOutcomes.mzDescending_pair _ _ _ _ _ h.stride_pos h.data_fit h.record_fit
    h.separated (f i) (f j) (hc i hi) (hc j hj) _ rfl]
  have he : ∀ k < v "W", f i (v "base" + v "stride" * k) =
      f j (v "base" + v "stride" * k) := fun k hk ↦ (hx i hi k hk).trans (hx j hj k hk).symm
  simp only [ite_eq_left he, one_smul]

#verify_clean channel
end FormalRV.Audit.Gidney2025.HoareMzSpectatorFamily
