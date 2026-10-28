import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareReadoutContracts
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareAddNoCarry
import FormalRV.QParamSpec.Hoare.Frame.ResetFrameCells

/-!
# X-readout locality and retention of the accumulator and carry rails

This module proves X-readout locality and the retention of the accumulator and carry rails, reusing the
shared cell frame rule and the maintained readout command: the readout touches only its measured data wires
and physical records (`mx_avoids`), preserves any fixed cells outside its footprint (`mx_frame`), and leaves
the interleaved accumulator and clean carries intact when it reads the operand rail (`retained_frame`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareReadoutFrame

open FormalRV.Framework FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open HoareReadoutContracts HoareAddNoCarry

/-- The readout touches only its measured data wires and physical records. -/
theorem mx_avoids {dim : Nat} (w base stride cb W : Nat)
    (h : ∀ k < W, w ≠ base + stride * k ∧ w ≠ cb + k) :
    ComAvoids w (mxChain dim base stride cb W) := by
  induction W with
  | zero => exact .cskip
  | succ W ih =>
    have hk := h W (Nat.lt_succ_self W)
    exact .useq (ih (fun k hk => h k (Nat.lt_succ_of_lt hk)))
      (.useq (.embedU _ hk.1)
        (.useq (ComAvoids.writeCell w _ _ hk.1 hk.2)
          (ComAvoids.writeCell w _ _ hk.2 hk.1)))

/-- Preserve any fixed cells outside the actual readout footprint. -/
theorem mx_frame {dim : Nat} (base stride cb W : Nat) (L : List (Nat × Bool))
    (h : ∀ p ∈ L, ∀ k < W, p.1 ≠ base + stride * k ∧ p.1 ≠ cb + k) :
    Triple (satCells dim L) (mxChain dim base stride cb W) (satCells dim L) :=
  satCells_frame_of_avoids L (fun p hp => mx_avoids p.1 base stride cb W (h p hp))

def retainedCells (off n b : Nat) : List (Nat × Bool) :=
  (rail n 1 b ++ rail n 2 0).map (fun p => (off + p.1, p.2))

theorem data_partition (off n a b : Nat) :
    dataCellsAt off n a b =
      (List.range n).map (fun k => (off + 3 * k, a.testBit k)) ++ retainedCells off n b := by
  simp [dataCellsAt, HoareAddNoCarry.dataCells, retainedCells, rail, List.map_append,
    List.append_assoc, List.map_map]

/-- The interleaved accumulator and clean carries survive X-readout of the operand rail. -/
theorem retained_frame (dim off n cb b : Nat) (hcb : off + 3 * n ≤ cb) :
    Triple (satCells dim (retainedCells off n b)) (mxChain dim off 3 cb n)
      (satCells dim (retainedCells off n b)) := by
  apply mx_frame
  intro p hp k hk
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  rcases List.mem_append.mp hq with hq | hq <;>
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq <;>
    rw [List.mem_range] at hi <;> dsimp <;> constructor <;> omega

#verify_clean mx_avoids
#verify_clean mx_frame
#verify_clean data_partition
#verify_clean retained_frame

end FormalRV.Audit.Gidney2025.HoareReadoutFrame
