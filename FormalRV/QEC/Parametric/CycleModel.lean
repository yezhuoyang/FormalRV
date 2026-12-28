import FormalRV.QEC.Parametric.PhysicalResource
import FormalRV.Verifier.ProofGate

/-!
# Cycle model: patch qubits, whole-board extraction and factory bandwidth

This module charges every logical cycle to the whole board. It fixes one per-patch qubit figure, the
`2(d+1)²` footprint `patchQubits`, and proves that it exceeds the `d²` data qubits plus the `d² − 1`
syndrome ancillas (`patchQubits_covers_data_and_ancilla`, `patchQubits_exceeds_data_only`). Every
live patch is syndrome-extracted for `d` rounds each cycle (`totalBoardChecks`), and
`surgery_only_undercounts` and `idling_costs` show that charging extraction only to the patches in a
merge undercounts; `boardOps` derives the physical operations from that check count. `MagicFits`
makes the T factory's finite bandwidth bind (`bandwidth_rejects_excess`,
`bandwidth_accepts_feasible`), `factory_enlarges_device` adds the factory to the device, and the
figures are evaluated at d = 25 on GE2021's layout of 6200 patches (`d25_board`,
`d25_board_checks_per_round`).
-/

namespace FormalRV.QEC.Parametric.CycleModel

open FormalRV.QEC.Parametric
open FormalRV.QEC.Parametric.ResourceLayers

/-! ## §1. One qubit model — data and syndrome ancillas. -/

/-- Data qubits of a distance-`d` rotated patch. -/
def dataQubits (d : Nat) : Nat := d * d

/-- Syndrome ancillas of a distance-`d` rotated patch: one per stabilizer, `d² − 1` of them. -/
def ancillaQubits (d : Nat) : Nat := d * d - 1

/-- **The patch footprint**, `2(d+1)²` — GE2021's tile (RSA2048.lean:62).  This is now the only
per-patch qubit figure; `PhysicalResource.physQubits`'s `d²` was data-only and is superseded. -/
def patchQubits (d : Nat) : Nat := 2 * (d + 1) * (d + 1)

/-- **The footprint covers data *AND* ancillas.**  This is the theorem the earlier model was
missing: `2(d+1)²` is not an arbitrary constant, it strictly exceeds the data qubits plus the
syndrome ancillas, with the surplus being the boundary. -/
theorem patchQubits_covers_data_and_ancilla (d : Nat) :
    dataQubits d + ancillaQubits d < patchQubits d := by
  unfold dataQubits ancillaQubits patchQubits
  have hring : 2 * (d + 1) * (d + 1) = 2 * (d * d) + 4 * d + 2 := by ring
  rw [hring]
  omega

/-- **And it strictly exceeds data alone** — quantifying the earlier under-count: the old `d²`
model missed at least the ancillas. -/
theorem patchQubits_exceeds_data_only (d : Nat) : dataQubits d < patchQubits d := by
  unfold dataQubits patchQubits
  have hring : 2 * (d + 1) * (d + 1) = 2 * (d * d) + 4 * d + 2 := by ring
  rw [hring]
  omega

/-- Total board qubits: every patch pays the full footprint. -/
def boardQubits (patches d : Nat) : Nat := patches * patchQubits d

/-! ## §2. Idle extraction — the whole board, every cycle. -/

/-- Stabilizer checks measured per round across the whole board: every live patch, not just the
ones in the current merge. -/
def boardChecksPerRound (patches d : Nat) : Nat := patches * ancillaQubits d

/-- A logical cycle is `d` rounds of syndrome extraction. -/
def roundsPerCycle (d : Nat) : Nat := d

/-- **Total checks over the computation.**  `cycles × d rounds × whole-board checks`.  This is
the corrected figure: idle patches are error-corrected too. -/
def totalBoardChecks (patches d cycles : Nat) : Nat :=
  cycles * roundsPerCycle d * boardChecksPerRound patches d

/-- The old model, kept only to state the correction: it charged extraction on the `k` patches
participating in the merge, and nothing for the rest of the board. -/
def surgeryOnlyChecks (participating d cycles : Nat) : Nat :=
  cycles * roundsPerCycle d * (participating * ancillaQubits d)

/-- **The under-count was real, and this is its size.**  Whenever the board has more patches
than the merge touches, the surgery-only model charges strictly less.  At GE2021 scale the merge
touches a handful of patches and the board has thousands, so the old figure was low by orders of
magnitude. -/
theorem surgery_only_undercounts (patches participating d cycles : Nat)
    (hp : participating < patches) (hd : 2 ≤ d) (hc : 0 < cycles) :
    surgeryOnlyChecks participating d cycles < totalBoardChecks patches d cycles := by
  unfold surgeryOnlyChecks totalBoardChecks boardChecksPerRound roundsPerCycle ancillaQubits
  have h4 : 4 ≤ d * d := Nat.mul_le_mul hd hd
  have hanc : 0 < d * d - 1 := by omega
  have hcd : 0 < cycles * d := Nat.mul_pos hc (by omega)
  have hin : participating * (d * d - 1) < patches * (d * d - 1) :=
    Nat.mul_lt_mul_of_pos_right hp hanc
  exact Nat.mul_lt_mul_of_pos_left hin hcd

/-- **The board cost is nonzero even with no surgery running.**  Time passing costs syndrome
extraction — the fact the old model denied. -/
theorem idling_costs (patches d cycles : Nat) (hp : 0 < patches) (hd : 2 ≤ d) (hc : 0 < cycles) :
    0 < totalBoardChecks patches d cycles := by
  unfold totalBoardChecks boardChecksPerRound roundsPerCycle ancillaQubits
  have h4 : 4 ≤ d * d := Nat.mul_le_mul hd hd
  have hanc : 0 < d * d - 1 := by omega
  have h1 : 0 < cycles * d := Nat.mul_pos hc (by omega)
  exact Nat.mul_pos h1 (Nat.mul_pos hp hanc)

/-! ## §3. Physical operations from the corrected check count.

Each check per round is `1 prep + w cx + 1 meas` (`CheckBlock.ops`, PhysCircuit.lean:252-259). -/

/-- Physical operations over the whole computation, board-wide. -/
def boardOps (patches d cycles w : Nat) : PhysRes :=
  let c := totalBoardChecks patches d cycles
  ⟨c, c * w, c⟩

theorem boardOps_prep_eq_meas (patches d cycles w : Nat) :
    (boardOps patches d cycles w).preps = (boardOps patches d cycles w).measGates := rfl

theorem boardOps_cx_derived (patches d cycles w : Nat) :
    (boardOps patches d cycles w).cxs = (boardOps patches d cycles w).preps * w := rfl

/-! ## §4. The T factory now binds.

`magicSupplyUs F n = ⌈n/count⌉ · periodUs` was defined but never applied.  Here the program's own
magic demand is fed to it, and the result must fit the wallclock. -/

/-- **The magic-supply constraint.**  The factory bank must deliver the program's magic demand
inside the budget.  This is the predicate that was missing. -/
def MagicFits (F : TFactorySpec) (demand budgetUs : Nat) : Prop :=
  magicSupplyUs F demand ≤ budgetUs

/-- **The bandwidth binds.**  A demand exceeding what the bank can deliver in the budget is
rejected.  Concretely: one factory with a 12 000 µs period cannot deliver 3 states in 24 000 µs. -/
theorem bandwidth_rejects_excess :
    ¬ MagicFits ⟨"one factory", 2565, 12000, 1⟩ 3 24000 := by
  unfold MagicFits magicSupplyUs
  norm_num

/-- ...and accepts a demand it can meet, so the predicate is not vacuously false either. -/
theorem bandwidth_accepts_feasible :
    MagicFits ⟨"one factory", 2565, 12000, 1⟩ 2 24000 := by
  unfold MagicFits magicSupplyUs
  norm_num

/-- **The full device budget**: board (data + ancillas) plus the factory bank. -/
def deviceQubits (F : TFactorySpec) (patches d : Nat) : Nat :=
  boardQubits patches d + factoryQubits F

/-- The factory bank strictly increases the device budget whenever it is real. -/
theorem factory_enlarges_device (F : TFactorySpec) (patches d : Nat) (hF : TFactorySpecOK F) :
    boardQubits patches d < deviceQubits F patches d := by
  unfold deviceQubits factoryQubits
  have h : 0 < F.count * F.qubitsPerFactory :=
    Nat.mul_pos hF.count_pos hF.qubits_pos
  omega

/-! ## §5. The corrected figures at d = 25, ge2021's layout. -/

/-- Patch footprint at d = 25: **1352** physical qubits — data (625) + ancillas (624) + boundary. -/
theorem d25_patch : patchQubits 25 = 1352 := by decide

theorem d25_data_and_ancilla : dataQubits 25 = 625 ∧ ancillaQubits 25 = 624 := by
  refine ⟨rfl, rfl⟩

/-- Board qubits at GE2021's 6200 patches, d = 25: **8 382 400**. -/
theorem d25_board : boardQubits 6200 25 = 8_382_400 := by decide

/-- **Whole-board checks per round at d = 25**: 6200 × 624 = **3 868 800** — and this now runs
every round of the computation, not only during surgeries. -/
theorem d25_board_checks_per_round : boardChecksPerRound 6200 25 = 3_868_800 := by decide

/-! ## §6. The gate. -/

#verify_clean patchQubits_covers_data_and_ancilla
#verify_clean patchQubits_exceeds_data_only
#verify_clean surgery_only_undercounts
#verify_clean idling_costs
#verify_clean boardOps_prep_eq_meas
#verify_clean boardOps_cx_derived
#verify_clean bandwidth_rejects_excess
#verify_clean bandwidth_accepts_feasible
#verify_clean factory_enlarges_device
#verify_clean d25_patch
#verify_clean d25_data_and_ancilla
#verify_clean d25_board
#verify_clean d25_board_checks_per_round

end FormalRV.QEC.Parametric.CycleModel
