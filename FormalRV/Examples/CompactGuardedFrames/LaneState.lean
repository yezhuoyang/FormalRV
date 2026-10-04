import FormalRV.Examples.CompactGuardedFrames.CellResources
import FormalRV.QParamSpecSys.Closed.ClosedExecutionFamilies

/-! Each data lane reuses the same local guarded-cell contract for every loop count.
Fresh records retain their actual timestamps; released ancillas do not erase the peak history.
This is a component of caller admission. Combining the two lanes must additionally establish
the emitted interleaving and its opaque call-memory reservation on the selected machine.
-/
namespace FormalRV.Examples.CompactGuardedFrames.LaneState
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open CellResources ClosedExecutionEpoch ClosedExecutionFamilies
open SourceSSA (Variant period)
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def saved (n q i : Nat) (chosen : Bool) : ExecutionComposition.Certificate timing env
    (ops q (2 * i + q) 0 chosen) (Lifetimes.initial [(.data, q)]) (Protocol.initial []) 2 :=
  (implementation n q (2 * i + q) 0 chosen).body.execution

theorem returned (variant : Variant) (n q i : Nat) (chosen : Bool) :
    Boundary [(.data, q)] (period variant) 2 (saved n q i chosen).memoryAfter
      (saved n q i chosen).protocolAfter := by
  have duration : 3500 ≤ period variant := by cases variant <;> decide +kernel
  refine ⟨rfl, ?_, ?_, ?_, (saved n q i chosen).peakBound, ?_, rfl⟩
  · intro lease member
    obtain rfl := List.mem_singleton.mp member
    change 0 + 300 ≤ period variant
    omega
  · change tick 0 chosen ≤ period variant
    cases chosen <;> simp [tick] <;> omega
  · change 1 ≤ if chosen then 2 else 1
    cases chosen <;> decide +kernel
  · change tick 0 chosen ≤ period variant
    cases chosen <;> simp [tick] <;> omega

def owned (q i : Nat) (key : Protocol.RecordKey) : Prop :=
  key.1 = .c ∧ key.2 < 2 * i + q

theorem history_retained (q i : Nat) (key : Protocol.RecordKey) (before : owned q i key) :
    owned q (i + 1) key := ⟨before.1, by have earlier := before.2; omega⟩

theorem history_produced (n q i : Nat) (chosen : Bool) :
    History (owned q (i + 1)) (saved n q i chosen).protocolAfter := by
  intro r member
  obtain rfl := List.mem_singleton.mp member
  exact ⟨rfl, by dsimp [record]; omega⟩

theorem history_fresh (q i : Nat) (chosen : Bool) (op : SysOp)
    (member : op ∈ ops q (2 * i + q) 0 chosen) (key : Protocol.RecordKey)
    (past : owned q i key) : key ∉ ProtocolFraming.traffic env op := by
  intro touched
  have equal := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp (traffic_local q (2 * i + q) 0 chosen) op member) key touched)
  have bound := past.2
  rw [equal] at bound
  exact Nat.lt_irrefl _ bound

def scheduled (variant : Variant) (q start count : Nat) (choices : Nat → Bool) : List SysOp :=
  (List.range count).flatMap (fun i ↦ ops q (2 * i + q) (start + i * period variant) (choices i))

theorem initially_ready (q start : Nat) :
    Boundary [(.data, q)] start 2 (Lifetimes.initial [(.data, q)]) (Protocol.initial []) := by
  refine ⟨rfl, ?_, Nat.zero_le _, by simp [Lifetimes.initial], by simp [Lifetimes.initial],
    Nat.zero_le _, rfl⟩
  intro lease member
  obtain rfl := List.mem_singleton.mp member
  exact Nat.zero_le _

theorem every_count (variant : Variant) (n q start : Nat) (choices : Nat → Bool) :
    ∃ checked : ExecutionComposition.Certificate timing env (scheduled variant q start n choices)
        (Lifetimes.initial [(.data, q)]) (Protocol.initial []) 2,
      Boundary [(.data, q)] (start + n * period variant) 2 checked.memoryAfter
        checked.protocolAfter ∧ History (owned q n) checked.protocolAfter := by
  have family := ClosedExecutionFamilies.iterations (fun i ↦ start + i * period variant)
    (fun _ _ h ↦ Nat.add_le_add_left (Nat.mul_le_mul_right _ h) start)
    (fun i ↦ ops q (2 * i + q) 0 (choices i)) (fun i ↦ saved n q i (choices i))
    (fun i ↦ by
      simpa only [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, Nat.add_sub_cancel_left]
        using returned variant n q i (choices i))
    (fun i ↦ by cases choices i <;> simp [ops]) (owned q) (history_retained q)
    (fun i ↦ history_produced n q i (choices i))
    (fun i ↦ history_fresh q i (choices i))
    (Lifetimes.initial [(.data, q)]) (Protocol.initial [])
    (by simpa only [Nat.zero_mul, Nat.add_zero] using initially_ready q start)
    (by intro r member; cases member) n
  have image : (fun i ↦ (ops q (2 * i + q) 0 (choices i)).map
      (ClockTranslation.operation env (start + i * period variant))) =
      (fun i ↦ ops q (2 * i + q) (start + i * period variant) (choices i)) := by
    funext i
    exact (CellResources.shifted_ops q (2 * i + q) (start + i * period variant) (choices i)).symm
  rw [image] at family
  exact family

#verify_clean returned
#verify_clean history_retained
#verify_clean history_produced
#verify_clean history_fresh
#verify_clean initially_ready
#verify_clean every_count
end FormalRV.Examples.CompactGuardedFrames.LaneState
