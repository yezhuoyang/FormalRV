import FormalRV.Examples.CompactGuardedFrames.SerialCell
import FormalRV.Examples.CompactGuardedFrames.SourceChoices

/-! Serial calls reuse one private physical slot while preserving both borrowed data qubits
and every historical record. Each call enters through its saved local contract. The source
pairing is an exact list equality; neither the caller interpreter nor its guard choices are run.
-/
namespace FormalRV.Examples.CompactGuardedFrames.SerialState
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open CellResources ClosedExecutionEpoch ClosedExecutionFamilies
open SourceSSA (Variant period delay)
open SerialCell (inputs port)
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def side (j : Nat) : Bool := decide (j % 2 = 1)
def pick (choices : Nat → Bool × Bool) (j : Nat) : Bool :=
  if side j then (choices (j / 2)).2 else (choices (j / 2)).1

def body (choices : Nat → Bool × Bool) (j : Nat) : List SysOp :=
  ops (port (side j)) j 0 (pick choices j)

def calls (count : Nat) (choices : Nat → Bool × Bool) : List SysOp :=
  (List.range count).flatMap (fun j ↦ ops (port (side j)) j (j * 3500) (pick choices j))

def owned (j : Nat) (key : Protocol.RecordKey) : Prop := key.1 = .c ∧ key.2 < j

theorem history_retained (j : Nat) (key : Protocol.RecordKey) (before : owned j key) :
    owned (j + 1) key := ⟨before.1, by have earlier := before.2; omega⟩

theorem history_produced (n j : Nat) (choices : Nat → Bool × Bool) :
    History (owned (j + 1))
      (SerialCell.saved n (side j) j (pick choices j)).protocolAfter := by
  rw [SerialCell.protocol_after]
  intro r member
  obtain rfl := List.mem_singleton.mp member
  exact ⟨rfl, Nat.lt_succ_self _⟩

theorem history_fresh (choices : Nat → Bool × Bool) (j : Nat) (op : SysOp)
    (member : op ∈ body choices j) (key : Protocol.RecordKey) (past : owned j key) :
    key ∉ ProtocolFraming.traffic env op := by
  intro touched
  have equal := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp (traffic_local (port (side j)) j 0 (pick choices j)) op member)
    key touched)
  have bound := past.2
  rw [equal] at bound
  exact Nat.lt_irrefl _ bound

theorem every_count (n count : Nat) (choices : Nat → Bool × Bool) :
    ∃ checked : ExecutionComposition.Certificate timing env (calls count choices)
        (Lifetimes.initial inputs) (Protocol.initial []) 3,
      Boundary inputs (count * 3500) 3 checked.memoryAfter checked.protocolAfter ∧
        History (owned count) checked.protocolAfter := by
  have family := ClosedExecutionFamilies.iterations (fun j ↦ j * 3500)
    (fun _ _ h ↦ Nat.mul_le_mul_right _ h) (body choices)
    (fun j ↦ SerialCell.saved n (side j) j (pick choices j))
    (fun j ↦ by
      simpa only [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
        using SerialCell.returned n (side j) j (pick choices j))
    (fun j ↦ by cases pick choices j <;> simp [body, ops]) owned history_retained
    (fun j ↦ history_produced n j choices) (history_fresh choices)
    (Lifetimes.initial inputs) (Protocol.initial [])
    (initial_boundary inputs 3 (by decide +kernel))
    (by intro r member; cases member) count
  have image : (fun j ↦ (body choices j).map (ClockTranslation.operation env (j * 3500))) =
      (fun j ↦ ops (port (side j)) j (j * 3500) (pick choices j)) := by
    funext j
    exact (CellResources.shifted_ops (port (side j)) j (j * 3500) (pick choices j)).symm
  rw [image] at family
  exact family

theorem source_order (variant : Variant) (serial : variant ≠ .fast)
    (n : Nat) (choices : Nat → Bool × Bool) :
    calls (2 * n) choices = SourceChoices.raw variant n choices := by
  have p : period variant = 7000 := by cases variant <;> simp_all [period]
  have d : delay variant = 3500 := by cases variant <;> simp_all [delay]
  induction n with
  | zero => rfl
  | succ n ih =>
      have count : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      have even : side (2 * n) = false := by simp [side]
      have odd : side (2 * n + 1) = true := by simp [side]
      have halfEven : 2 * n / 2 = n := by omega
      have halfOdd : (2 * n + 1) / 2 = n := by omega
      unfold calls SourceChoices.raw at ih ⊢
      rw [count, List.range_succ, List.range_succ]
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      rw [ih]
      simp only [SourceChoices.rowOps, p, d, pick, even, odd, port, Bool.false_eq_true,
        ↓reduceIte, halfEven, halfOdd, List.append_assoc,
        show 2 * n * 3500 = n * 7000 by omega,
        show (2 * n + 1) * 3500 = n * 7000 + 3500 by omega]

theorem execution (variant : Variant) (serial : variant ≠ .fast)
    (n : Nat) (choices : Nat → Bool × Bool) :
    ∃ checked : ExecutionComposition.Certificate timing env (SourceChoices.raw variant n choices)
        (Lifetimes.initial (VerifiedResources.dataInputs 2)) (Protocol.initial []) 3,
      VerifiedResources.closed checked.memoryAfter = true ∧
        Protocol.complete checked.protocolAfter = true := by
  have family := every_count n (2 * n) choices
  rw [source_order variant serial n choices] at family
  obtain ⟨checked, returned, _⟩ := family
  refine ⟨checked, ?_, returned.complete⟩
  have keys := congrArg (fun keys ↦ keys.all (fun key ↦ key.1 == .data)) returned.keys
  simpa only [VerifiedResources.closed, List.all_map, Function.comp_def, inputs,
    List.all_cons, List.all_nil, Bool.true_and, beq_self_eq_true] using keys

#verify_clean history_retained
#verify_clean history_produced
#verify_clean history_fresh
#verify_clean every_count
#verify_clean source_order
#verify_clean execution
end FormalRV.Examples.CompactGuardedFrames.SerialState
