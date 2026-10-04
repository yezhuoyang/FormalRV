import FormalRV.QParamSpecSys.Machine.DecodeBatching

/-! Fixed-duration physical preparation batches. The compiler emits the same bounded size
and presence expressions as complete-item decoder batching, with one physical qubit per item.
This proves partition, readiness, and per-request bandwidth; state preparation semantics is
a separate obligation of the caller's QEC code. -/
namespace FormalRV.QParamSpecSys.AncillaPreparation

set_option autoImplicit false
open DecodeBatching

def capacity (bandwidth reset : Nat) : Nat := limit bandwidth reset 1

/-- Every emitted request fits the authored ancilla bandwidth at the unchanged reset latency. -/
theorem request_fits (qubits bandwidth reset index : Nat) (positive : 0 < reset) :
    MachineContract.ratePerUs
      (size qubits (capacity bandwidth reset) index) reset ≤ bandwidth := by
  simpa only [capacity, Nat.mul_one] using batch_fits qubits bandwidth reset 1 index positive

/-- The cap used to split physical allocations is maximal for a single fixed-duration request. -/
theorem request_maximal {qubits bandwidth reset : Nat} (positive : 0 < reset)
    (fits : MachineContract.ratePerUs qubits reset ≤ bandwidth) :
    qubits ≤ capacity bandwidth reset := by
  exact maximal positive (by decide) (by simpa only [Nat.mul_one] using fits)

/-- Every identity in the requested block is prepared by exactly one batch. -/
theorem partition (qubits bandwidth reset qubit : Nat)
    (positive : 0 < capacity bandwidth reset) (member : qubit < qubits) :
    ∃! index, index < jobs qubits (capacity bandwidth reset) ∧
      index * capacity bandwidth reset ≤ qubit ∧
      qubit < index * capacity bandwidth reset + size qubits (capacity bandwidth reset) index :=
  unique_batch qubits (capacity bandwidth reset) qubit positive member

/-- Earlier chunks remain allocated; all batches complete before the next source operation. -/
theorem ready_by_boundary (qubits cap reset start index : Nat)
    (present : index < jobs qubits cap) :
    start + index * reset + reset ≤ start + jobs qubits cap * reset := by
  have bound := Nat.mul_le_mul_right reset (show index + 1 ≤ jobs qubits cap by omega)
  rw [Nat.add_mul, Nat.one_mul] at bound
  omega

/-- Distinct emitted batches reserve disjoint half-open time intervals. -/
theorem sequential_windows (reset start first second : Nat) (order : first < second) :
    start + first * reset + reset ≤ start + second * reset := by
  have bound := Nat.mul_le_mul_right reset (show first + 1 ≤ second by omega)
  rw [Nat.add_mul, Nat.one_mul] at bound
  omega

theorem ge2021_allocation :
    capacity 20 400 = 8 ∧ jobs 729 (capacity 20 400) = 92 ∧
    jobs 729 (capacity 20 400) * 400 = 36800 := by decide +kernel

#verify_clean request_fits
#verify_clean request_maximal
#verify_clean partition
#verify_clean ready_by_boundary
#verify_clean sequential_windows
#verify_clean ge2021_allocation
end FormalRV.QParamSpecSys.AncillaPreparation
