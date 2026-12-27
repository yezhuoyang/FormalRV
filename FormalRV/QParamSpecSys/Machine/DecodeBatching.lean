import FormalRV.QParamSpecSys.Machine.MachineContract

/-!
# Complete-round decoder batching

This module covers complete-round decoder batching under the canonical integer bandwidth reservation. The
batch `limit`, the number of `jobs` and each batch `size` are symbolic (`emitted_size`, `emitted_jobs`),
and `rate_fits`, `rate_work`, `maximal`, `batch_fits` and `zero_capacity_refuses` relate them to the
bandwidth. Membership identifies one unique batch for every source round (`member_iff`, `unique_batch`,
`unique_record_batch`); the compiler's bounded integer implementation separately refuses arithmetic
overflow.
-/
namespace FormalRV.QParamSpecSys.DecodeBatching

set_option autoImplicit false

def limit (bandwidth latency checks : Nat) : Nat := (bandwidth * latency / 1000) / checks

def jobs (rounds capacity : Nat) : Nat :=
  if rounds = 0 then 0 else 1 + (rounds - 1) / capacity

def size (rounds capacity index : Nat) : Nat := min capacity (rounds - index * capacity)

/-- The subtraction-only expression emitted by the compiler is the bounded batch size. -/
theorem emitted_size (rounds capacity index : Nat) :
    capacity - (capacity - (rounds - index * capacity)) = size rounds capacity index := by
  unfold size
  omega

/-- The emitted presence flag suppresses the decoder loop when there are no rounds. -/
theorem emitted_jobs (rounds capacity : Nat) :
    1 - (1 - rounds) + (rounds - 1) / capacity = jobs rounds capacity := by
  by_cases empty : rounds = 0
  · simp [empty, jobs]
  · simp only [jobs, ite_eq_right empty]
    omega

theorem rate_fits {units latency bandwidth : Nat} (positive : 0 < latency)
    (work : units * 1000 ≤ bandwidth * latency) :
    MachineContract.ratePerUs units latency ≤ bandwidth := by
  unfold MachineContract.ratePerUs
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul positive).mpr
  rw [Nat.succ_mul]
  omega

/-- Admission at an integer bits/us reservation implies the corresponding work bound. -/
theorem rate_work {units latency bandwidth : Nat} (positive : 0 < latency)
    (accepted : MachineContract.ratePerUs units latency ≤ bandwidth) :
    units * 1000 ≤ bandwidth * latency := by
  unfold MachineContract.ratePerUs at accepted
  have upper := (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_of_le accepted)
  rw [Nat.succ_mul] at upper
  omega

/-- The selected capacity is maximal among complete-round jobs at the fixed decoder latency. -/
theorem maximal {rounds bandwidth latency checks : Nat} (positive : 0 < latency)
    (hasChecks : 0 < checks)
    (accepted : MachineContract.ratePerUs (rounds * checks) latency ≤ bandwidth) :
    rounds ≤ limit bandwidth latency checks := by
  unfold limit
  apply (Nat.le_div_iff_mul_le hasChecks).mpr
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 1000)).mpr
  exact rate_work positive accepted

/-- A zero computed capacity justifies refusing any nonempty complete-round job. -/
theorem zero_capacity_refuses {rounds bandwidth latency checks : Nat}
    (positive : 0 < latency) (hasChecks : 0 < checks) (nonempty : 0 < rounds)
    (empty : limit bandwidth latency checks = 0) :
    ¬ MachineContract.ratePerUs (rounds * checks) latency ≤ bandwidth := by
  intro accepted
  have bound := maximal positive hasChecks accepted
  omega

theorem batch_fits (rounds bandwidth latency checks index : Nat) (positive : 0 < latency) :
    MachineContract.ratePerUs
      (size rounds (limit bandwidth latency checks) index * checks) latency ≤ bandwidth := by
  apply rate_fits positive
  have first := Nat.mul_le_mul_right checks
    (Nat.min_le_left (limit bandwidth latency checks)
      (rounds - index * limit bandwidth latency checks))
  have second := Nat.div_mul_le_self (bandwidth * latency / 1000) checks
  have third := Nat.div_mul_le_self (bandwidth * latency) 1000
  exact (Nat.mul_le_mul_right 1000 (first.trans second)).trans third

theorem member_iff (rounds capacity index round : Nat) (positive : 0 < capacity) :
    (index < jobs rounds capacity ∧ index * capacity ≤ round ∧
      round < index * capacity + size rounds capacity index) ↔
    round < rounds ∧ round / capacity = index := by
  constructor
  · rintro ⟨_, lower, upper⟩
    have small := Nat.min_le_left capacity (rounds - index * capacity)
    have remaining := Nat.min_le_right capacity (rounds - index * capacity)
    have lo : index ≤ round / capacity := (Nat.le_div_iff_mul_le positive).mpr lower
    have hi : round / capacity < index + 1 := (Nat.div_lt_iff_lt_mul positive).mpr (by
      rw [Nat.add_mul, Nat.one_mul]
      dsimp only [size] at upper
      omega)
    dsimp only [size] at upper
    omega
  · rintro ⟨bound, rfl⟩
    have lower := Nat.div_mul_le_self round capacity
    have upper : round < round / capacity * capacity + capacity := by
      have remainder := Nat.mod_lt round positive
      have decomposition := Nat.mod_add_div round capacity
      rw [Nat.mul_comm capacity (round / capacity)] at decomposition
      omega
    have count := Nat.div_le_div_right (show round ≤ rounds - 1 by omega) (c := capacity)
    simp only [jobs, ite_eq_right (show rounds ≠ 0 by omega), size]
    omega

theorem positive_size {rounds capacity index : Nat} (positive : 0 < capacity)
    (present : index < jobs rounds capacity) : 0 < size rounds capacity index := by
  have nonzero : rounds ≠ 0 := by intro empty; simp [jobs, empty] at present
  simp only [jobs, ite_eq_right nonzero] at present
  have before : index * capacity ≤ rounds - 1 :=
    (Nat.le_div_iff_mul_le positive).mp (by omega)
  unfold size
  omega

theorem unique_batch (rounds capacity round : Nat) (positive : 0 < capacity)
    (present : round < rounds) : ∃! index,
    index < jobs rounds capacity ∧ index * capacity ≤ round ∧
      round < index * capacity + size rounds capacity index := by
  refine ⟨round / capacity, (member_iff _ _ _ _ positive).mpr ⟨present, rfl⟩, ?_⟩
  intro index contains
  exact ((member_iff _ _ _ _ positive).mp contains).2.symm

/-- Every syndrome record is covered once, even when the last batch is incomplete. -/
theorem unique_record_batch (rounds capacity checks record : Nat)
    (positive : 0 < capacity) (hasChecks : 0 < checks) (present : record < rounds * checks) :
    ∃! index, index < jobs rounds capacity ∧ index * capacity * checks ≤ record ∧
      record < (index * capacity + size rounds capacity index) * checks := by
  have inRound : record / checks < rounds := (Nat.div_lt_iff_lt_mul hasChecks).mpr present
  obtain ⟨index, ⟨valid, lower, upper⟩, unique⟩ :=
    unique_batch rounds capacity (record / checks) positive inRound
  refine ⟨index, ⟨valid, (Nat.le_div_iff_mul_le hasChecks).mp lower,
    (Nat.div_lt_iff_lt_mul hasChecks).mp upper⟩, ?_⟩
  intro other contains
  exact unique other ⟨contains.1, (Nat.le_div_iff_mul_le hasChecks).mpr contains.2.1,
    (Nat.div_lt_iff_lt_mul hasChecks).mpr contains.2.2⟩

#verify_clean rate_fits
#verify_clean rate_work
#verify_clean maximal
#verify_clean zero_capacity_refuses
#verify_clean emitted_size
#verify_clean emitted_jobs
#verify_clean batch_fits
#verify_clean member_iff
#verify_clean positive_size
#verify_clean unique_batch
#verify_clean unique_record_batch

end FormalRV.QParamSpecSys.DecodeBatching
