import FormalRV.QParamSpecSys.Machine.DecodeBatching

/-!
# Parametric decoder input transfer time

This module derives the transfer time of unbounded parametric decoder input from the classical
bandwidth: `transfer` and `finish`, with `transfer_le_iff`, `covered`, `reservation_fits`,
`every_transfer_lower` and `every_sequential_job_lower`. `ge2021` and `ge2021_fixed_window` evaluate one
parameter set. This arithmetic supports a transfer-then-compute implementation; it does not change the
fixed-duration decoder opcode or certify a paper program.
-/
namespace FormalRV.QParamSpecSys.DecoderInputTime
set_option autoImplicit false

def transfer (bits bandwidth : Nat) : Nat := (bits * 1000 + bandwidth - 1) / bandwidth

def finish (bits bandwidth latency : Nat) : Nat := transfer bits bandwidth + latency

/-- Exact integral nanoseconds needed for the payload at a positive bits/us capacity. -/
theorem transfer_le_iff (bits bandwidth duration : Nat) (positive : 0 < bandwidth) :
    transfer bits bandwidth ≤ duration ↔ bits * 1000 ≤ bandwidth * duration := by
  unfold transfer
  rw [Nat.le_iff_lt_add_one, Nat.div_lt_iff_lt_mul positive]
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm duration bandwidth]
  omega

theorem covered (bits bandwidth : Nat) (positive : 0 < bandwidth) :
    bits * 1000 ≤ bandwidth * transfer bits bandwidth :=
  (transfer_le_iff bits bandwidth _ positive).mp (Nat.le_refl _)

theorem positive_transfer {bits bandwidth : Nat} (payload : 0 < bits)
    (positive : 0 < bandwidth) : 0 < transfer bits bandwidth := by
  have work := covered bits bandwidth positive
  by_contra empty
  have zero : transfer bits bandwidth = 0 := by omega
  rw [zero, Nat.mul_zero] at work
  omega

/-- The same rounded interval reservation used by the VM fits the authored bandwidth. -/
theorem reservation_fits {bits bandwidth : Nat} (payload : 0 < bits)
    (positive : 0 < bandwidth) :
    MachineContract.ratePerUs bits (transfer bits bandwidth) ≤ bandwidth :=
  DecodeBatching.rate_fits (positive_transfer payload positive) (covered bits bandwidth positive)

/-- Every admitted input-transfer interval is at least this long, regardless of its start. -/
theorem every_transfer_lower {bits bandwidth duration : Nat} (positive : 0 < bandwidth)
    (time : 0 < duration) (accepted : MachineContract.ratePerUs bits duration ≤ bandwidth) :
    transfer bits bandwidth ≤ duration :=
  (transfer_le_iff bits bandwidth duration positive).mpr (DecodeBatching.rate_work time accepted)

/-- A sequential compute phase adds the declared decoder latency after input transfer. -/
theorem every_sequential_job_lower {bits bandwidth latency start ready done : Nat}
    (positive : 0 < bandwidth) (transferTime : 0 < ready - start)
    (admitted : MachineContract.ratePerUs bits (ready - start) ≤ bandwidth)
    (compute : ready + latency ≤ done) : finish bits bandwidth latency ≤ done := by
  have first := every_transfer_lower positive transferTime admitted
  unfold finish
  omega

theorem ge2021 : transfer 19656 192 = 102375 ∧ finish 19656 192 12000 = 114375 := by
  decide +kernel

theorem ge2021_fixed_window : MachineContract.ratePerUs 19656 12000 = 1638 ∧
    ¬ MachineContract.ratePerUs 19656 12000 ≤ 192 := by decide +kernel

/-- There is no finite input-size ceiling in this construction. -/
theorem arbitrary_input (bits : Nat) : bits * 1000 ≤ 192 * transfer bits 192 :=
  covered bits 192 (by decide)

#verify_clean transfer_le_iff
#verify_clean covered
#verify_clean positive_transfer
#verify_clean reservation_fits
#verify_clean every_transfer_lower
#verify_clean every_sequential_job_lower
#verify_clean ge2021
#verify_clean ge2021_fixed_window
#verify_clean arbitrary_input
end FormalRV.QParamSpecSys.DecoderInputTime
