import FormalRV.QParamSpecSys.Machine.DecodeBatching

/-! Timing of compiler-owned maintenance batches. Each batch extracts complete source rounds
and then decodes their exact record slice before the next batch starts. The extraction period
is supplied by the actual local circuit schedule, never a primitive machine cycle parameter.
The delay theorem bounds age independently of the total number of iterations. Code correctness,
local circuit timing and whole-machine admission remain contracts on the same emitted body. -/
namespace FormalRV.QParamSpecSys.StreamingDecode
open DecodeBatching
set_option autoImplicit false

def batchStart (capacity period latency index : Nat) : Nat :=
  index * (capacity * period + latency)

def roundStart (capacity period latency round : Nat) : Nat :=
  batchStart capacity period latency (round / capacity) + (round % capacity) * period

def decodeStart (rounds capacity period latency index : Nat) : Nat :=
  batchStart capacity period latency index + size rounds capacity index * period

def decodeFinish (rounds capacity period latency index : Nat) : Nat :=
  decodeStart rounds capacity period latency index + latency

def completion (rounds capacity period latency : Nat) : Nat :=
  rounds * period + jobs rounds capacity * latency

theorem round_clock (capacity period latency round : Nat) :
    roundStart capacity period latency round =
      round * period + (round / capacity) * latency := by
  have decomposed := Nat.mod_add_div round capacity
  unfold roundStart batchStart
  nlinarith

theorem decode_clock (rounds capacity period latency index : Nat) :
    decodeFinish rounds capacity period latency index =
      (index * capacity + size rounds capacity index) * period + (index + 1) * latency := by
  unfold decodeFinish decodeStart batchStart
  ring

/-- All measurements in this round finish before its decoder can start, provided the local
round implementation proves that its operations finish within the supplied period. -/
theorem after_round (rounds capacity period latency round : Nat) (positive : 0 < capacity)
    (present : round < rounds) :
    roundStart capacity period latency round + period ≤
      decodeStart rounds capacity period latency (round / capacity) := by
  have contains := (member_iff rounds capacity (round / capacity) round positive).mpr
    ⟨present, rfl⟩
  have bound := Nat.mul_le_mul_right period (show round + 1 ≤
    round / capacity * capacity + size rounds capacity (round / capacity) by omega)
  rw [round_clock]
  unfold decodeStart batchStart
  nlinarith

/-- A record ready anywhere inside its local round has a batch decoder deadline independent
of the total iteration count. This includes the final incomplete batch and zero-length periods. -/
theorem response_bound (rounds capacity period latency round ready : Nat)
    (positive : 0 < capacity) (present : round < rounds)
    (begun : roundStart capacity period latency round ≤ ready)
    (finished : ready ≤ roundStart capacity period latency round + period) :
    ready ≤ decodeStart rounds capacity period latency (round / capacity) ∧
      decodeFinish rounds capacity period latency (round / capacity) - ready ≤
        capacity * period + latency := by
  have readyBefore := finished.trans (after_round rounds capacity period latency round
    positive present)
  have sizeBound := Nat.mul_le_mul_right period
    (Nat.min_le_left capacity (rounds - round / capacity * capacity))
  change size rounds capacity (round / capacity) * period ≤ capacity * period at sizeBound
  unfold roundStart at begun
  unfold decodeFinish decodeStart
  constructor
  · exact readyBefore
  · omega

/-- Consecutive batch reservations never share a decoder, even for the partial last batch. -/
theorem before_next (rounds capacity period latency index : Nat) :
    decodeFinish rounds capacity period latency index ≤
      batchStart capacity period latency (index + 1) := by
  have bound := Nat.mul_le_mul_right period
    (Nat.min_le_left capacity (rounds - index * capacity))
  change size rounds capacity index * period ≤ capacity * period at bound
  unfold decodeFinish decodeStart batchStart
  nlinarith

theorem bounded_completion (rounds capacity period latency index : Nat)
    (positive : 0 < capacity) (present : index < jobs rounds capacity) :
    decodeFinish rounds capacity period latency index ≤
      completion rounds capacity period latency := by
  have nonzero := positive_size positive present
  have remaining := Nat.min_le_right capacity (rounds - index * capacity)
  have first : index * capacity < rounds := by unfold size at nonzero; omega
  have lastRound : index * capacity + size rounds capacity index ≤ rounds := by
    unfold size
    omega
  have extraction := Nat.mul_le_mul_right period lastRound
  have decoding := Nat.mul_le_mul_right latency (show index + 1 ≤ jobs rounds capacity by omega)
  rw [decode_clock]
  exact Nat.add_le_add extraction decoding

theorem last_size (rounds capacity : Nat) (positive : 0 < capacity)
    (nonempty : 0 < rounds) :
    (jobs rounds capacity - 1) * capacity +
      size rounds capacity (jobs rounds capacity - 1) = rounds := by
  have contains := (member_iff rounds capacity ((rounds - 1) / capacity)
    (rounds - 1) positive).mpr ⟨by omega, rfl⟩
  have first := Nat.div_mul_le_self (rounds - 1) capacity
  have remaining := Nat.min_le_right capacity
    (rounds - (rounds - 1) / capacity * capacity)
  simp only [jobs, if_neg (show rounds ≠ 0 by omega), Nat.add_sub_cancel_left]
  unfold size at *
  omega

/-- Streaming changes decoder placement while preserving the sequential schedule's exact
completion formula. It does not claim that this concrete upper schedule is optimal. -/
theorem last_completion (rounds capacity period latency : Nat) (positive : 0 < capacity)
    (nonempty : 0 < rounds) :
    decodeFinish rounds capacity period latency (jobs rounds capacity - 1) =
      completion rounds capacity period latency := by
  have count : 0 < jobs rounds capacity := by
    simp [jobs, show rounds ≠ 0 by omega]
  rw [decode_clock, last_size rounds capacity positive nonempty]
  unfold completion
  congr 1
  congr 1
  omega

theorem no_rounds (capacity period latency : Nat) : completion 0 capacity period latency = 0 := by
  simp [completion, jobs]

/-- The next round starts within one extraction period plus one decoder latency. This derives
a cadence from the actual schedule, rather than assuming an external fixed QEC cycle. -/
theorem consecutive_rounds (capacity period latency round : Nat) (positive : 0 < capacity) :
    roundStart capacity period latency round + period ≤
        roundStart capacity period latency (round + 1) ∧
      roundStart capacity period latency (round + 1) ≤
        roundStart capacity period latency round + period + latency := by
  have low := Nat.div_le_div_right (show round ≤ round + 1 by omega) (c := capacity)
  have high := Nat.div_le_div_right (show round + 1 ≤ round + capacity by omega) (c := capacity)
  rw [Nat.add_div_right round positive] at high
  have lowTime := Nat.mul_le_mul_right latency low
  have highTime := Nat.mul_le_mul_right latency high
  rw [round_clock, round_clock]
  constructor <;> nlinarith

#verify_clean round_clock
#verify_clean decode_clock
#verify_clean after_round
#verify_clean response_bound
#verify_clean before_next
#verify_clean bounded_completion
#verify_clean last_size
#verify_clean last_completion
#verify_clean no_rounds
#verify_clean consecutive_rounds
end FormalRV.QParamSpecSys.StreamingDecode
