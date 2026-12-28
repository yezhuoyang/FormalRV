import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import FormalRV.Verifier.ProofGate

/-!
# IonQ 2026: logical measurements through cat states

Exact arithmetic on the paper's model of a cat-state logical measurement (arXiv:2609.05625v1,
`sec:ccz-factory`, `sec:reusable-cat-state-factories`, `subsec:footprint`; the model is the Walking
Cat architecture's, arXiv:2604.19481). A measurement through a cat state of weight `w` returns a
flipped bit with probability `pFlip w = 2.1 w p` and no bit with probability `pMiss w = 5 w p`,
independently in each cycle, and stops when one outcome leads by the vote margin `d`
(`vote_margin`). `pVit` is the probability of a wrong result and `tauVit` the mean number of cycles
(`viterbi_error`, `viterbi_duration`). `catPrep`, `single_register_q102`, `two_registers_q66` and
`two_bundles_per_stream` are the preparation time of a cat state and the paper's two propositions
on how many registers and bundles keep one cat state ready in each cycle. The mean duration of
three measurements run together, `5.46218` cycles, is a sum over the stopping-time distribution
that this module does not derive; `FormalRV.Audit.IonQ.Resource.Logical.PaperModel` takes it as
stated. `FormalRV.Targets.IonQ` builds this module.
-/

namespace FormalRV.Audit.IonQ.Resource.Logical

/-! ## The stopping rule -/

/-- Physical error rate of a two-qubit gate, `10⁻⁴`. -/
def pPhys : ℚ := 1 / 10000

/-- Probability that one cat-state measurement of weight `w` returns the wrong bit. -/
def pFlip (w : Nat) : ℚ := 21 / 10 * w * pPhys

/-- Probability that the cat state of one cycle is rejected and no bit is returned. -/
def pMiss (w : Nat) : ℚ := 5 * w * pPhys

/-- Odds of a correct bit against a flipped one. -/
def odds (w : Nat) : ℚ := (1 - pFlip w) / pFlip w

/-- Probability of a wrong result at vote margin `d`. -/
def pVit (w d : Nat) : ℚ := 1 / (1 + odds w ^ d)

/-- Mean number of cycles to reach vote margin `d`. -/
def tauVit (w d : Nat) : ℚ :=
  1 / (1 - pMiss w) * (d / (1 - 2 * pFlip w))
    * ((1 - (1 / odds w) ^ d) / (1 + (1 / odds w) ^ d))

/-- The flip and miss probabilities the paper uses, at weights 16, 19, 30 and 36. -/
theorem flip_and_miss :
    pFlip 16 = 336 / 100000 ∧ pFlip 19 = 399 / 100000 ∧ pFlip 30 = 63 / 10000 ∧
    pFlip 36 = 756 / 100000 ∧ pMiss 16 = 8 / 1000 ∧ pMiss 30 = 15 / 1000 ∧ pMiss 36 =
    18 / 1000 := by
  unfold pFlip pMiss pPhys; norm_num

/-- The vote margin is five: five is the least `d` with `odds^d ≥ (1 - ε)/ε`, at weight 16 for the
targets `10⁻¹¹` and `10⁻¹⁰` and at weights 30 and 36 for `10⁻¹⁰`. This is the paper's
`⌈log((1-ε)/ε) / log((1-f)/f)⌉ = 5` without logarithms. -/
theorem vote_margin :
    odds 16 ^ 4 < (1 - 1 / 10 ^ 10) / (1 / 10 ^ 10) ∧
    (1 - 1 / 10 ^ 11) / (1 / 10 ^ 11) ≤ odds 16 ^ 5 ∧
    odds 30 ^ 4 < (1 - 1 / 10 ^ 10) / (1 / 10 ^ 10) ∧
    (1 - 1 / 10 ^ 10) / (1 / 10 ^ 10) ≤ odds 30 ^ 5 ∧
    odds 36 ^ 4 < (1 - 1 / 10 ^ 10) / (1 / 10 ^ 10) ∧
    (1 - 1 / 10 ^ 10) / (1 / 10 ^ 10) ≤ odds 36 ^ 5 := by
  unfold odds pFlip pPhys; norm_num

/-- The probability of a wrong result at margin five: `4.36 × 10⁻¹³` at weight 16, `1.02 × 10⁻¹¹`
at weight 30 and `2.57 × 10⁻¹¹` at weight 36, each to the paper's three digits. -/
theorem viterbi_error :
    (4355 : ℚ) / 10 ^ 16 < pVit 16 5 ∧ pVit 16 5 < 4365 / 10 ^ 16 ∧
    (1015 : ℚ) / 10 ^ 14 < pVit 30 5 ∧ pVit 30 5 < 1025 / 10 ^ 14 ∧
    (2565 : ℚ) / 10 ^ 14 < pVit 36 5 ∧ pVit 36 5 < 2575 / 10 ^ 14 := by
  unfold pVit odds pFlip pPhys; norm_num

/-- The mean number of cycles at margin five: `5.07` at weight 16 and `5.16982` at weight 36. -/
theorem viterbi_duration :
    (5074 : ℚ) / 1000 < tauVit 16 5 ∧ tauVit 16 5 < 5075 / 1000 ∧
    (516981 : ℚ) / 100000 < tauVit 36 5 ∧ tauVit 36 5 < 516982 / 100000 := by
  unfold tauVit odds pFlip pMiss pPhys; norm_num

/-- A union bound over the three measurements of a `CCZ` injection, `7.70 × 10⁻¹¹`. -/
theorem injection_error :
    (7695 : ℚ) / 10 ^ 14 < 3 * pVit 36 5 ∧ 3 * pVit 36 5 < 7705 / 10 ^ 14 := by
  unfold pVit odds pFlip pPhys; norm_num

/-- Error-detected measurement at effective weight 19 (three rounds): the three bits are all wrong
with probability `6.35 × 10⁻⁸`, and two wrong only `1.59 × 10⁻⁵`, which is why the paper takes
three rounds. -/
theorem edm_three_rounds :
    (635 : ℚ) / 10 ^ 10 < pFlip 19 ^ 3 ∧ pFlip 19 ^ 3 < 636 / 10 ^ 10 ∧
    (159 : ℚ) / 10 ^ 7 < pFlip 19 ^ 2 ∧ pFlip 19 ^ 2 < 160 / 10 ^ 7 := by
  unfold pFlip pPhys; norm_num

/-! ## Cat-state preparation and the two propositions -/

/-- A transport step in operation cycles, `η = 1/20`. -/
def eta : ℚ := 1 / 20

/-- Operation cycles to prepare and verify a cat state of even weight `w` with `m` verification
rounds (Eq. `cat-preparation-time`): `⌈log₂ w⌉ + 3m + 3` cycles and `w/2 + m - 1` transport
steps. -/
def catPrep (w m : Nat) : ℚ := Nat.clog 2 w + 3 * m + 3 + eta * (w / 2 + m - 1)

/-- Transport steps of the loop round a block of `n` data qubits (Eq.
`local-cat-loop-perimeter`). -/
def loopSteps (n : Nat) : Nat := 2 * n + 8

/-- `⌈log₂ 30⌉ = 5` and `⌈log₂ 16⌉ = 4`. -/
theorem clog_values : Nat.clog 2 30 = 5 ∧ Nat.clog 2 16 = 4 := by
  refine ⟨by decide, by decide⟩

/-- Preparation takes `14.8` operation cycles at weight 30 and `13.45` at weight 16, with two
verification rounds. -/
theorem cat_prep_values : catPrep 30 2 = 148 / 10 ∧ catPrep 16 2 = 1345 / 100 := by
  unfold catPrep eta
  rw [clog_values.1, clog_values.2]
  norm_num

/-- Two verification rounds: `(2p)⁴ < 10⁻¹¹ < (2p)²`. -/
theorem verification_rounds :
    (2 * pPhys) ^ 4 < 1 / 10 ^ 11 ∧ (1 : ℚ) / 10 ^ 11 < (2 * pPhys) ^ 2 := by
  unfold pPhys; norm_num

/-- Q102: preparation and the loop of 212 steps take `25.4` operation cycles, within one cycle of
27, so one register serves each measurement (Proposition `cat-state-rotation`). -/
theorem single_register_q102 :
    loopSteps 102 = 212 ∧ catPrep 30 2 + eta * loopSteps 102 = 254 / 10 ∧
    catPrep 30 2 + eta * loopSteps 102 ≤ 27 := by
  refine ⟨by decide, ?_, ?_⟩ <;> rw [cat_prep_values.1] <;> unfold eta loopSteps <;> norm_num

/-- Q66: preparation and the loop of 140 steps take `20.45` operation cycles, more than one cycle
of 17 and within two, so two registers serve each measurement. -/
theorem two_registers_q66 :
    loopSteps 66 = 140 ∧ catPrep 16 2 + eta * loopSteps 66 = 2045 / 100 ∧
    (17 : ℚ) < catPrep 16 2 + eta * loopSteps 66 ∧ catPrep 16 2 + eta * loopSteps 66 ≤ 2 * 17 := by
  refine ⟨by decide, ?_, ?_, ?_⟩ <;> rw [cat_prep_values.2] <;> unfold eta loopSteps <;> norm_num

/-- Largest Manhattan distance, in transport steps, between the ports of two blocks of `n` data
qubits in a grid of `r` rows and `c` columns (Eq. `global-cat-manhattan-diameter`). -/
def gridSteps (r c n : Nat) : Nat := n * (c - 1) + 5 * (r - 1)

/-- The nine-by-nine grid of Q102 blocks: 856 steps, `42.8` operation cycles; with the preparation
a bundle is ready after `57.6`, and two such legs, `115.2`, fit in the five cycles (135 operation
cycles) of the shortest logical measurement, so two bundles serve each measurement stream
(Proposition `global-cat-state-reuse`). -/
theorem two_bundles_per_stream :
    gridSteps 9 9 102 = 856 ∧ eta * gridSteps 9 9 102 = 428 / 10 ∧
    eta * gridSteps 9 9 102 + catPrep 30 2 = 576 / 10 ∧
    2 * (eta * gridSteps 9 9 102 + catPrep 30 2) = 1152 / 10 ∧
    2 * (eta * gridSteps 9 9 102 + catPrep 30 2) ≤ 5 * 27 := by
  have hg : gridSteps 9 9 102 = 856 := by decide
  rw [cat_prep_values.1, hg]
  unfold eta
  norm_num

/-- The saving the paper states: three bundle pairs (six bundles) against one bundle at each of
three factories of 73 blocks, a factor `36.5`. -/
theorem bundle_saving : 73 * 3 = 219 ∧ (219 : ℚ) / 6 = 365 / 10 := by
  refine ⟨by decide, by norm_num⟩

#verify_clean flip_and_miss
#verify_clean vote_margin
#verify_clean viterbi_error
#verify_clean viterbi_duration
#verify_clean injection_error
#verify_clean edm_three_rounds
#verify_clean clog_values
#verify_clean cat_prep_values
#verify_clean verification_rounds
#verify_clean single_register_q102
#verify_clean two_registers_q66
#verify_clean two_bundles_per_stream
#verify_clean bundle_saving

end FormalRV.Audit.IonQ.Resource.Logical
