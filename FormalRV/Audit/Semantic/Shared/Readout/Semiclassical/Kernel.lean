import FormalRV.Audit.Semantic.Shared.Readout.Fourier.QftPhases

/-!
# The semiclassical inverse QFT: stage amplitudes and the ladder kernel

A semiclassical inverse QFT reads a `w`-bit data word from its lowest bit up.  Before reading
bit `j` it rotates that bit by `−π/2^d` for every earlier outcome `y_{j−d} = 1` (`1 ≤ d ≤ j`),
then applies a Hadamard and measures, giving outcome bit `y_j`.  On the data bit `b`, stage `j`
contributes

    stageAmp j b y = (√2/2) · (if b then ph (y mod 2^(j+1)) (j+1) else 1),

since the rotations multiply to `ph (y mod 2^j) (j+1) = e^{−iπ (y mod 2^j)/2^j}` (`rotPhase_eq`)
and the Hadamard's sign is `(−1)^{y_j} = ph (2^j·y_j) (j+1)`.

`ladderAmp_eq`: the product of the stages over a data word `z` is the coherent ladder's matrix
entry, `(√2/2)^w · ph (y · rev_w z) w` (the form of `giqft_ladder_acts`, the swap-free inverse QFT
of `Composition/Proof.lean`'s `stageMat`).  So measuring each bit right after its stage, and
conditioning the later rotations on the records instead of on the qubits, reads the same
distribution as the coherent ladder followed by a measurement (Griffiths–Niu).
-/

set_option autoImplicit false

namespace FormalRV.Audit.Shared.Semiclassical

open FormalRV.QParamSpec.CorpusShor (revN)
open FormalRV.QParamSpec.CorpusShor.QftInv (ph ph_add ph_zero ph_turn ph_shift ph_double ph_half
  revN_succ bnat)

/-- The phase the rotations of stage `j` give a set data bit: one factor `e^{−iπ/2^(j−t)}` for
each earlier outcome bit `y_t = 1`, `t < j`. -/
noncomputable def rotPhase (j y : Nat) : ℂ :=
  ∏ t ∈ Finset.range j,
    (if y.testBit t then Complex.exp (((-(Real.pi / (2 : ℝ) ^ (j - t)) : ℝ) : ℂ) * Complex.I)
      else 1)

/-- The amplitude of stage `j` on the data bit `b`, for the outcome word `y`. -/
noncomputable def stageAmp (j : Nat) (b : Bool) (y : Nat) : ℂ :=
  (Real.sqrt 2 / 2 : ℂ) * (if b then ph (y % 2 ^ (j + 1)) (j + 1) else 1)

/-- The readout's amplitude on the data word `z` for the outcome word `y`: the stages' product. -/
noncomputable def ladderAmp (w z y : Nat) : ℂ :=
  ∏ j ∈ Finset.range w, stageAmp j (z.testBit j) y

theorem FormalRV.Arithmetic.nat_mod_two_pow_succ_eq (y j : Nat) :
    y % 2 ^ (j + 1) = y % 2 ^ j + 2 ^ j * bnat (y.testBit j) := by
  rw [pow_succ, Nat.mod_mul]
  congr 2
  unfold bnat
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (y / 2 ^ j) with h | h <;> simp [h]

/-- One earlier outcome's rotation is `ph (2^t) (j+1)`. -/
theorem rot_factor (t j : Nat) (ht : t < j) :
    Complex.exp (((-(Real.pi / (2 : ℝ) ^ (j - t)) : ℝ) : ℂ) * Complex.I) = ph (2 ^ t) (j + 1) := by
  rw [ph]
  congr 1
  have e : j + 1 = t + (j - t) + 1 := by omega
  rw [e, pow_add, pow_succ]
  have h2 : ((2 : ℂ) ^ t) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h3 : ((2 : ℂ) ^ (j - t)) ≠ 0 := pow_ne_zero _ two_ne_zero
  push_cast
  field_simp
  rw [pow_add, mul_comm]

/-- The rotations' product over the first `n` earlier outcomes, at the stage's own scale. -/
theorem rotPhase_partial (j : Nat) (y : Nat) :
    ∀ n, n ≤ j → ∏ t ∈ Finset.range n,
      (if y.testBit t then Complex.exp (((-(Real.pi / (2 : ℝ) ^ (j - t)) : ℝ) : ℂ) * Complex.I)
        else 1) = ph (y % 2 ^ n) (j + 1)
  | 0, _ => by simp [Nat.mod_one, ph_zero]
  | n + 1, h => by
      rw [Finset.prod_range_succ, rotPhase_partial j y n (by omega), FormalRV.Arithmetic.nat_mod_two_pow_succ_eq, ph_add]
      congr 1
      cases hb : y.testBit n
      · simp [bnat, ph_zero]
      · simp only [if_true, bnat, mul_one]
        exact rot_factor n j (by omega)

/-- **The rotations of stage `j` multiply to `ph (y mod 2^j) (j+1)`.** -/
theorem rotPhase_eq (j y : Nat) : rotPhase j y = ph (y % 2 ^ j) (j + 1) :=
  rotPhase_partial j y j le_rfl

/-- The stage's set-bit factor is the rotations' phase times the Hadamard's sign. -/
theorem stage_phase (j y : Nat) :
    ph (y % 2 ^ (j + 1)) (j + 1) = rotPhase j y * (if y.testBit j then -1 else 1) := by
  rw [rotPhase_eq, FormalRV.Arithmetic.nat_mod_two_pow_succ_eq, ph_add]
  congr 1
  cases hb : y.testBit j
  · simp [bnat, ph_zero]
  · simp only [bnat, if_true, mul_one]
    exact ph_half j

/-- **The semiclassical readout's kernel is the coherent ladder's**:
`∏_{j<w} stageAmp j (z_j) y = (√2/2)^w · ph (y · rev_w z) w`. -/
theorem ladderAmp_eq (w z y : Nat) :
    ladderAmp w z y = (Real.sqrt 2 / 2 : ℂ) ^ w * ph (y * revN w z) w := by
  induction w with
  | zero =>
      simp [ladderAmp, revN, FormalRV.QParamSpec.CorpusShor.revBitsN, ph_zero]
  | succ w ih =>
      rw [ladderAmp, Finset.prod_range_succ, ← ladderAmp, ih, revN_succ,
        show y * (2 * revN w z + bnat (z.testBit w)) =
          2 * (y * revN w z) + y * bnat (z.testBit w) by ring, ph_add, ph_double, stageAmp,
        pow_succ]
      have hs : ph (y * bnat (z.testBit w)) (w + 1) =
          if z.testBit w then ph (y % 2 ^ (w + 1)) (w + 1) else 1 := by
        cases hz : z.testBit w
        · simp [bnat, ph_zero]
        · simp only [bnat, if_true, mul_one]
          conv_lhs => rw [← Nat.mod_add_div y (2 ^ (w + 1))]
          exact ph_shift _ _ _
      rw [hs]
      ring_nf

/-- The ladder reads the low `w` bits of the data word and of the outcome word only. -/
theorem ladderAmp_mod (w z y : Nat) : ladderAmp w z y = ladderAmp w (z % 2 ^ w) (y % 2 ^ w) := by
  unfold ladderAmp
  refine Finset.prod_congr rfl (fun j hj ↦ ?_)
  have hj' := Finset.mem_range.mp hj
  unfold stageAmp
  rw [Nat.testBit_mod_two_pow, decide_eq_true hj', Bool.true_and,
    Nat.mod_mod_of_dvd y (Nat.pow_dvd_pow 2 (by omega : j + 1 ≤ w))]

#verify_clean rotPhase_eq
#verify_clean stage_phase
#verify_clean ladderAmp_eq
#verify_clean ladderAmp_mod

end FormalRV.Audit.Shared.Semiclassical
