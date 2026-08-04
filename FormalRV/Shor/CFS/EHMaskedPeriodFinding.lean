/-
  FormalRV.Shor.CFS.EHMaskedPeriodFinding — the two-register Ekerå–Håstad MASKED period-finding
  success bound, composing:

    • the UNCONDITIONAL good-pair probability bound `ekera_lemma7_unconditional`
      (`≥ 2^{-(ℓ+m+2)}`, 1702.00249 `lemma-probability-good-pair`), and
    • the EMPIRICAL masking model of Gidney 2025 (Assumption 2, main.tex l.788), carried as a clearly
      named contract `GidneyAssumption2MaskedPeriodFinding`.

  This is the honest final bridge for the CFS/EH masked route.  The genuinely-proven core (the ideal
  two-register good-pair probability) is derived, NOT assumed; the contract carries ONLY the masking
  behaviour (Assumption 2), which the paper itself validates empirically (Monte Carlo, fig
  masked-success-rate).  The masked deviation feeding the contract's `pDeviant` is bounded by
  `EHMaskedDeviation.ehTruncReadout_deviation` (Assumption 1, `Δ_N(∏P)` small).

  ⚠ HONEST SCOPE.  `maskedGoodProb` is an abstract probability carried by the contract, NOT the Born
  probability of a welded two-register CFS circuit (no such gate is rebuilt here — the exact-coset
  two-register oracle+QFT marginal is the sibling `Audit/GidneyEkera2021` `ehComposedCircuit_control_
  marginal_eq_groupFibreSum`).  CFS supplies: the shared target (`ehCfsTarget`), the value-parametric
  masked readout + its deviation (`ehTruncReadout`, `ehTruncReadout_deviation`), the fibre↔residue
  identity (`ehCfsTarget_fibre_iff_residue`), and the good-pair bound (`ekera_lemma7_unconditional`).

  STATUS of the final bound: UNCONDITIONAL good-pair core; CONDITIONAL on Assumption 1 (deviation) and
  Assumption 2 (masking contract).  No `sorry`/`admit`/`native_decide`/new axioms.
-/
import FormalRV.Shor.CFS.EkeraLemma7
import FormalRV.Shor.CFS.EHMaskedDeviation
import FormalRV.Shor.CFS.EHFibreResidue

namespace FormalRV.CFS.EHMaskedPeriodFinding

open FormalRV.CFS.EkeraLemma7
open scoped BigOperators

/-! ## §1. The ideal (clean, unmasked) two-register EH good-pair probability. -/

/-- The IDEAL two-register Ekerå–Håstad good-pair probability expression: the QFT-measurement
    probability of a specific good pair `(j,k)` (via the balanced residue `c`), summed over the
    exponent range with the paper's per-`b` phase.  This is exactly the RHS of
    `ekera_lemma7_unconditional`. -/
noncomputable def ehIdealGoodPairProb (ℓ m d : ℕ) (c : ℤ) : ℝ :=
  (1 / (2 : ℝ) ^ (2 * (2 * ℓ + m)))
    * ∑ e ∈ ehE ℓ m, Complex.normSq (∑ b ∈ ehBe ℓ m d e,
        Complex.exp (((2 * Real.pi / (2 : ℝ) ^ (ℓ + m))
          * ((b : ℝ) - (2 : ℝ) ^ (ℓ - 1)) * (c : ℝ) : ℝ) * Complex.I))

/-- **The ideal good-pair probability is `≥ 2^{-(ℓ+m+2)}` (UNCONDITIONAL).**  Direct restatement of
    `ekera_lemma7_unconditional` — the paper's `lemma-probability-good-pair`, fully discharged. -/
theorem ehIdealGoodPairProb_ge (ℓ m d : ℕ) (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hdlt : d < 2 ^ m)
    (c : ℤ) (hc : |c| ≤ 2 ^ (m - 2)) :
    (2 : ℝ) ^ (-(ℓ + m + 2 : ℤ)) ≤ ehIdealGoodPairProb ℓ m d c :=
  ekera_lemma7_unconditional ℓ m d hℓ hm hdlt c hc

/-- The ideal good-pair probability is non-negative (a sum of squared moduli). -/
theorem ehIdealGoodPairProb_nonneg (ℓ m d : ℕ) (c : ℤ) : 0 ≤ ehIdealGoodPairProb ℓ m d c := by
  unfold ehIdealGoodPairProb
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun e _ => Complex.normSq_nonneg _))

/-! ## §2. The named Assumption-2 masking contract. -/

/-- **Gidney 2025 Assumption 2 (behaviour of masked period finding), main.tex l.788 — EMPIRICAL.**
    Superposition masking (covering a proportion of the output space) suppresses the good-pair success
    probability by at most a factor `(1 - pDeviant)`: a masked shot behaves as an unmasked shot except
    with the deviation-driven failure probability `pDeviant`.  Gidney validates this by Monte Carlo
    sampling (fig masked-success-rate); it is NOT proven here, so it is carried as a named contract.

    The intended instantiation: `pDeviant ≤ S + ε/(S·N)` (paper l.799, minimised at `S = √ε` giving
    `≤ 2√ε`) with `ε` the modular deviation `≤ A·Δ_N(∏P) + A·2^t` from
    `EHMaskedDeviation.ehTruncReadout_deviation` (Assumption 1).  Neither obligation is asserted. -/
structure GidneyAssumption2MaskedPeriodFinding where
  /-- The deviation-driven failure probability `P_deviant` (paper: `≤ S + ε/S`). -/
  pDeviant : ℝ
  /-- The ideal (clean, unmasked) good-pair probability the masking is applied to. -/
  idealGoodProb : ℝ
  /-- The actual masked-shot good-pair probability. -/
  maskedGoodProb : ℝ
  /-- `P_deviant` is a probability: `0 ≤ pDeviant`. -/
  pDeviant_nonneg : 0 ≤ pDeviant
  /-- `P_deviant` is a probability: `pDeviant ≤ 1`. -/
  pDeviant_le_one : pDeviant ≤ 1
  idealGoodProb_nonneg : 0 ≤ idealGoodProb
  /-- `maskedGoodProb` is a probability: `0 ≤ maskedGoodProb`. -/
  maskedGoodProb_nonneg : 0 ≤ maskedGoodProb
  /-- `maskedGoodProb` is a probability: `maskedGoodProb ≤ 1`. -/
  maskedGoodProb_le_one : maskedGoodProb ≤ 1
  /-- **ASSUMPTION 2 (empirical).**  Masking preserves at least a `(1 - pDeviant)` fraction of the
      ideal good-pair probability. -/
  assumption2 : (1 - pDeviant) * idealGoodProb ≤ maskedGoodProb

/-- **★ TWO-REGISTER EH MASKED GOOD-PAIR SUCCESS (conditional on Assumptions 1 & 2) ★.**  With the
    contract's ideal probability identified as the genuine Ekerå–Håstad expression `ehIdealGoodPairProb`
    (so the good-pair core is the UNCONDITIONAL `ekera_lemma7_unconditional`, `≥ 2^{-(ℓ+m+2)}`), the
    masked-shot good-pair probability is `≥ (1 - pDeviant)·2^{-(ℓ+m+2)}`.  The only carried facts are the
    empirical masking model (`C.assumption2`, Assumption 2) and — via `pDeviant`'s intended bound — the
    modular deviation (Assumption 1); the good-pair bound itself is proven. -/
theorem ehMasked_good_pair_prob_ge (C : GidneyAssumption2MaskedPeriodFinding)
    (ℓ m d : ℕ) (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hdlt : d < 2 ^ m) (c : ℤ) (hc : |c| ≤ 2 ^ (m - 2))
    (hideal : C.idealGoodProb = ehIdealGoodPairProb ℓ m d c) :
    (1 - C.pDeviant) * (2 : ℝ) ^ (-(ℓ + m + 2 : ℤ)) ≤ C.maskedGoodProb := by
  have hnn : 0 ≤ 1 - C.pDeviant := by linarith [C.pDeviant_le_one]
  calc (1 - C.pDeviant) * (2 : ℝ) ^ (-(ℓ + m + 2 : ℤ))
      ≤ (1 - C.pDeviant) * C.idealGoodProb :=
        mul_le_mul_of_nonneg_left
          (by rw [hideal]; exact ehIdealGoodPairProb_ge ℓ m d hℓ hm hdlt c hc) hnn
    _ ≤ C.maskedGoodProb := C.assumption2

/-! ## §3. Logical consistency: the contract type is inhabited. -/

/-- **Consistency witness ONLY (logical, not operational).**  A trivial inhabitant (all fields `0`)
    showing the contract type is logically consistent / inhabitable, so `ehMasked_good_pair_prob_ge` is
    not vacuously about an empty type.  ⚠ These are DUMMY constants, NOT the ideal/masked probabilities
    of Gidney's actual masked/truncated circuit (whose Born probability is not yet welded — see the
    header): `idealGoodProb = 0` here is NOT the real EH good-pair probability.  Genuine operational
    non-vacuity requires instantiating the contract from a real circuit/Born probability. -/
noncomputable def ehMaskedConsistencyWitness : GidneyAssumption2MaskedPeriodFinding where
  pDeviant := 0
  idealGoodProb := 0
  maskedGoodProb := 0
  pDeviant_nonneg := le_refl 0
  pDeviant_le_one := by norm_num
  idealGoodProb_nonneg := le_refl 0
  maskedGoodProb_nonneg := le_refl 0
  maskedGoodProb_le_one := by norm_num
  assumption2 := by norm_num

/-- The Assumption-2 contract type is inhabited (logical consistency only — see the witness's caveat). -/
theorem ehMasked_contract_consistent : Nonempty GidneyAssumption2MaskedPeriodFinding :=
  ⟨ehMaskedConsistencyWitness⟩

#verify_clean ehIdealGoodPairProb_ge
#verify_clean ehMasked_good_pair_prob_ge
#verify_clean ehMasked_contract_consistent

end FormalRV.CFS.EHMaskedPeriodFinding

#verify_clean FormalRV.CFS.EHMaskedPeriodFinding.ehIdealGoodPairProb_nonneg
