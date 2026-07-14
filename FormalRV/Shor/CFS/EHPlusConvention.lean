/-
  FormalRV.Shor.CFS.EHPlusConvention — the DIRECT-PLUS (Gidney) Ekerå–Håstad good-pair probability
  theorem: the SIGN BRIDGE from Gidney's `g^x h^y = g^(x+d·y)` (welded circuit `selectTruncEHModexpOf`,
  target `x + d·y`) to the EH probability machinery, which `EkeraLemma7` / `Audit.Gidney2025.
  EkeraHastadCircuit` state for the INVERSE-base `x − d·y` convention (`ehTarget d x y = x − y·d`,
  `ehBe` using `e + b·d`).

  The reviewer flagged that one must NOT "connect to `ekera_lemma7` by assertion": the plus-sign target
  is a genuinely different circuit.  Rather than reindex the (not-yet-built) Born distribution, we prove
  the SAME `≥ 2^{-(ℓ+m+2)}` lower bound for the PLUS convention DIRECTLY, by instantiating the
  parametric `EkeraLemma7.ekera_lemma7` with the plus-convention outcome range `ehEPlus` and fibre set
  `ehBePlus` (fibres `x + d·y = e`, i.e. `x = e − b·d`) and re-proving the two counting claims, which
  are symmetric under the sign.  The plus e-range is SHIFTED/asymmetric — `[0, 2^(ℓ+m) + 2^ℓ·d)` (vs the
  minus `(−2^(ℓ+m), 2^(ℓ+m))`) — but has the SAME cardinality bound `≤ 2·2^(ℓ+m)` and the SAME total
  fibre count `2^(2ℓ+m)`, so `ekera_lemma7`'s hypotheses hold and the bound is identical.

  ⚠ SCOPE: this is an EXPRESSION-level lower bound on the plus-shaped Lemma-7 SUM, NOT yet a Born /
  measurement probability of the welded circuit `selectTruncEHModexpOf` after two IQFTs.  It discharges
  the reviewer's SIGN-BRIDGE prerequisite (a direct-plus EH probability expression whose fibres are
  `x + d·y`); the two-register IQFT marginal that identifies the circuit's Born probability with this
  expression is the NEXT step.  No `sorry`/`admit`/`native_decide`/new axioms.
-/
import FormalRV.Shor.CFS.EkeraLemma7

namespace FormalRV.CFS.EHPlusConvention

open FormalRV.CFS.EkeraLemma7
open scoped BigOperators

/-- The PLUS-convention outcome range: `e = x + b·d` with `x ∈ [0, 2^(ℓ+m))`, `b ∈ [0, 2^ℓ)`, so
    `e ∈ [0, 2^(ℓ+m) + 2^ℓ·d)`. -/
noncomputable def ehEPlus (ℓ m d : ℕ) : Finset ℤ :=
  Finset.Ico (0 : ℤ) ((2 : ℤ) ^ (ℓ + m) + 2 ^ ℓ * d)

/-- The valid-`b` set for outcome `e` in the PLUS convention: `b ∈ [0, 2^ℓ)` with
    `0 ≤ e − b·d < 2^(ℓ+m)` (equivalently `x = e − b·d ∈ [0, 2^(ℓ+m))`, i.e. the fibre `x + b·d = e`). -/
noncomputable def ehBePlus (ℓ m d : ℕ) (e : ℤ) : Finset ℕ :=
  (Finset.range (2 ^ ℓ)).filter
    (fun b => 0 ≤ e - (b : ℤ) * (d : ℤ) ∧ e - (b : ℤ) * (d : ℤ) < (2 : ℤ) ^ (ℓ + m))

/-- **Plus `claim-interval-e`.**  At most `2·2^(ℓ+m)` values of `e`. -/
theorem ehEPlus_card_le (ℓ m d : ℕ) (hdlt : d < 2 ^ m) :
    ((ehEPlus ℓ m d).card : ℝ) ≤ 2 * (2 : ℝ) ^ (ℓ + m) := by
  have hcard : (ehEPlus ℓ m d).card ≤ 2 * 2 ^ (ℓ + m) := by
    unfold ehEPlus
    rw [Int.card_Ico, Int.toNat_le]
    push_cast
    have hd : (2 : ℤ) ^ ℓ * (d : ℤ) ≤ (2 : ℤ) ^ (ℓ + m) := by
      have h1 : (d : ℤ) ≤ (2 : ℤ) ^ m := by exact_mod_cast Nat.le_of_lt hdlt
      calc (2 : ℤ) ^ ℓ * (d : ℤ)
          ≤ (2 : ℤ) ^ ℓ * (2 : ℤ) ^ m := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 : ℤ) ^ (ℓ + m) := by rw [pow_add]
    have : (0 : ℤ) < 2 ^ (ℓ + m) := by positivity
    linarith
  calc ((ehEPlus ℓ m d).card : ℝ) ≤ ((2 * 2 ^ (ℓ + m) : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = 2 * (2 : ℝ) ^ (ℓ + m) := by push_cast; ring

/-- The per-`b` fibre count (plus convention): for each `b < 2^ℓ`, exactly `2^(ℓ+m)` values of
    `e ∈ ehEPlus` keep `x = e − bd` in range (the bijection `e ↦ e − bd` with `[0, 2^(ℓ+m))`). -/
theorem eh_per_b_count_plus (ℓ m d : ℕ) (b : ℕ) (hb : b < 2 ^ ℓ) :
    ((ehEPlus ℓ m d).filter
        (fun e => 0 ≤ e - (b : ℤ) * (d : ℤ) ∧ e - (b : ℤ) * (d : ℤ) < (2 : ℤ) ^ (ℓ + m))).card
      = 2 ^ (ℓ + m) := by
  have hb0 : (0 : ℤ) ≤ (b : ℤ) * (d : ℤ) := by positivity
  have hble : (b : ℤ) * (d : ℤ) ≤ (2 : ℤ) ^ ℓ * (d : ℤ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt hb) (by positivity)
  have heq : (ehEPlus ℓ m d).filter
        (fun e => 0 ≤ e - (b : ℤ) * (d : ℤ) ∧ e - (b : ℤ) * (d : ℤ) < (2 : ℤ) ^ (ℓ + m))
      = Finset.Ico ((b : ℤ) * (d : ℤ)) ((2 : ℤ) ^ (ℓ + m) + (b : ℤ) * (d : ℤ)) := by
    ext e
    simp only [ehEPlus, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨_, h3, h4⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  rw [heq, Int.card_Ico, show (2 : ℤ) ^ (ℓ + m) + (b : ℤ) * (d : ℤ) - (b : ℤ) * (d : ℤ)
        = (2 : ℤ) ^ (ℓ + m) by ring]
  rw [show ((2 : ℤ) ^ (ℓ + m)) = (((2 ^ (ℓ + m) : ℕ)) : ℤ) by push_cast; ring, Int.toNat_natCast]

/-- **Plus `claim-sum-Te`.**  `∑_e T_e = 2^(2ℓ+m)` (total `(x,b)` pairs), by Fubini over `b` and the
    per-`b` fibre count. -/
theorem ehTtotPlus (ℓ m d : ℕ) :
    ∑ e ∈ ehEPlus ℓ m d, ((ehBePlus ℓ m d e).card : ℝ) = (2 : ℝ) ^ (2 * ℓ + m) := by
  have hNat : ∑ e ∈ ehEPlus ℓ m d, (ehBePlus ℓ m d e).card = 2 ^ (2 * ℓ + m) := by
    have hswap : ∑ e ∈ ehEPlus ℓ m d, (ehBePlus ℓ m d e).card
        = ∑ b ∈ Finset.range (2 ^ ℓ),
            ((ehEPlus ℓ m d).filter (fun e => 0 ≤ e - (b : ℤ) * (d : ℤ)
              ∧ e - (b : ℤ) * (d : ℤ) < (2 : ℤ) ^ (ℓ + m))).card := by
      simp only [ehBePlus, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hswap]
    rw [Finset.sum_congr rfl (fun b hb => eh_per_b_count_plus ℓ m d b (Finset.mem_range.mp hb))]
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← pow_add]
    congr 1; omega
  calc ∑ e ∈ ehEPlus ℓ m d, ((ehBePlus ℓ m d e).card : ℝ)
      = ((∑ e ∈ ehEPlus ℓ m d, (ehBePlus ℓ m d e).card : ℕ) : ℝ) := by push_cast; rfl
    _ = ((2 ^ (2 * ℓ + m) : ℕ) : ℝ) := by rw [hNat]
    _ = (2 : ℝ) ^ (2 * ℓ + m) := by push_cast; ring

/-- **★ DIRECT-PLUS EKERÅ–HÅSTAD LEMMA 7 (the sign bridge) ★.**  For short-DLP parameters (`ℓ ≥ 1`,
    `m ≥ 2`, `d < 2^m`) and a good pair (balanced residue `c`, `|c| ≤ 2^{m-2}`), the PLUS-convention
    good-pair probability expression — fibres `x + d·y = e` (`ehBePlus`), outcome range `ehEPlus` — is
    `≥ 2^{-(ℓ+m+2)}`, the SAME bound as `ekera_lemma7_unconditional`.  Instantiates the parametric
    `ekera_lemma7` with the plus-convention `E`/`Be` and the discharged plus counting claims; the
    per-`b` phase and angle bound (`good_pair_angle_le`) are identical to the minus convention.  So the
    plus-shaped Lemma-7 EXPRESSION enjoys the same good-pair lower bound — WITHOUT asserting the
    minus-convention theorem applies.  ⚠ This bounds the hand-written plus SUM over `ehEPlus`/`ehBePlus`;
    it is NOT yet the Born probability of `selectTruncEHModexpOf` after two IQFTs — that identification
    (the two-register IQFT marginal) is the remaining step. -/
theorem ekera_lemma7_unconditional_plus (ℓ m d : ℕ) (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hdlt : d < 2 ^ m)
    (c : ℤ) (hc : |c| ≤ 2 ^ (m - 2)) :
    (2 : ℝ) ^ (-(ℓ + m + 2 : ℤ))
      ≤ (1 / (2 : ℝ) ^ (2 * (2 * ℓ + m)))
          * ∑ e ∈ ehEPlus ℓ m d, Complex.normSq (∑ b ∈ ehBePlus ℓ m d e,
              Complex.exp (((2 * Real.pi / (2 : ℝ) ^ (ℓ + m))
                * ((b : ℝ) - (2 : ℝ) ^ (ℓ - 1)) * (c : ℝ) : ℝ) * Complex.I)) := by
  refine ekera_lemma7 ℓ m hℓ (ehEPlus ℓ m d) (ehBePlus ℓ m d)
    (fun _e b => (2 * Real.pi / (2 : ℝ) ^ (ℓ + m)) * ((b : ℝ) - (2 : ℝ) ^ (ℓ - 1)) * (c : ℝ))
    (fun e _he b hb => ?_) (ehEPlus_card_le ℓ m d hdlt) (ehTtotPlus ℓ m d)
  have hb' : b < 2 ^ ℓ := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
  exact good_pair_angle_le ℓ m hℓ hm b hb' c hc

#verify_clean ehEPlus_card_le
#verify_clean eh_per_b_count_plus
#verify_clean ehTtotPlus
#verify_clean ekera_lemma7_unconditional_plus

end FormalRV.CFS.EHPlusConvention
