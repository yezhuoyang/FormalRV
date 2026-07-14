/-
  FormalRV.Shor.CFS.EHIdealEkera2023 — the FAITHFUL Ekerå-2023 (arXiv:2309.01754) τ-good / t-balanced model
  on the ideal direct-plus EH distribution (reviewer cont-80, option (b): repair the semantic model).

  cont-79 found the τ-good MISMATCH: `EHIdealEkeraDecomposition.idealGoodMassPlus` uses `EHGoodPairPlus`
  (Ekerå–Håstad 1702.00249, τ-INDEPENDENT threshold `2^{m-2}`), so `IdealLemma1Plus` with `ekeraGoodFactor τ → 1`
  is UNSATISFIABLE for large τ.  This file uses the ACTUAL paper objects (see `Library/2309.01754/README.md`,
  `EH2023_DEFINITIONS.md`):
    • Def 1 — τ-good pair, threshold `2^{m+τ}` (τ-DEPENDENT, so the conditional → 1 as τ grows);
    • Def 2 — the lattice `L^τ(j) = ⟨(j,2^τ),(2^{m+ℓ},0)⟩`;
    • Def 3 — t-balanced: shortest nonzero lattice vector has norm `≥ 2^{m-t}`.
  Lemma 1/2 stay CARRIED (the measurement-distribution + geometry-of-numbers content), but now on the CORRECT
  τ-good event and the REAL lattice-balanced set — not the mismodeled 1702.00249 good pair, not a support/filter set.

  ⚠ The `L^τ(j)` t-balanced predicate is a faithful `∀`-over-lattice `Prop`; Lemma 2's measure bound
  (`IdealLemma2BalancedPlus`) is the geometry-of-numbers content, CARRIED not proved.  No `sorry`/`admit`/`axiom`/
  `native_decide`.  No `EHGoodPairPlus` as τ-good; no fake balanced set.
-/
import FormalRV.Shor.CFS.EHIdealEkeraDecomposition
import FormalRV.Shor.CFS.EHDirectPlusCircuitBorn
import FormalRV.Shor.CFS.EkeraSuccess
import FormalRV.Verifier.ProofGate

namespace FormalRV.CFS

open scoped BigOperators

/-! ## §1. Ekerå-2023 Def 1 — the τ-GOOD pair (τ-DEPENDENT threshold `2^{m+τ}`). -/

/-- **Ekerå 2023 Def 1 — the τ-good pair.**  `(j,k)` is τ-good iff `|{2^m·k − d·j}_{2^{ℓ+m}}| ≤ 2^{m+τ}` (CFS
    direct-plus sign, matching `EHGoodPairPlus`; the paper's `dj+2^m·k` names the SAME τ-good EVENT under the QFT
    frequency reflection — proven at the predicate level as `paperTauGoodPair_reflect_iff` in §6, see its ⚠ SCOPE).
    The threshold `2^{m+τ}` is τ-DEPENDENT — it WIDENS with τ, so `P(τ-good | j) → 1` as τ grows (Lemma 1), unlike
    the τ-independent `EHGoodPairPlus` (fixed `2^{m-2}`, a strictly smaller/stricter event). -/
def IdealTauGoodPairPlus (ℓ m d τ j k : ℕ) : Prop :=
  |Int.bmod ((2 : ℤ) ^ m * (k : ℤ) - (d : ℤ) * (j : ℤ)) (2 ^ (ℓ + m))| ≤ 2 ^ (m + τ)

instance (ℓ m d τ j k : ℕ) : Decidable (IdealTauGoodPairPlus ℓ m d τ j k) := by
  unfold IdealTauGoodPairPlus; infer_instance

/-- **Sign-convention anchor + containment (reuse note as a theorem).**  `IdealTauGoodPairPlus` uses the IDENTICAL
    `Int.bmod ((2:ℤ)^m·k − d·j) (2^(ℓ+m))` expression as the PROVEN `EHGoodPairPlus` (same CFS direct-plus sign),
    differing ONLY in the threshold (`2^{m+τ}` vs the stricter `2^{m-2}`).  So the (stricter) EH-good pair implies
    the (wider) τ-good pair — anchoring both the sign convention and the containment `EHGoodPairPlus ⊆ τ-good`. -/
theorem EHGoodPairPlus_imp_idealTauGoodPairPlus (ℓ m d τ j k : ℕ)
    (h : EHGoodPairPlus ℓ m d j k) : IdealTauGoodPairPlus ℓ m d τ j k :=
  le_trans h (pow_le_pow_right₀ (by norm_num) (by omega))

/-- τ-good mass at `j`: `∑_{k : τ-good} P(j,k)` on the ideal direct-plus EH Born distribution. -/
noncomputable def idealTauGoodMassPlus (ℓ m d τ j : ℕ) : ℝ :=
  ∑ k : Fin (2 ^ ℓ), if IdealTauGoodPairPlus ℓ m d τ j k.val then ehCircuitMeasProbPlus ℓ m d j k.val else 0

/-- τ-good conditional probability (DIVISION-SAFE). -/
noncomputable def idealTauCondGoodPlus (ℓ m d τ j : ℕ) : ℝ :=
  if idealFirstRegMarginalPlus ℓ m d j = 0 then 0
  else idealTauGoodMassPlus ℓ m d τ j / idealFirstRegMarginalPlus ℓ m d j

/-- τ-good success mass over the balanced set. -/
noncomputable def idealTauPlusSuccessMass (ℓ m d τ : ℕ) (balancedJ : Finset ℕ) : ℝ :=
  ∑ j ∈ balancedJ, idealTauGoodMassPlus ℓ m d τ j

theorem idealTauGoodMassPlus_nonneg (ℓ m d τ j : ℕ) : 0 ≤ idealTauGoodMassPlus ℓ m d τ j := by
  refine Finset.sum_nonneg (fun k _ => ?_)
  split_ifs
  · exact ehCircuitMeasProbPlus_nonneg _ _ _ _ _
  · exact le_refl 0

theorem idealTauGoodMassPlus_le_measProb (ℓ m d τ j : ℕ) :
    idealTauGoodMassPlus ℓ m d τ j ≤ idealFirstRegMarginalPlus ℓ m d j := by
  unfold idealTauGoodMassPlus idealFirstRegMarginalPlus
  refine Finset.sum_le_sum (fun k _ => ?_)
  split_ifs
  · exact le_refl _
  · exact ehCircuitMeasProbPlus_nonneg _ _ _ _ _

theorem idealTauMeasProb_mul_condGood (ℓ m d τ j : ℕ) :
    idealFirstRegMarginalPlus ℓ m d j * idealTauCondGoodPlus ℓ m d τ j = idealTauGoodMassPlus ℓ m d τ j := by
  unfold idealTauCondGoodPlus
  split_ifs with h
  · rw [mul_zero]
    have h1 := idealTauGoodMassPlus_nonneg ℓ m d τ j
    have h2 := idealTauGoodMassPlus_le_measProb ℓ m d τ j
    rw [h] at h2; linarith
  · rw [mul_comm, div_mul_cancel₀ _ h]

/-! ## §2. Ekerå-2023 Def 2/3 — the lattice `L^τ(j)` and the t-BALANCED first-register set. -/

/-- **Ekerå 2023 Def 2 — a point of the lattice `L^τ(j) = ⟨(j, 2^τ), (2^{m+ℓ}, 0)⟩`.**  `v ∈ L^τ(j)` iff
    `v = a·(j, 2^τ) + b·(2^{m+ℓ}, 0)` for integers `a, b`. -/
def inLatticeTauJ (ℓ m τ j : ℕ) (v : ℤ × ℤ) : Prop :=
  ∃ a b : ℤ, v.1 = a * (j : ℤ) + b * 2 ^ (m + ℓ) ∧ v.2 = a * 2 ^ τ

/-- **Ekerå 2023 Def 3 — `L^τ(j)` is t-balanced.**  Every nonzero lattice vector has (squared) Euclidean norm at
    least `(2^{m-t})²`, i.e. the shortest nonzero vector has norm `λ₁ ≥ 2^{m-t}`. -/
def isTBalancedTauJ (ℓ m t τ j : ℕ) : Prop :=
  ∀ v : ℤ × ℤ, inLatticeTauJ ℓ m τ j v → v ≠ (0, 0) → (2 ^ (m - t) : ℤ) ^ 2 ≤ v.1 ^ 2 + v.2 ^ 2

section BalancedSet
attribute [local instance] Classical.propDecidable

/-- **The Ekerå t-balanced first-register set.**  The `j < 2^{ℓ+m}` whose lattice `L^τ(j)` is t-balanced — the
    REAL lattice-balanced set (Def 3), NOT a support / `filter(marginal ≠ 0)` set.  Noncomputable (the t-balanced
    predicate is a `∀` over the infinite lattice; decidability via `Classical`). -/
noncomputable def idealBalancedJPlus (ℓ m t τ : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ (ℓ + m))).filter (fun j => isTBalancedTauJ ℓ m t τ j)

theorem idealBalancedJPlus_subset (ℓ m t τ : ℕ) :
    idealBalancedJPlus ℓ m t τ ⊆ Finset.range (2 ^ (ℓ + m)) := by
  unfold idealBalancedJPlus; exact Finset.filter_subset _ _

end BalancedSet

/-! ## §3. Ekerå-2023 Lemma 1/2 obligations (on the CORRECT τ-good event) + the constructed instance. -/

/-- **IDEAL Ekerå-2023 Lemma 1 (τ-good).**  On the ideal EH Born distribution: every balanced `j` has positive
    measure, and its τ-good conditional probability meets `ekeraGoodFactor τ` (Ekerå 2023 Lemma 1, the trigamma
    good-fraction, `≥ 1 − ψ'(2^τ)`).  Now on the CORRECT τ-DEPENDENT event (`IdealTauGoodPairPlus`), so it is
    satisfiable as `τ` grows — carried, not discharged here. -/
structure IdealLemma1TauPlus (ℓ m d τ : ℕ) (balancedJ : Finset ℕ) : Prop where
  bal_pos : ∀ j ∈ balancedJ, idealFirstRegMarginalPlus ℓ m d j ≠ 0
  good_ratio : ∀ j ∈ balancedJ,
    ekeraGoodFactor τ ≤ idealTauGoodMassPlus ℓ m d τ j / idealFirstRegMarginalPlus ℓ m d j

/-- **IDEAL Ekerå-2023 Lemma 2 (t-balanced lattice).**  The first-register marginal mass on the t-balanced set is
    at least `ekeraBalancedFactor Δ tE τ` (Ekerå 2023 Lemma 2, `P(L^τ(j) not t-balanced) ≤ 2^{Δ−2(t−1)−τ}` — the
    geometry-of-numbers content, carried not proved). -/
structure IdealLemma2BalancedPlus (ℓ m d τ Δ tE : ℕ) (balancedJ : Finset ℕ) : Prop where
  balanced : ekeraBalancedFactor Δ tE τ ≤ ∑ j ∈ balancedJ, idealFirstRegMarginalPlus ℓ m d j

/-- **★★ THE Ekerå-2023-DISTRIBUTION-DERIVED CONTRACT.**  An `EkeraDLPSuccess` whose `measProb`/`condGood` are the
    ideal first-register marginal and the CORRECT τ-good conditional — constructed from the ideal marginals + the
    two τ-good/t-balanced obligations.  Not a free `S`, not the mismodeled `EHGoodPairPlus` conditional. -/
noncomputable def idealTauPlusEkeraInstance (ℓ m d τ Δ tE : ℕ) (balancedJ : Finset ℕ)
    (hbal_sub : balancedJ ⊆ Finset.range (2 ^ (ℓ + m)))
    (hL1 : IdealLemma1TauPlus ℓ m d τ balancedJ) (hL2 : IdealLemma2BalancedPlus ℓ m d τ Δ tE balancedJ) :
    EkeraDLPSuccess where
  ℓm := ℓ + m
  τ := τ
  Δ := Δ
  t := tE
  measProb := idealFirstRegMarginalPlus ℓ m d
  condGood := idealTauCondGoodPlus ℓ m d τ
  balancedJ := balancedJ
  measProb_nonneg := idealFirstRegMarginalPlus_nonneg ℓ m d
  balancedJ_sub := hbal_sub
  good_obl := fun j hj => by
    show ekeraGoodFactor τ ≤ idealTauCondGoodPlus ℓ m d τ j
    unfold idealTauCondGoodPlus
    rw [if_neg (hL1.bal_pos j hj)]
    exact hL1.good_ratio j hj
  balanced_obl := hL2.balanced

theorem idealTauPlusEkeraInstance_successProb_eq (ℓ m d τ Δ tE : ℕ) (balancedJ : Finset ℕ)
    (hbal_sub : balancedJ ⊆ Finset.range (2 ^ (ℓ + m)))
    (hL1 : IdealLemma1TauPlus ℓ m d τ balancedJ) (hL2 : IdealLemma2BalancedPlus ℓ m d τ Δ tE balancedJ) :
    (idealTauPlusEkeraInstance ℓ m d τ Δ tE balancedJ hbal_sub hL1 hL2).successProb
      = idealTauPlusSuccessMass ℓ m d τ balancedJ := by
  unfold EkeraDLPSuccess.successProb idealTauPlusSuccessMass
  exact Finset.sum_congr rfl (fun j _ => idealTauMeasProb_mul_condGood ℓ m d τ j)

/-! ## §4. Ekerå-2023 Theorem 1 — the two-factor success on the CORRECT τ-good model. -/

/-- **★★★ IDEAL EKERÅ-2023 TWO-FACTOR SUCCESS (faithful τ-good).**  From the τ-good Lemma-1 and the t-balanced
    Lemma-2 obligations, the ideal τ-good success mass over the balanced set is at least
    `ekeraGoodFactor τ · ekeraBalancedFactor Δ tE τ` — `EkeraDLPSuccess.success_ge` on the faithful instance.
    This is the CORRECT ideal-side endpoint (the amplification is now achievable: the τ-good conditional → 1). -/
theorem idealTauPlusEkeraSuccess_ge_of_decomposition (ℓ m d τ Δ tE : ℕ) (balancedJ : Finset ℕ)
    (hbal_sub : balancedJ ⊆ Finset.range (2 ^ (ℓ + m)))
    (hL1 : IdealLemma1TauPlus ℓ m d τ balancedJ) (hL2 : IdealLemma2BalancedPlus ℓ m d τ Δ tE balancedJ) :
    ekeraGoodFactor τ * ekeraBalancedFactor Δ tE τ ≤ idealTauPlusSuccessMass ℓ m d τ balancedJ := by
  rw [← idealTauPlusEkeraInstance_successProb_eq ℓ m d τ Δ tE balancedJ hbal_sub hL1 hL2]
  exact (idealTauPlusEkeraInstance ℓ m d τ Δ tE balancedJ hbal_sub hL1 hL2).success_ge

/-! ## §5. Lemma-1 REDUCTION (τ-good): `IdealLemma1TauPlus.good_ratio` from the τ-good Fourier bad-mass bound. -/

/-- The τ-BAD mass at `j`: `∑_{k : ¬τ-good} P(j,k)` (complement of `idealTauGoodMassPlus`). -/
noncomputable def badTauMassPlus (ℓ m d τ j : ℕ) : ℝ :=
  ∑ k : Fin (2 ^ ℓ), if IdealTauGoodPairPlus ℓ m d τ j k.val then 0 else ehCircuitMeasProbPlus ℓ m d j k.val

theorem idealTauGoodMassPlus_add_badTauMassPlus (ℓ m d τ j : ℕ) :
    idealTauGoodMassPlus ℓ m d τ j + badTauMassPlus ℓ m d τ j = idealFirstRegMarginalPlus ℓ m d j := by
  unfold idealTauGoodMassPlus badTauMassPlus idealFirstRegMarginalPlus
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  split_ifs <;> ring

/-- **★★★ τ-GOOD LEMMA-1 REDUCTION (correct event).**  GIVEN the τ-good Fourier bad-mass bound
    `badTauMassPlus j ≤ trigamma(2^τ)·marginal j` (Ekerå-2023 Lemma 1 on the τ-DEPENDENT event), the τ-good
    conditional meets `ekeraGoodFactor τ`.  Mirrors the 1702.00249 helper `idealCondGoodPlus_ge_of_badMassBound`,
    but on the CORRECT τ-good event — so it is the genuine reduction of `IdealLemma1TauPlus.good_ratio` to the
    single missing τ-good Gauss-sum tail bound. -/
theorem idealTauCondGoodPlus_ge_of_badTauMassBound (ℓ m d τ j : ℕ)
    (hne : idealFirstRegMarginalPlus ℓ m d j ≠ 0)
    (hbad : badTauMassPlus ℓ m d τ j
      ≤ FormalRV.CFS.Trigamma.trigamma ((2 : ℝ) ^ τ) * idealFirstRegMarginalPlus ℓ m d j) :
    ekeraGoodFactor τ ≤ idealTauCondGoodPlus ℓ m d τ j := by
  have hmpos : 0 < idealFirstRegMarginalPlus ℓ m d j :=
    lt_of_le_of_ne (idealFirstRegMarginalPlus_nonneg ℓ m d j) (Ne.symm hne)
  have hdecomp := idealTauGoodMassPlus_add_badTauMassPlus ℓ m d τ j
  have hcond : idealTauCondGoodPlus ℓ m d τ j
      = idealTauGoodMassPlus ℓ m d τ j / idealFirstRegMarginalPlus ℓ m d j := by
    unfold idealTauCondGoodPlus; rw [if_neg hne]
  have hcond_nonneg : 0 ≤ idealTauCondGoodPlus ℓ m d τ j := by
    rw [hcond]; exact div_nonneg (idealTauGoodMassPlus_nonneg ℓ m d τ j) (le_of_lt hmpos)
  have hcond_ge : 1 - FormalRV.CFS.Trigamma.trigamma ((2 : ℝ) ^ τ) ≤ idealTauCondGoodPlus ℓ m d τ j := by
    rw [hcond, le_div_iff₀ hmpos]; nlinarith [hdecomp, hbad]
  exact le_trans (ekeraGoodFactor_le_clamped_trigamma τ) (max_le hcond_nonneg hcond_ge)

/-! ## §6. SIGN-CONVENTION ANTI-CHEAT GATE (cont-82 P0).

    The reviewer's caution: `IdealTauGoodPairPlus` uses the CFS residue `2^m·k − d·j`, but Ekerå-2023 Def 1
    states `d·j + 2^m·k`.  This section replaces the prose "differs by the QFT sign" with THEOREMS:
    (a) the CFS residue is the NATIVE measurement convention — `ehCircuitMeasProbPlus` (the object the whole
    τ-good model is built on) is LITERALLY a function of `Int.bmod (2^m·k − d·j) (2^(ℓ+m))`; and
    (b) the paper's `d·j + 2^m·k` names the SAME τ-good EVENT under the QFT frequency reflection
    `j ↦ (2^(ℓ+m) − j) mod 2^(ℓ+m)`.  (b) is a PREDICATE equivalence; it is not, and need not be, a
    distribution-level intertwiner — see the ⚠ SCOPE note on `paperTauGoodPair_reflect_iff`. -/

/-- **★ The CFS residue is the native measurement convention (THEOREM, not prose).**  The ideal direct-plus
    EH circuit Born probability at outcome `(j,k)` is LITERALLY the Ekerå–Håstad Lemma-7 phase expression
    `ehPlusLemma7Expr` evaluated at the CFS balanced residue `Int.bmod (2^m·k − d·j) (2^(ℓ+m))`.  So the sign
    `2^m·k − d·j` is not a convention CHOICE: it is the residue on which the measurement distribution
    `ehCircuitMeasProbPlus` — hence `idealFirstRegMarginalPlus`, `idealTauGoodMassPlus`, `badTauMassPlus` —
    actually depends.  (Composes the proven `ehCircuitMeasProbPlus_eq_ehProbPlus` with the `ehProbPlus` def.) -/
theorem ehCircuitMeasProbPlus_eq_lemma7Expr (ℓ m d j k : ℕ) :
    ehCircuitMeasProbPlus ℓ m d j k
      = ehPlusLemma7Expr ℓ m d (Int.bmod ((2 : ℤ) ^ m * (k : ℤ) - (d : ℤ) * (j : ℤ)) (2 ^ (ℓ + m))) := by
  rw [ehCircuitMeasProbPlus_eq_ehProbPlus]; rfl

/-- **Ekerå-2023 Def 1 — the LITERAL paper τ-good pair.**  The paper (arXiv:2309.01754, Def 1) writes the
    balanced-residue argument as `d·j + 2^m·k`; `IdealTauGoodPairPlus` uses the CFS `2^m·k − d·j`.  They coincide
    as EVENTS under the frequency reflection `j ↦ (2^(ℓ+m) − j) mod 2^(ℓ+m)` — the standard QFT-vs-inverse-QFT sign
    (proven in `paperTauGoodPair_reflect_iff`). -/
def PaperTauGoodPair (ℓ m d τ j k : ℕ) : Prop :=
  |Int.bmod ((d : ℤ) * (j : ℤ) + (2 : ℤ) ^ m * (k : ℤ)) (2 ^ (ℓ + m))| ≤ 2 ^ (m + τ)

instance (ℓ m d τ j k : ℕ) : Decidable (PaperTauGoodPair ℓ m d τ j k) := by
  unfold PaperTauGoodPair; infer_instance

/-- **Core residue reflection.**  The paper argument `d·j + 2^m·k` at the REFLECTED frequency `2^(ℓ+m) − j`
    is congruent `mod 2^(ℓ+m)` to the CFS argument `2^m·k − d·j` at `j` (they differ by `2^(ℓ+m)·d`, a multiple
    of the modulus), so their balanced residues `Int.bmod (·) (2^(ℓ+m))` COINCIDE.  This is the exact QFT
    sign-convention bridge — a THEOREM, not "differs by sign". -/
theorem bmod_paper_reflect_eq (ℓ m d j k : ℕ) (hj : j ≤ 2 ^ (ℓ + m)) :
    Int.bmod ((d : ℤ) * ((2 ^ (ℓ + m) - j : ℕ) : ℤ) + (2 : ℤ) ^ m * (k : ℤ)) (2 ^ (ℓ + m))
      = Int.bmod ((2 : ℤ) ^ m * (k : ℤ) - (d : ℤ) * (j : ℤ)) (2 ^ (ℓ + m)) := by
  have hcast : ((2 ^ (ℓ + m) - j : ℕ) : ℤ) = (2 : ℤ) ^ (ℓ + m) - (j : ℤ) := by
    rw [Nat.cast_sub hj]; push_cast; ring
  rw [hcast]
  have hdiff : (d : ℤ) * ((2 : ℤ) ^ (ℓ + m) - (j : ℤ)) + (2 : ℤ) ^ m * (k : ℤ)
      = ((2 : ℤ) ^ m * (k : ℤ) - (d : ℤ) * (j : ℤ)) + ((2 ^ (ℓ + m) : ℕ) : ℤ) * (d : ℤ) := by
    push_cast; ring
  rw [hdiff, ← Int.emod_bmod, Int.add_mul_emod_self_left, Int.emod_bmod]

/-- **★ SIGN-CONVENTION BRIDGE (paper ⇔ CFS), EVENT LEVEL.**  The LITERAL paper τ-good pair at the reflected
    frequency `2^(ℓ+m) − j` is EXACTLY the CFS `IdealTauGoodPairPlus` at `j` — the balanced residues coincide
    (`bmod_paper_reflect_eq`) and the threshold `2^(m+τ)` is identical.  So the two conventions describe the SAME
    τ-good EVENT under the frequency reflection `j ↦ (2^(ℓ+m) − j) mod 2^(ℓ+m)` (the involution on
    `Finset.range (2^(ℓ+m))`; here stated with the endpoint hypothesis `j ≤ 2^(ℓ+m)`, so at `j = 0` the map sends
    `0 ↦ 2^(ℓ+m)`, which the `mod` folds back to `0`), NOT a silent sign swap.
    ⚠ SCOPE: this is a PREDICATE/EVENT equivalence ONLY.  It is all the τ-good model needs — `PaperTauGoodPair`
    enters no mass/marginal/bad-mass definition; every mass object (`idealTauGoodMassPlus`, `badTauMassPlus`,
    `idealFirstRegMarginalPlus`) is built on the CFS residue `2^m·k − d·j` directly.  It does NOT prove the
    distribution-level intertwiner `ehCircuitMeasProbPlus (reflected j) k = (paper Born)(j,k)`; equating the
    paper-convention SUCCESS MASS with the CFS success mass would need that intertwiner (a bijective reindex of the
    `j`-sum), which is NOT claimed here and is not required for the model as built. -/
theorem paperTauGoodPair_reflect_iff (ℓ m d τ j k : ℕ) (hj : j ≤ 2 ^ (ℓ + m)) :
    PaperTauGoodPair ℓ m d τ (2 ^ (ℓ + m) - j) k ↔ IdealTauGoodPairPlus ℓ m d τ j k := by
  unfold PaperTauGoodPair IdealTauGoodPairPlus
  rw [bmod_paper_reflect_eq ℓ m d j k hj]

/-! ## §7. PACKAGE τ-good Lemma 1 from the pointwise bad-mass bound (cont-82 P1). -/

/-- **★ PACKAGE `IdealLemma1TauPlus` from the pointwise τ-good bad-mass bound (P1).**  Given, on every
    balanced `j`, positive first-register measure and the τ-good Fourier bad-mass bound
    `badTauMassPlus j ≤ trigamma(2^τ)·marginal j`, the full τ-good Lemma-1 obligation `IdealLemma1TauPlus`
    holds.  Each `good_ratio` is discharged by the proven algebraic reduction
    `idealTauCondGoodPlus_ge_of_badTauMassBound`.  This is the clean interface: the ONLY per-`j` inputs are
    the two measurement facts (positive measure + the Fourier tail bound). -/
theorem IdealLemma1TauPlus_of_badTauMassBound (ℓ m d τ : ℕ) (balancedJ : Finset ℕ)
    (hpos : ∀ j ∈ balancedJ, idealFirstRegMarginalPlus ℓ m d j ≠ 0)
    (hbad : ∀ j ∈ balancedJ, badTauMassPlus ℓ m d τ j
      ≤ FormalRV.CFS.Trigamma.trigamma ((2 : ℝ) ^ τ) * idealFirstRegMarginalPlus ℓ m d j) :
    IdealLemma1TauPlus ℓ m d τ balancedJ where
  bal_pos := hpos
  good_ratio := fun j hj => by
    have h := idealTauCondGoodPlus_ge_of_badTauMassBound ℓ m d τ j (hpos j hj) (hbad j hj)
    unfold idealTauCondGoodPlus at h
    rwa [if_neg (hpos j hj)] at h

/-! ## §8. Fourier bad-mass REINDEX + the single missing analytic inequality (cont-82 P3).

    P2 (the full τ-good Fourier bad-mass bound `badTauMassPlus ≤ trigamma(2^τ)·marginal`) is Ekerå-2023 Lemma 1
    — the Gauss-sum tail over the `|c| > 2^(m+τ)` complement — a genuinely multi-round analytic proof, NOT built
    here.  P3 lands the exact REINDEX that moves that obligation off the abstract Born probability and onto an
    EXPLICIT trigonometric sum (the Ekerå–Håstad phase kernel `ehPlusLemma7Expr`), and exposes the remaining gap
    as ONE named analytic inequality `Lemma7TrigammaTail`, not another semantic contract. -/

/-- **★ τ-BAD MASS = LEMMA-7 TAIL (P3 reindex).**  Rewriting each `ehCircuitMeasProbPlus` as the concrete
    Ekerå–Håstad Lemma-7 phase expression at its CFS residue, the τ-bad mass is the sum, over the NON-τ-good
    `k`, of `ehPlusLemma7Expr ℓ m d (bmod (2^m·k − d·j) (2^(ℓ+m)))`.  Here `ehPlusLemma7Expr ℓ m d c =
    2^{-2(2ℓ+m)}·∑_{e} ‖∑_{b} exp(i·(2π/2^(ℓ+m))·(b − 2^(ℓ-1))·c)‖²` is an EXPLICIT Fejér/Dirichlet phase
    kernel — so the τ-good Lemma-1 tail is now a real-analysis statement about a trig sum, not the abstract
    Born distribution. -/
theorem badTauMassPlus_eq_lemma7_tail (ℓ m d τ j : ℕ) :
    badTauMassPlus ℓ m d τ j
      = ∑ k : Fin (2 ^ ℓ), if IdealTauGoodPairPlus ℓ m d τ j k.val then 0
          else ehPlusLemma7Expr ℓ m d
            (Int.bmod ((2 : ℤ) ^ m * (k.val : ℤ) - (d : ℤ) * (j : ℤ)) (2 ^ (ℓ + m))) := by
  unfold badTauMassPlus
  refine Finset.sum_congr rfl (fun k _ => ?_)
  split_ifs with h
  · rfl
  · exact ehCircuitMeasProbPlus_eq_lemma7Expr ℓ m d j k.val

/-- **The τ-good Lemma-1 tail inequality (the SINGLE missing analytic content).**  Over the EXPLICIT
    Ekerå–Håstad Lemma-7 phase kernel `ehPlusLemma7Expr`: the sum over the NON-τ-good residues at `j` is at most
    `trigamma(2^τ)` times the FULL `k`-sum of the kernel at `j`.  This is Ekerå-2023 Lemma 1 stated as a concrete
    real-analysis inequality (a Gauss-sum tail over `|bmod (2^m·k − d·j)| > 2^(m+τ)`), NOT a probability/semantic
    contract — the honest remaining obligation for P2. -/
def Lemma7TrigammaTail (ℓ m d τ j : ℕ) : Prop :=
  (∑ k : Fin (2 ^ ℓ), if IdealTauGoodPairPlus ℓ m d τ j k.val then 0
      else ehPlusLemma7Expr ℓ m d
        (Int.bmod ((2 : ℤ) ^ m * (k.val : ℤ) - (d : ℤ) * (j : ℤ)) (2 ^ (ℓ + m))))
    ≤ FormalRV.CFS.Trigamma.trigamma ((2 : ℝ) ^ τ)
        * ∑ k : Fin (2 ^ ℓ), ehPlusLemma7Expr ℓ m d
            (Int.bmod ((2 : ℤ) ^ m * (k.val : ℤ) - (d : ℤ) * (j : ℤ)) (2 ^ (ℓ + m)))

/-- **★ REDUCE the τ-good Fourier bad-mass bound to the explicit tail inequality (P3).**  Given the single
    named analytic inequality `Lemma7TrigammaTail` over the Lemma-7 phase kernel, the abstract bad-mass bound
    `badTauMassPlus j ≤ trigamma(2^τ)·marginal j` follows — because the full kernel `k`-sum IS the first-register
    marginal (`ehCircuitMeasProbPlus_eq_lemma7Expr`).  So the remaining P2 obligation is EXACTLY the explicit
    trig-sum inequality, nothing more. -/
theorem badTauMassPlus_le_trigamma_marginal_of_tail (ℓ m d τ j : ℕ)
    (h : Lemma7TrigammaTail ℓ m d τ j) :
    badTauMassPlus ℓ m d τ j
      ≤ FormalRV.CFS.Trigamma.trigamma ((2 : ℝ) ^ τ) * idealFirstRegMarginalPlus ℓ m d j := by
  have hfull : (∑ k : Fin (2 ^ ℓ), ehPlusLemma7Expr ℓ m d
      (Int.bmod ((2 : ℤ) ^ m * (k.val : ℤ) - (d : ℤ) * (j : ℤ)) (2 ^ (ℓ + m))))
      = idealFirstRegMarginalPlus ℓ m d j := by
    unfold idealFirstRegMarginalPlus
    exact Finset.sum_congr rfl (fun k _ => (ehCircuitMeasProbPlus_eq_lemma7Expr ℓ m d j k.val).symm)
  calc badTauMassPlus ℓ m d τ j
      = ∑ k : Fin (2 ^ ℓ), if IdealTauGoodPairPlus ℓ m d τ j k.val then 0
          else ehPlusLemma7Expr ℓ m d
            (Int.bmod ((2 : ℤ) ^ m * (k.val : ℤ) - (d : ℤ) * (j : ℤ)) (2 ^ (ℓ + m))) :=
        badTauMassPlus_eq_lemma7_tail ℓ m d τ j
    _ ≤ FormalRV.CFS.Trigamma.trigamma ((2 : ℝ) ^ τ)
          * ∑ k : Fin (2 ^ ℓ), ehPlusLemma7Expr ℓ m d
            (Int.bmod ((2 : ℤ) ^ m * (k.val : ℤ) - (d : ℤ) * (j : ℤ)) (2 ^ (ℓ + m))) := h
    _ = FormalRV.CFS.Trigamma.trigamma ((2 : ℝ) ^ τ) * idealFirstRegMarginalPlus ℓ m d j := by rw [hfull]

/-- **★★ FULL τ-good Lemma 1 from the explicit tail inequality (P3 endpoint).**  The clean top-level reduction:
    positive measure + the explicit `Lemma7TrigammaTail` trig-sum inequality on every balanced `j` ⇒ the full
    `IdealLemma1TauPlus` obligation.  Composes `badTauMassPlus_le_trigamma_marginal_of_tail` with the P1 packager
    `IdealLemma1TauPlus_of_badTauMassBound`.  The ONLY remaining work for the amplified Ekerå endpoint is proving
    `Lemma7TrigammaTail` (the Gauss-sum tail) — a pure analytic inequality on `ehPlusLemma7Expr`. -/
theorem IdealLemma1TauPlus_of_lemma7Tail (ℓ m d τ : ℕ) (balancedJ : Finset ℕ)
    (hpos : ∀ j ∈ balancedJ, idealFirstRegMarginalPlus ℓ m d j ≠ 0)
    (htail : ∀ j ∈ balancedJ, Lemma7TrigammaTail ℓ m d τ j) :
    IdealLemma1TauPlus ℓ m d τ balancedJ :=
  IdealLemma1TauPlus_of_badTauMassBound ℓ m d τ balancedJ hpos
    (fun j hj => badTauMassPlus_le_trigamma_marginal_of_tail ℓ m d τ j (htail j hj))

#verify_clean EHGoodPairPlus_imp_idealTauGoodPairPlus
#verify_clean idealTauGoodMassPlus_nonneg
#verify_clean idealTauGoodMassPlus_le_measProb
#verify_clean idealTauMeasProb_mul_condGood
#verify_clean idealBalancedJPlus_subset
#verify_clean idealTauPlusEkeraInstance_successProb_eq
#verify_clean idealTauPlusEkeraSuccess_ge_of_decomposition
#verify_clean idealTauGoodMassPlus_add_badTauMassPlus
#verify_clean idealTauCondGoodPlus_ge_of_badTauMassBound
#verify_clean ehCircuitMeasProbPlus_eq_lemma7Expr
#verify_clean bmod_paper_reflect_eq
#verify_clean paperTauGoodPair_reflect_iff
#verify_clean IdealLemma1TauPlus_of_badTauMassBound
#verify_clean badTauMassPlus_eq_lemma7_tail
#verify_clean badTauMassPlus_le_trigamma_marginal_of_tail
#verify_clean IdealLemma1TauPlus_of_lemma7Tail

end FormalRV.CFS
