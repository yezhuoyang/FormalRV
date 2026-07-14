/-
  FormalRV.Shor.CFS.EHDirectPlusCircuitBorn — the DIRECT-PLUS two-register QFT CIRCUIT Born probability
  `ehCircuitMeasProbPlus` and its identification with the analysed expression `ehProbPlus`, on the paper's
  convention (Gidney25 main.tex:832,835: target `g^x·h^y = g^{x+d·y}`).

  This is the plus mirror of `Audit.Gidney2025.EkeraHastadCircuit.ehCircuitMeasProb_eq_ehProb`, built DIRECTLY
  on the plus INTEGER target `ehTargetPlus x y = x + y·d` (fibre `x = e − b·d`, landing in
  `EHPlusConvention.ehBePlus`), reusing the target-GENERIC QFT engine (`qft2MeasProb`, `qft2FiberAmp`,
  `ehKernel_combine`).  `ehCircuitMeasProbPlus` is a CONCRETE two-register-QFT Born probability (NOT an
  expression, NOT a free real).  The `≥ 1/8` good-outcome floor on this Born object then follows by combining
  `ehCircuitMeasProbPlus_eq_ehProbPlus` with the already-proven `ehPlusIntegerModelGoodProb_ge_eighth`.

  ⚠ SCOPE: `ehTargetPlus` is the INTEGER target `x + y·d` (the ideal EH circuit, 1702.00249 l.408–451).  The
  step to the GROUP target `ehCfsTarget = g^{x+d·y} mod N` (where distinct integers merge mod the order `r`) —
  the no-wrap reindex `groupFibreSumPlus_eq_ehCircuitMeasProbPlus_of_noWrap` (the plus mirror of
  `EHNoWrapReindex`) — is NOW CLOSED in `FormalRV.Shor.CFS.EHDirectPlusNoWrapReindex`, which lifts the `≥ 1/8`
  floor here onto the ACTUAL GROUP-target Born object `ehGroupPlusGoodPairProbBornAll` under plus no-wrap.
  No `sorry`/`admit`/`native_decide`/axioms.
-/
import FormalRV.Shor.CFS.EHDirectPlusBornFloor
import FormalRV.Audit.Gidney2025.EkeraHastadCircuit

namespace FormalRV.CFS

open scoped BigOperators
open FormalRV.QFT.TwoRegisterQFT
open FormalRV.Audit.Gidney2025.EkeraHastadCircuit (ehInput ehKernel_combine)
open FormalRV.Audit.Gidney2025.EkeraHastad (cresid)

/-! ## §1. The direct-plus integer target and circuit Born probability. -/

/-- The direct-plus EH oracle target: `e = x + y·d` (Gidney25 main.tex:832,835, `h = g^d`). -/
def ehTargetPlus (d : ℕ) : ℕ → ℕ → ℤ := fun x y => (x : ℤ) + (y : ℤ) * (d : ℤ)

/-- **The direct-plus EH circuit measurement probability** of control outcome `(j,k)`, via the target-generic
    two-register QFT model on `ehTargetPlus` and the plus value range `ehEPlus`. -/
noncomputable def ehCircuitMeasProbPlus (ℓ m d j k : ℕ) : ℝ :=
  qft2MeasProb (ℓ + m) ℓ (ehInput ℓ m) (ehTargetPlus d) (EHPlusConvention.ehEPlus ℓ m d) j k

theorem ehCircuitMeasProbPlus_nonneg (ℓ m d j k : ℕ) : 0 ≤ ehCircuitMeasProbPlus ℓ m d j k :=
  qft2MeasProb_nonneg _ _ _ _ _ _ _

/-! ## §2. The amplitude identity and fibre reindex (plus). -/

/-- Singleton collapse (re-derived; the sibling's is private). -/
private theorem sum_range_int_ite {M : Type*} [AddCommMonoid M] (N : ℕ) (w : ℤ) (h : ℕ → M) :
    (∑ x ∈ Finset.range N, if (x : ℤ) = w then h x else 0)
      = if (0 ≤ w ∧ w < (N : ℤ)) then h w.toNat else 0 := by
  split_ifs with hw
  · obtain ⟨hw0, hwN⟩ := hw
    have hmem : w.toNat ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single w.toNat]
    · rw [if_pos (Int.toNat_of_nonneg hw0)]
    · intro x _ hx
      refine if_neg (fun hxw => hx ?_); omega
    · intro hcon; exact absurd hmem hcon
  · apply Finset.sum_eq_zero
    intro x hx
    refine if_neg (fun hxw => hw ?_)
    refine ⟨hxw ▸ Int.natCast_nonneg x, ?_⟩
    rw [← hxw]; exact_mod_cast Finset.mem_range.mp hx

/-- The plus circuit's per-fibre amplitude is the paper's raw amplitude (plus mirror of
    `ehCircuit_fiberAmp_eq`). -/
theorem ehCircuit_fiberAmpPlus_eq (ℓ m d j k : ℕ) (e : ℤ) :
    qft2FiberAmp (ℓ + m) ℓ (ehInput ℓ m) (ehTargetPlus d) j k e
      = (1 / (2 ^ (2 * ℓ + m) : ℂ))
          * ∑ x ∈ Finset.range (2 ^ (ℓ + m)),
              ∑ y ∈ (Finset.range (2 ^ ℓ)).filter (fun y => ehTargetPlus d x y = e),
                Complex.exp (2 * Real.pi * Complex.I * ((x : ℂ) * j + 2 ^ m * ((y : ℂ) * k))
                  / (2 ^ (ℓ + m) : ℂ)) := by
  unfold qft2FiberAmp ehInput
  have hpow : (2 : ℝ) ^ (ℓ + m) * 2 ^ ℓ = 2 ^ (2 * ℓ + m) := by rw [← pow_add]; congr 1; omega
  have hSnn : (0 : ℝ) ≤ 2 ^ (2 * ℓ + m) := by positivity
  have hpref : (1 / (Real.sqrt (2 ^ (ℓ + m) * 2 ^ ℓ) : ℂ)) * (1 / (Real.sqrt (2 ^ (2 * ℓ + m)) : ℂ))
      = 1 / (2 ^ (2 * ℓ + m) : ℂ) := by
    rw [hpow, div_mul_div_comm, one_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt hSnn]
    push_cast; ring
  rw [← hpref, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [← ehKernel_combine]; ring

/-- The plus fibre reindexing `(x,y) ↦ b` with `x = (e − b·d).toNat`, landing in `ehBePlus`. -/
theorem ehFiber_reindexPlus {M : Type*} [AddCommMonoid M] (ℓ m d : ℕ) (e : ℤ) (g : ℕ → ℕ → M) :
    (∑ x ∈ Finset.range (2 ^ (ℓ + m)),
        ∑ y ∈ (Finset.range (2 ^ ℓ)).filter (fun y => ehTargetPlus d x y = e), g x y)
      = ∑ b ∈ EHPlusConvention.ehBePlus ℓ m d e, g (e - (b : ℤ) * (d : ℤ)).toNat b := by
  simp only [ehTargetPlus, Finset.sum_filter]
  rw [Finset.sum_comm]
  unfold EHPlusConvention.ehBePlus
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have hcond : ∀ x : ℕ, ((x : ℤ) + (y : ℤ) * (d : ℤ) = e) = ((x : ℤ) = e - (y : ℤ) * (d : ℤ)) := by
    intro x; apply propext; constructor <;> intro h <;> omega
  simp only [hcond]
  rw [sum_range_int_ite (2 ^ (ℓ + m)) (e - (y : ℤ) * (d : ℤ)) (fun x => g x y)]
  have hN : (((2 ^ (ℓ + m) : ℕ)) : ℤ) = (2 : ℤ) ^ (ℓ + m) := by push_cast; ring
  rw [hN]

/-- The plus per-fibre `‖·‖²` with prefactor extracted + fibre reindexed. -/
theorem ehFiberNormSq_rawPlus (ℓ m d j k : ℕ) (e : ℤ) :
    Complex.normSq (qft2FiberAmp (ℓ + m) ℓ (ehInput ℓ m) (ehTargetPlus d) j k e)
      = (1 / (2 : ℝ) ^ (2 * (2 * ℓ + m)))
          * Complex.normSq (∑ b ∈ EHPlusConvention.ehBePlus ℓ m d e,
              Complex.exp (2 * Real.pi * Complex.I
                * ((((e - (b : ℤ) * (d : ℤ)).toNat : ℕ) : ℂ) * j + 2 ^ m * ((b : ℂ) * k))
                  / (2 ^ (ℓ + m) : ℂ))) := by
  rw [ehCircuit_fiberAmpPlus_eq,
      ehFiber_reindexPlus ℓ m d e (fun x y => Complex.exp (2 * Real.pi * Complex.I
        * ((x : ℂ) * j + 2 ^ m * ((y : ℂ) * k)) / (2 ^ (ℓ + m) : ℂ))),
      Complex.normSq_mul]
  congr 1
  rw [map_div₀, map_one, map_pow]
  rw [show Complex.normSq 2 = (4 : ℝ) by simp [Complex.normSq]; norm_num]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]

/-! ## §3. The phase-centering (the analytic core) and the circuit = expression identity. -/

private theorem exp_two_pi_int (z : ℤ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ)) = 1 := by
  rw [show (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (z : ℂ)
        = (z : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I z

private theorem normSq_exp_ofReal_mul_I (r : ℝ) :
    Complex.normSq (Complex.exp ((r : ℂ) * Complex.I)) = 1 := by
  rw [Complex.normSq_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      ← pow_two, ← pow_two]
  linarith [Real.sin_sq_add_cos_sq r]

/-- **★ The plus per-fibre phase invariance** (plus mirror of `ehPhase_normSq`): `‖∑_b e^{raw}‖² =
    ‖∑_b e^{iθ}‖²` with `c = cresid(2^m·k − d·j)`, `x = e − b·d`, `b`-part `b·(2^m·k − d·j) = b·(c + 2^{ℓ+m}·s)`. -/
theorem ehPhase_normSqPlus (ℓ m d j k : ℕ) (e : ℤ) :
    Complex.normSq (∑ b ∈ EHPlusConvention.ehBePlus ℓ m d e,
        Complex.exp (2 * Real.pi * Complex.I
          * ((((e - (b : ℤ) * (d : ℤ)).toNat : ℕ) : ℂ) * j + 2 ^ m * ((b : ℂ) * k))
            / (2 ^ (ℓ + m) : ℂ)))
      = Complex.normSq (∑ b ∈ EHPlusConvention.ehBePlus ℓ m d e,
          Complex.exp (((2 * Real.pi / (2 : ℝ) ^ (ℓ + m)) * ((b : ℝ) - (2 : ℝ) ^ (ℓ - 1))
            * ((cresid ((2 : ℤ) ^ m * k - (d : ℤ) * j) (2 ^ (ℓ + m)) : ℤ) : ℝ) : ℝ) * Complex.I)) := by
  set c := cresid ((2 : ℤ) ^ m * k - (d : ℤ) * j) (2 ^ (ℓ + m)) with hc
  obtain ⟨s, hs⟩ := @Int.dvd_self_sub_bmod ((2 : ℤ) ^ m * k - (d : ℤ) * j) (2 ^ (ℓ + m))
  have hWcastC : (2 : ℂ) ^ m * (k : ℂ) - (d : ℂ) * (j : ℂ) = (c : ℂ) + (2 : ℂ) ^ (ℓ + m) * (s : ℂ) := by
    have hcb : Int.bmod ((2 : ℤ) ^ m * k - (d : ℤ) * j) (2 ^ (ℓ + m)) = c := rfl
    rw [hcb] at hs
    have hR : ((((2 : ℤ) ^ m * k - (d : ℤ) * j) - c : ℤ) : ℂ)
        = (((2 ^ (ℓ + m) : ℕ) : ℤ) : ℂ) * (s : ℂ) := by
      exact_mod_cast congrArg (fun z : ℤ => (z : ℂ)) hs
    push_cast at hR
    linear_combination hR
  have hper : ∀ b ∈ EHPlusConvention.ehBePlus ℓ m d e,
      Complex.exp (2 * Real.pi * Complex.I
          * ((((e - (b : ℤ) * (d : ℤ)).toNat : ℕ) : ℂ) * j + 2 ^ m * ((b : ℂ) * k))
            / (2 ^ (ℓ + m) : ℂ))
        = Complex.exp ((2 * Real.pi * ((e : ℝ) * j + (2 : ℝ) ^ (ℓ - 1) * (c : ℝ)) / (2 : ℝ) ^ (ℓ + m) : ℝ)
              * Complex.I)
          * Complex.exp (((2 * Real.pi / (2 : ℝ) ^ (ℓ + m)) * ((b : ℝ) - (2 : ℝ) ^ (ℓ - 1))
              * ((c : ℤ) : ℝ) : ℝ) * Complex.I) := by
    intro b hb
    have hb0 : (0 : ℤ) ≤ e - (b : ℤ) * (d : ℤ) := (Finset.mem_filter.mp hb).2.1
    have htoNatC : (((e - (b : ℤ) * (d : ℤ)).toNat : ℕ) : ℂ) = (e : ℂ) - (b : ℂ) * (d : ℂ) := by
      have h1 : ((e - (b : ℤ) * (d : ℤ)).toNat : ℤ) = e - (b : ℤ) * (d : ℤ) := Int.toNat_of_nonneg hb0
      calc (((e - (b : ℤ) * (d : ℤ)).toNat : ℕ) : ℂ)
          = (((e - (b : ℤ) * (d : ℤ)).toNat : ℤ) : ℂ) := by push_cast; ring
        _ = ((e - (b : ℤ) * (d : ℤ) : ℤ) : ℂ) := by rw [h1]
        _ = (e : ℂ) - (b : ℂ) * (d : ℂ) := by push_cast; ring
    rw [← Complex.exp_add]
    have key : 2 * Real.pi * Complex.I
          * ((((e - (b : ℤ) * (d : ℤ)).toNat : ℕ) : ℂ) * j + 2 ^ m * ((b : ℂ) * k))
            / (2 ^ (ℓ + m) : ℂ)
        = ((2 * Real.pi * ((e : ℝ) * j + (2 : ℝ) ^ (ℓ - 1) * (c : ℝ)) / (2 : ℝ) ^ (ℓ + m) : ℝ) : ℂ)
              * Complex.I
            + ((2 * Real.pi / (2 : ℝ) ^ (ℓ + m)) * ((b : ℝ) - (2 : ℝ) ^ (ℓ - 1)) * ((c : ℤ) : ℝ) : ℝ)
              * Complex.I
          + 2 * Real.pi * Complex.I * (((b : ℤ) * s : ℤ) : ℂ) := by
      rw [htoNatC]
      rw [show ((e : ℂ) - (b : ℂ) * (d : ℂ)) * (j : ℂ) + (2 : ℂ) ^ m * ((b : ℂ) * (k : ℂ))
            = (e : ℂ) * j + (b : ℂ) * ((2 : ℂ) ^ m * (k : ℂ) - (d : ℂ) * (j : ℂ)) by ring]
      rw [hWcastC]
      have h2r : ((2 : ℝ) ^ (ℓ + m) : ℂ) ≠ 0 := by push_cast; exact pow_ne_zero _ (by norm_num)
      push_cast
      field_simp
      ring
    rw [key, Complex.exp_add, exp_two_pi_int, mul_one]
  rw [Finset.sum_congr rfl hper, ← Finset.mul_sum, Complex.normSq_mul,
      normSq_exp_ofReal_mul_I, one_mul]

/-- **★★★ THE DIRECT-PLUS CIRCUIT BORN = EXPRESSION.**  The genuine two-register QFT Born probability of the
    plus EH circuit (`ehCircuitMeasProbPlus`, a `qft2MeasProb`) EQUALS the analysed direct-plus expression
    `ehProbPlus` (= `ehPlusLemma7Expr` at the plus residue).  Plus mirror of `ehCircuitMeasProb_eq_ehProb`. -/
theorem ehCircuitMeasProbPlus_eq_ehProbPlus (ℓ m d j k : ℕ) :
    ehCircuitMeasProbPlus ℓ m d j k = ehProbPlus ℓ m d j k := by
  unfold ehCircuitMeasProbPlus ehProbPlus ehPlusLemma7Expr qft2MeasProb
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [ehFiberNormSq_rawPlus, ehPhase_normSqPlus]
  simp only [cresid]

/-! ## §4. The `≥ 1/8` good-outcome floor on the CONCRETE circuit Born object. -/

/-- **★★★ DIRECT-PLUS CIRCUIT BORN FLOOR (`≥ 1/8`).**  On the CONCRETE two-register QFT circuit Born
    probability `ehCircuitMeasProbPlus` (NOT an expression, NOT a free real): the good-outcome sum is `≥ 1/8`.
    Combines `ehCircuitMeasProbPlus_eq_ehProbPlus` (Born = expression) with the proven integer-model floor
    `ehPlusIntegerModelGoodProb_ge_eighth`.  The plus analogue of `ehCircuit_per_run_ge_eighth`. -/
theorem ehCircuitPlus_per_run_ge_eighth (ℓ m d : ℕ) (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hd0 : 0 < d)
    (hdlt : d < 2 ^ m) :
    (1 / 8 : ℝ) ≤ ∑ j ∈ ehCfsGoodOutcomesPlus ℓ m d,
        ehCircuitMeasProbPlus ℓ m d j (kPairPlus ℓ m d j) := by
  rw [Finset.sum_congr rfl (fun j _ => ehCircuitMeasProbPlus_eq_ehProbPlus ℓ m d j (kPairPlus ℓ m d j))]
  exact ehPlusIntegerModelGoodProb_ge_eighth ℓ m d hℓ hm hd0 hdlt

/-- **The ALL-PAIR direct-plus ideal circuit good event** — sum over ALL `EHGoodPairPlus` pairs `(j,k)` of the
    concrete circuit Born `ehCircuitMeasProbPlus` (the SAME shape as the actual welded `ehWeldedGoodPairProbPlus`,
    NO chosen-`k`). -/
noncomputable def ehCircuitPlusGoodPairProbAll (ℓ m d : ℕ) : ℝ :=
  ∑ j : Fin (2 ^ (ℓ + m)), ∑ k : Fin (2 ^ ℓ),
    if EHGoodPairPlus ℓ m d j.val k.val then ehCircuitMeasProbPlus ℓ m d j.val k.val else 0

/-- **★★★ ALL-PAIR direct-plus circuit Born floor (`≥ 1/8`).**  The `≥ 1/8` floor on the all-pair good event
    (welded-marginal shape, no chosen-`k`), from `ehCircuitPlus_per_run_ge_eighth` by nonnegativity (each
    good `j`'s chosen-`k` term is `≤` its full inner sum, and the good outcomes are a subset of all `j`). -/
theorem ehCircuitPlusGoodPairProbAll_ge_eighth (ℓ m d : ℕ) (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hd0 : 0 < d)
    (hdlt : d < 2 ^ m) : (1 / 8 : ℝ) ≤ ehCircuitPlusGoodPairProbAll ℓ m d := by
  refine le_trans (ehCircuitPlus_per_run_ge_eighth ℓ m d hℓ hm hd0 hdlt) ?_
  have hnn : ∀ (a : ℕ) (k : Fin (2 ^ ℓ)),
      0 ≤ (if EHGoodPairPlus ℓ m d a k.val then ehCircuitMeasProbPlus ℓ m d a k.val else 0) := by
    intro a k; split_ifs
    · exact ehCircuitMeasProbPlus_nonneg _ _ _ _ _
    · exact le_refl 0
  have hstep1 : ∀ j ∈ ehCfsGoodOutcomesPlus ℓ m d,
      ehCircuitMeasProbPlus ℓ m d j (kPairPlus ℓ m d j)
        ≤ ∑ k : Fin (2 ^ ℓ),
            if EHGoodPairPlus ℓ m d j k.val then ehCircuitMeasProbPlus ℓ m d j k.val else 0 := by
    intro j hj
    have hkgood : EHGoodPairPlus ℓ m d j (kPairPlus ℓ m d j) := kPairPlus_good ℓ m d j hj
    have hklt : kPairPlus ℓ m d j < 2 ^ ℓ := by
      have hex : ∃ k : ℕ, k < 2 ^ ℓ ∧ EHGoodPairPlus ℓ m d j k := (Finset.mem_filter.mp hj).2
      unfold kPairPlus; rw [dif_pos hex]; exact hex.choose_spec.1
    have h1 := Finset.single_le_sum
      (f := fun k : Fin (2 ^ ℓ) =>
        if EHGoodPairPlus ℓ m d j k.val then ehCircuitMeasProbPlus ℓ m d j k.val else 0)
      (fun k _ => hnn j k) (Finset.mem_univ (⟨kPairPlus ℓ m d j, hklt⟩ : Fin (2 ^ ℓ)))
    simpa [hkgood] using h1
  calc ∑ j ∈ ehCfsGoodOutcomesPlus ℓ m d, ehCircuitMeasProbPlus ℓ m d j (kPairPlus ℓ m d j)
      ≤ ∑ j ∈ ehCfsGoodOutcomesPlus ℓ m d,
          ∑ k : Fin (2 ^ ℓ),
            if EHGoodPairPlus ℓ m d j k.val then ehCircuitMeasProbPlus ℓ m d j k.val else 0 :=
        Finset.sum_le_sum hstep1
    _ ≤ ∑ j ∈ Finset.range (2 ^ (ℓ + m)),
          ∑ k : Fin (2 ^ ℓ),
            if EHGoodPairPlus ℓ m d j k.val then ehCircuitMeasProbPlus ℓ m d j k.val else 0 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
          (by unfold ehCfsGoodOutcomesPlus; exact Finset.filter_subset _ _)
        intro j _ _; exact Finset.sum_nonneg (fun k _ => hnn j k)
    _ = ehCircuitPlusGoodPairProbAll ℓ m d :=
        (Fin.sum_univ_eq_sum_range (fun j => ∑ k : Fin (2 ^ ℓ),
          if EHGoodPairPlus ℓ m d j k.val then ehCircuitMeasProbPlus ℓ m d j k.val else 0)
          (2 ^ (ℓ + m))).symm

#verify_clean ehCircuitMeasProbPlus_nonneg
#verify_clean ehCircuitPlusGoodPairProbAll_ge_eighth
#verify_clean ehCircuit_fiberAmpPlus_eq
#verify_clean ehFiber_reindexPlus
#verify_clean ehFiberNormSq_rawPlus
#verify_clean ehPhase_normSqPlus
#verify_clean ehCircuitMeasProbPlus_eq_ehProbPlus
#verify_clean ehCircuitPlus_per_run_ge_eighth

end FormalRV.CFS
