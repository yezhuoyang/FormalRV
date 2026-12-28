import FormalRV.Descent.Passes.CliffordT.CliffordTDepth
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Textbook Shor: the approximation error of the logical-measurement row

This module bounds the approximation error printed in the row of the logical-measurement stage of
textbook Shor (`Textbook.qppm`, `spec program`),
`rowApproxError m = Σ i < m . Σ s < i . 3·synthEps[i - s + 2]`: the three synthesized rotations of
every controlled rotation of the inverse Fourier transform, `synthEps[e]` being the certified error
`ctDepthEps e` of a request of depth `e` (`0` up to depth 3, a certified Clifford+T word for depths
4 to 32, a dropped rotation beyond).

- `rowApproxError_le`: for every `m` the error is at most `m · 3 · C`, where `C` bounds one row of
  the triangle: the 29 certified words (`words_sum_le`, their exact rational sum is below
  `1.839·10⁻⁸`) plus all dropped rotations (`tail_sum_le`, a geometric tail below `1.463·10⁻⁹`).
- `rowApproxError_rsa2048_le`: at `m = 4096` it is at most `2.44·10⁻⁴`.

The bound replaces each row of the triangle by the full row, so it is slightly above the exact value
at this point, `2.4287·10⁻⁴` (calculated; `Resource/README.md`).
-/

namespace FormalRV.Audit.Textbook.ErrorBudget

open FormalRV.Descent.Passes.CliffordT (ctDepthEps ctDepthEps_nonneg certEps)

/-- **The approximation error the row prints** for `m` exponent qubits. -/
noncomputable def rowApproxError (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, ∑ s ∈ Finset.range i, 3 * ctDepthEps (i - s + 2)

/-- The certified error at depth `d + 3`, as a rational, for `d < 30` (depths 3 to 32). -/
def wordEps (d : ℕ) : ℚ :=
  if d = 0 then 0 else max (certEps (d + 3) false) (certEps (d + 3) true)

theorem ctDepthEps_eq_wordEps (d : ℕ) (hd : d < 30) :
    ctDepthEps (d + 3) = ((wordEps d : ℚ) : ℝ) := by
  unfold ctDepthEps wordEps
  by_cases h0 : d = 0
  · subst h0
    simp
  · have h3 : ¬ d + 3 ≤ 3 := by omega
    have h32 : d + 3 ≤ 32 := by omega
    rw [ite_eq_right h3, ite_eq_left h32, ite_eq_right h0]

/-- The 29 certified words together, exactly, in `ℚ`. -/
theorem wordEps_sum_le : ∑ d ∈ Finset.range 30, wordEps d ≤ 18390 / 10 ^ 12 := by
  decide +kernel

/-- The certified words of one full row: depths 3 to 32. -/
theorem words_sum_le : ∑ d ∈ Finset.range 30, ctDepthEps (d + 3) ≤ 18390 / 10 ^ 12 := by
  have h : ∑ d ∈ Finset.range 30, ctDepthEps (d + 3)
      = (((∑ d ∈ Finset.range 30, wordEps d : ℚ)) : ℝ) := by
    rw [Rat.cast_sum]
    exact Finset.sum_congr rfl (fun d hd => ctDepthEps_eq_wordEps d (Finset.mem_range.mp hd))
  rw [h]
  have h1 : (((∑ d ∈ Finset.range 30, wordEps d : ℚ)) : ℝ) ≤ ((18390 / 10 ^ 12 : ℚ) : ℝ) :=
    Rat.cast_le.mpr wordEps_sum_le
  have h2 : ((18390 / 10 ^ 12 : ℚ) : ℝ) = 18390 / 10 ^ 12 := by norm_num
  rw [h2] at h1
  exact h1

/-- A dropped rotation of depth `e ≥ 33` costs at most `6.2832 / 2^e`. -/
theorem ctDepthEps_tail_le (e : ℕ) (he : 33 ≤ e) :
    ctDepthEps e ≤ 62832 / 10000 * (1 / 2) ^ e := by
  have h3 : ¬ e ≤ 3 := by omega
  have h32 : ¬ e ≤ 32 := by omega
  unfold ctDepthEps
  rw [ite_eq_right h3, ite_eq_right h32]
  have hpow : (2 : ℝ) ^ 33 ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) he
  have h33 : (2 : ℝ) ^ 33 = 8589934592 := by norm_num
  rw [h33] at hpow
  have hpos : (0 : ℝ) < 2 ^ e := by positivity
  have hpi : Real.pi < 3.141593 := Real.pi_lt_d6
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hx0 : 0 ≤ Real.pi / 2 ^ e := by positivity
  have hx : Real.pi / 2 ^ e ≤ 1 / 10 ^ 9 := by
    rw [div_le_iff₀ hpos]
    linarith
  have hinv : (1 / 2 : ℝ) ^ e = 1 / 2 ^ e := by
    rw [one_div, inv_pow, one_div]
  calc 2 * (Real.pi / 2 ^ e) * (Real.pi / 2 ^ e + 1)
      ≤ 2 * (Real.pi / 2 ^ e) * (1 / 10 ^ 9 + 1) := by gcongr
    _ = (2 * (1 / 10 ^ 9 + 1) * Real.pi) * (1 / 2 ^ e) := by ring
    _ ≤ 62832 / 10000 * (1 / 2 ^ e) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
    _ = 62832 / 10000 * (1 / 2) ^ e := by rw [hinv]

/-- All dropped rotations of one row, whatever its length: a geometric tail. -/
theorem tail_sum_le (i : ℕ) :
    ∑ d ∈ Finset.Ico 30 i, ctDepthEps (d + 3) ≤ 62832 / 10000 * (1 / 2) ^ 32 := by
  calc ∑ d ∈ Finset.Ico 30 i, ctDepthEps (d + 3)
      ≤ ∑ d ∈ Finset.Ico 30 i, 62832 / 10000 * (1 / 2 : ℝ) ^ (d + 3) :=
        Finset.sum_le_sum (fun d hd =>
          ctDepthEps_tail_le (d + 3) (by have := (Finset.mem_Ico.mp hd).1; omega))
    _ = ∑ k ∈ Finset.range (i - 30), 62832 / 10000 * (1 / 2 : ℝ) ^ (30 + k + 3) := by
        rw [Finset.sum_Ico_eq_sum_range]
    _ = 62832 / 10000 * (1 / 2) ^ 33 * ∑ k ∈ Finset.range (i - 30), (1 / 2 : ℝ) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [show 30 + k + 3 = 33 + k by omega, pow_add]
        ring
    _ ≤ 62832 / 10000 * (1 / 2) ^ 33 * 2 :=
        mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
    _ = 62832 / 10000 * (1 / 2) ^ 32 := by norm_num

/-- One row of the triangle, read by distance: `Σ s < i . eps(i - s + 2) = Σ d < i . eps(d + 3)`. -/
theorem inner_reflect (i : ℕ) :
    ∑ s ∈ Finset.range i, ctDepthEps (i - s + 2) = ∑ d ∈ Finset.range i, ctDepthEps (d + 3) := by
  refine Eq.trans (Finset.sum_congr rfl (fun s hs => ?_))
    (Finset.sum_range_reflect (fun d => ctDepthEps (d + 3)) i)
  have hs' := Finset.mem_range.mp hs
  show ctDepthEps (i - s + 2) = ctDepthEps (i - 1 - s + 3)
  congr 1
  omega

/-- **One row of the triangle costs at most the full row**: the certified words and the
geometric tail. -/
theorem inner_sum_le (i : ℕ) :
    ∑ d ∈ Finset.range i, ctDepthEps (d + 3)
      ≤ 18390 / 10 ^ 12 + 62832 / 10000 * (1 / 2) ^ 32 := by
  have hnn : ∀ d, 0 ≤ ctDepthEps (d + 3) := fun d => ctDepthEps_nonneg _
  have h2 := words_sum_le
  by_cases hi : i ≤ 30
  · have h1 : ∑ d ∈ Finset.range i, ctDepthEps (d + 3)
        ≤ ∑ d ∈ Finset.range 30, ctDepthEps (d + 3) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi) (fun d _ _ => hnn d)
    have h3 : (0 : ℝ) ≤ 62832 / 10000 * (1 / 2) ^ 32 := by positivity
    linarith
  · have hsplit : ∑ d ∈ Finset.range 30, ctDepthEps (d + 3)
        + ∑ d ∈ Finset.Ico 30 i, ctDepthEps (d + 3)
        = ∑ d ∈ Finset.range i, ctDepthEps (d + 3) :=
      Finset.sum_range_add_sum_Ico _ (by omega)
    have h3 := tail_sum_le i
    linarith

/-- **The approximation error of the row, for every `m`.** -/
theorem rowApproxError_le (m : ℕ) :
    rowApproxError m
      ≤ (m : ℝ) * (3 * (18390 / 10 ^ 12 + 62832 / 10000 * (1 / 2) ^ 32)) := by
  unfold rowApproxError
  have h : ∀ i ∈ Finset.range m, ∑ s ∈ Finset.range i, 3 * ctDepthEps (i - s + 2)
      ≤ 3 * (18390 / 10 ^ 12 + 62832 / 10000 * (1 / 2) ^ 32) := by
    intro i _
    rw [← Finset.mul_sum, inner_reflect]
    exact mul_le_mul_of_nonneg_left (inner_sum_le i) (by norm_num)
  calc ∑ i ∈ Finset.range m, ∑ s ∈ Finset.range i, 3 * ctDepthEps (i - s + 2)
      ≤ ∑ _i ∈ Finset.range m, 3 * (18390 / 10 ^ 12 + 62832 / 10000 * (1 / 2) ^ 32) :=
        Finset.sum_le_sum h
    _ = (m : ℝ) * (3 * (18390 / 10 ^ 12 + 62832 / 10000 * (1 / 2) ^ 32)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The approximation error grows with the number of exponent qubits. -/
theorem rowApproxError_mono {m n : ℕ} (h : m ≤ n) : rowApproxError m ≤ rowApproxError n := by
  unfold rowApproxError
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun i _ _ ↦
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (by norm_num) (ctDepthEps_nonneg _))

/-- **At the RSA-2048 point (`m = 4096`) the approximation error is at most `2.44·10⁻⁴`.** -/
theorem rowApproxError_rsa2048_le : rowApproxError 4096 ≤ 244 / 1000000 := by
  have h := rowApproxError_le 4096
  have hnum : ((4096 : ℕ) : ℝ) * (3 * (18390 / 10 ^ 12 + 62832 / 10000 * (1 / 2) ^ 32))
      ≤ 244 / 1000000 := by norm_num
  exact le_trans h hnum

end FormalRV.Audit.Textbook.ErrorBudget
