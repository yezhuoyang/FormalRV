import FormalRV.Arithmetic.Windowed.WindowedCostModel
import FormalRV.Verifier.ProofGate

/-!
# Zhou et al. 2025: the CCZ count against the paper's own accounting

Zhou et al. (arXiv:2505.15907v1) state that factoring "requires `3 × 10⁹` CCZ gates" and set the
per-CCZ error target `1.6 × 10⁻¹¹` from a 5% budget (Sec. 3.6). Their arithmetic is the Gidney–Ekerå
windowed construction at Table II's `w_exp = 3`, `w_mul = 4`, `r_sep = 96`, `r_pad = 43`, with the
Cuccaro adder whose MAJ and UMA blocks "each use one Toffoli gate" (Sec. 3.7), and they report
"around `1.07 × 10⁶` lookup-additions" (Sec. 4.2).

These theorems are rational arithmetic on stated values and on Gidney–Ekerå's printed formulas
(`FormalRV.Shor.WindowedCostModel`). They are not a count of a compiled circuit; the count of the
authored source is `Resource/Logical/ToffoliCount.lean`. No `sorry`, no `axiom`, no `native_decide`.
-/

namespace FormalRV.Audit.Zhou2025.PaperModel

open FormalRV.Shor.WindowedCostModel

/-- The paper's own lookup-addition count with the adder's two Toffolis per bit (one in MAJ, one
in UMA, Sec. 3.7) already needs more than the stated `3 × 10⁹` CCZ states, before any lookup,
unlookup or runway padding is counted. -/
theorem stated_additions_need_more_than_stated_ccz :
    (3 : ℚ) * 10 ^ 9 < (107 / 100 * 10 ^ 6) * (2 * 2048) := by
  norm_num

/-- Gidney–Ekerå's printed accounting at Table II's parameters and the Ekerå–Håstad exponent
length `n_e = 3029` (the paper names the variant, not `n_e`): `145016694784 / 27 ≈ 5.371 × 10⁹`. -/
theorem printed_accounting_at_table_two :
    toffoliCountAt 3 4 96 2048 3029 43 = 145016694784 / 27 := by
  unfold toffoliCountAt lookupAdditionCountAt perLookupToffoliAt
  norm_num

/-- That accounting is above the stated count by more than 79%. -/
theorem printed_accounting_exceeds_stated :
    (179 / 100 : ℚ) * (3 * 10 ^ 9) < toffoliCountAt 3 4 96 2048 3029 43 := by
  rw [printed_accounting_at_table_two]; norm_num

/-- The stated per-CCZ target was set from the stated count: `0.05 / (3 × 10⁹) ≥ 1.6 × 10⁻¹¹`. -/
theorem stated_target_follows_from_stated_count :
    (16 : ℚ) / 10 ^ 12 ≤ (5 / 100) / (3 * 10 ^ 9) := by
  norm_num

/-- At the stated per-CCZ error `1.6 × 10⁻¹¹`, the printed accounting's CCZ count spends more than
8.5% on distillation error, above the 5% budget the target was chosen for. -/
theorem stated_target_misses_budget_under_printed_accounting :
    (85 / 1000 : ℚ) < (16 / 10 ^ 12) * toffoliCountAt 3 4 96 2048 3029 43 := by
  rw [printed_accounting_at_table_two]; norm_num

/-- Even the paper's own lookup-addition count with only the adder's Toffolis spends more than
the 5% budget at the stated target: `1.07 × 10⁶ · 4096 · 1.6 × 10⁻¹¹ > 0.07`. -/
theorem stated_target_misses_budget_under_stated_additions :
    (7 / 100 : ℚ) < (16 / 10 ^ 12) * ((107 / 100 * 10 ^ 6) * (2 * 2048)) := by
  norm_num

/-- The runtime the paper reports is its stated count times its stated stage times:
`1.07 × 10⁶ · (0.17 + 0.28) s = 481,500 s ≈ 5.573 days`. -/
theorem stated_runtime :
    (107 / 100 * 10 ^ 6 : ℚ) * (17 / 100 + 28 / 100) = 481500
      ∧ (481500 : ℚ) / 86400 < 5574 / 1000 := by
  norm_num

/-- The addition time is the reaction-limited Cuccaro chain of one runway piece: `2·(96 + 43) − 1`
Toffolis at the 1 ms reaction time is `0.277 s`, the stated `0.28 s` rounded. -/
theorem stated_addition_time_is_one_piece :
    ((2 * (96 + 43) - 1 : ℕ) : ℚ) * (1 / 1000) = 277 / 1000 := by
  norm_num

/-- The lookup time `0.17 s` is not the reaction-limited unary iteration over `2^7 − 1 = 127`
Toffolis (`0.127 s`); the paper does not give the remaining `43 ms`. -/
theorem stated_lookup_time_exceeds_reaction_limit :
    ((2 ^ 7 - 1 : ℕ) : ℚ) * (1 / 1000) + 43 / 1000 = 17 / 100 := by
  norm_num

#verify_clean stated_additions_need_more_than_stated_ccz
#verify_clean printed_accounting_at_table_two
#verify_clean printed_accounting_exceeds_stated
#verify_clean stated_target_follows_from_stated_count
#verify_clean stated_target_misses_budget_under_printed_accounting
#verify_clean stated_target_misses_budget_under_stated_additions
#verify_clean stated_runtime
#verify_clean stated_addition_time_is_one_piece
#verify_clean stated_lookup_time_exceeds_reaction_limit

end FormalRV.Audit.Zhou2025.PaperModel
