/-
  FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess — Round 46: specialize the Round-45 group-fibre good
  transfer toward the EH ≥ 1/8 success ledger.

  Round 45 (`adapter_post_qft_group_fibre_good_transfer`) proved: physical good probability of the LITERAL
  folded two-base oracle + real bit-reversal adapter + coherent QFT is `≥` the group-fibre good probability
  minus the Round-44 error, under the single coefficient normalization `∑ₓ∑ᵧ ‖c x y‖² ≤ 1`.

  This file supplies the EH-side ingredients: the EH uniform input `ehInput` is exactly L²-normalized
  (`ehInput_normSq_sum_eq_one`), so it satisfies the Round-45 `hcnorm` hypothesis; and the EH ≥ 1/8 per-run
  success `∑_{goodOutcomes} groupGoodMeasProb S ≥ 1/8` is available from `EHNoWrap` (GE2021's `ℓ = m − 20`)
  via the already-proven `GroupDominatesEhProb_of_noWrap`.

  HONEST SCOPE: coherent-QFT semantic correctness only.  No resource counting.  The remaining gap to a fully
  welded physical `≥ 1/8 − error` capstone is the WIDTH/dimT alignment between Round-45's fibre widths
  (`nE1·wE`, `nE2·wE`, `eBaseDefault`) and the EH setting's (`ℓ+m`, `ℓ`, `bits`) — a Fin-type dimension cast,
  documented theorem-shaped below.  Kernel-clean; no `sorry`/`native_decide`/new axioms.
-/
import FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter
import FormalRV.Audit.Gidney2025.EkeraHastadCircuit
import FormalRV.Audit.Gidney2025.EkeraEndToEnd
import FormalRV.Audit.GidneyEkera2021.EHNoWrapReindex

namespace FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess

open FormalRV.Audit.Gidney2025.EkeraHastadCircuit (ehInput)
open FormalRV.QFT.TwoRegisterQFT (fiberCtrl)
open FormalRV.Audit.Gidney2025.EkeraEndToEnd (goodOutcomes)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld
  (EHWeldSetting EHNoWrap groupGoodMeasProb faithfulEH_group_per_run_ge_eighth_of_domination)
open FormalRV.Audit.GidneyEkera2021.EHNoWrapReindex (GroupDominatesEhProb_of_noWrap)

/-- **★ The uniform two-register amplitude is L²-normalized.**  `∑_{x<2^A} ∑_{y<2^B} ‖1/√(2^(A+B))‖² =
    2^A·2^B·(1/2^(A+B)) = 1`.  The generic form behind `ehInput`'s normalization. -/
theorem uniform_coeff_normSq_sum (A B : Nat) :
    (∑ _x ∈ Finset.range (2 ^ A), ∑ _y ∈ Finset.range (2 ^ B),
        Complex.normSq ((1 / (Real.sqrt (2 ^ (A + B)) : ℂ)))) = 1 := by
  have hns : Complex.normSq ((1 / (Real.sqrt (2 ^ (A + B)) : ℂ))) = 1 / (2 : ℝ) ^ (A + B) := by
    rw [map_div₀, Complex.normSq_one, Complex.normSq_ofReal, Real.mul_self_sqrt (by positivity)]
  simp only [hns, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [pow_add]
  field_simp

/-- **★★ Round 46 — the EH uniform input satisfies the Round-45 normalization hypothesis.**  For the EH
    coefficient table `ehInput ℓ m` (uniform amplitude `1/√(2^(2ℓ+m))`), the two-register mass over the
    control ranges `[0,2^(ℓ+m)) × [0,2^ℓ)` is exactly `1`.  This is precisely `hcnorm` (with equality) for
    the specialization `c := ehInput ℓ m`, `nE1·wE = ℓ+m`, `nE2·wE = ℓ`. -/
theorem ehInput_normSq_sum_eq_one (ℓ m : Nat) :
    (∑ x ∈ Finset.range (2 ^ (ℓ + m)), ∑ y ∈ Finset.range (2 ^ ℓ),
        Complex.normSq (ehInput ℓ m x y)) = 1 := by
  have hexp : 2 * ℓ + m = (ℓ + m) + ℓ := by ring
  simp only [ehInput, hexp]
  exact uniform_coeff_normSq_sum (ℓ + m) ℓ

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.uniform_coeff_normSq_sum
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.ehInput_normSq_sum_eq_one

/-- **★★ Round 46 — the EH group-fibre good probability meets `≥ 1/8` under `EHNoWrap`.**  Packages the
    paper-faithful GE2021 RSA success floor (`ℓ = m − 20` makes `EHNoWrap` satisfiable): the already-proven
    `GroupDominatesEhProb_of_noWrap` discharges `GroupDominatesEhProb`, and
    `faithfulEH_group_per_run_ge_eighth_of_domination` lifts it to the per-run `≥ 1/8` on the SUMMED
    group-fibre probability `∑_{goodOutcomes} groupGoodMeasProb`.  This is the group-fibre lower bound that
    the Round-45 physical transfer (`adapter_post_qft_group_fibre_good_transfer`) subtracts its error from —
    once the width/dimT alignment bridge (see ledger blocker) welds the two group-fibre sums. -/
theorem eh_group_fibre_good_sum_ge_eighth_of_noWrap (S : EHWeldSetting) (hnw : EHNoWrap S) :
    (1 / 8 : ℝ) ≤ ∑ j ∈ goodOutcomes S.ℓ S.m S.d, groupGoodMeasProb S j :=
  faithfulEH_group_per_run_ge_eighth_of_domination S (GroupDominatesEhProb_of_noWrap S hnw)

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.eh_group_fibre_good_sum_ge_eighth_of_noWrap

/-- **★★ Round 46 — the group-fibre sum is invariant under the width/dimT ALIGNMENT.**  The exact-width bridge
    (reviewer Deliverable B): Round-45's fibre widths `(a, b, t)` and the EH setting's `(ℓ+m, ℓ, bits)` give the
    SAME group-fibre sum when the widths agree and the control outcomes have equal numeric value.  Proved by
    `subst` on the (fresh, local) primed widths, then `Fin.ext` on the control index — NO heavy cast algebra. -/
theorem groupFibre_width_bridge (a b t : Nat) (c : ℕ → ℕ → ℂ) (tgt : ℕ → ℕ → ℕ)
    (P : Fin (2 ^ (a + b))) (a' b' t' : Nat) (ha : a' = a) (hb : b' = b) (ht : t' = t)
    (P' : Fin (2 ^ (a' + b'))) (hP : (P' : ℕ) = (P : ℕ)) :
    (∑ I : Fin (2 ^ t'), Complex.normSq (fiberCtrl a' b' t' c tgt I P' 0))
      = ∑ I : Fin (2 ^ t), Complex.normSq (fiberCtrl a b t c tgt I P 0) := by
  subst ha; subst hb; subst ht
  rw [show P' = P from Fin.ext hP]

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.groupFibre_width_bridge

end FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess
