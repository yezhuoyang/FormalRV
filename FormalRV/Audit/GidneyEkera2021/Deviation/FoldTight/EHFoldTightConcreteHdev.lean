/-
  FormalRV.Audit.GidneyEkera2021.EHFoldTightConcreteHdev — the DERIVED numeric bridge: the two-base tight
  bound clears GE2021's `hdev` at the exact `cm = 43`.
  ════════════════════════════════════════════════════════════════════════════════════════════════════

  `EHFoldTightConcreteCapstone.ehTwoBaseWindowedInPlaceReducedFoldAtMul_pmDist_le_tight` gives, on the REAL
  two-base correctness object, the TIGHT √-of-SUM bound
    `pmDist … ≤ √(4·((nY+nX)·((∑ₓ∑ᵧ‖c x y‖²)·(2·mulNumWin/2^cm))))`.
  At GE2021's parameters (`nY+nX = 607`, `cm = 43`, `mulNumWin = M ≤ 4096`) and normalized coefficients
  (`∑ₓ∑ᵧ‖c x y‖² = S ≤ 1`), this value is
    `√(4·(607·(S·(2·M/2^43))))  ≤  4·√((2·607·M)/2^43)`   (since `S ≤ 1`),
  which is EXACTLY the hypothesis shape of `EHResourceSeparatingMass.hdev_tight_ge2021_clears_param`.  Feeding
  it DERIVES the separating-mass threshold `2·dev < (1/2)·(1/8)²` — i.e. GE2021's `hdev` clears at the exact
  `cm ≈ 43.6` on the REAL two-base circuit, modulo `FoldFramePreserved` alone.

  This is the clean shared lemma the physical-capstone track consumes to swap the loose bound for the tight one
  (that swap stays in the capstone track — not done here).  `EHResourceSeparatingMass` is imported READ-ONLY
  and NOT edited.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.Deviation.FoldTight.EHFoldTightConcreteCapstone
import FormalRV.Audit.GidneyEkera2021.Deviation.Resource.EHResourceSeparatingMass
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHFoldTightConcreteHdev

open FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass (hdev_tight_ge2021_clears_param)

/-- **★★★ The TWO-BASE tight bound CLEARS GE2021's `hdev` at the exact `cm = 43` (DERIVED, mulNumWin-robust).**
    Any deviation `dev` bounded by the two-base tight-bound value at GE2021's parameters (`nY+nX = 607`,
    `cm = 43`, `mulNumWin = M ≤ 4096`, normalized coefficients `S = ∑ₓ∑ᵧ‖c x y‖² ≤ 1`) satisfies the
    separating-mass threshold `2·dev < (1/2)·(1/8)²`.  DERIVED — not asserted — by
    `hdev_tight_ge2021_clears_param`, since `√(4·(607·(S·(2M/2^43)))) ≤ 4·√((2·607·M)/2^43)` for `S ≤ 1`. -/
theorem ehTwoBase_tight_dev_clears_hdev_ge2021 (M : ℕ) (hM : M ≤ 4096) (S dev : ℝ)
    (hS1 : S ≤ 1)
    (hdev : dev ≤ Real.sqrt (4 * ((607 : ℝ) * (S * (2 * (M : ℝ) / 2 ^ 43))))) :
    (2 : ℝ) * dev < (1 / 2 : ℝ) * (1 / 8) ^ 2 := by
  apply hdev_tight_ge2021_clears_param M hM dev
  refine le_trans hdev ?_
  have hX : (0 : ℝ) ≤ 2 * (M : ℝ) / 2 ^ 43 := by positivity
  have hSX : S * (2 * (M : ℝ) / 2 ^ 43) ≤ 1 * (2 * (M : ℝ) / 2 ^ 43) :=
    mul_le_mul_of_nonneg_right hS1 hX
  have h16 : (4 : ℝ) * ((607 : ℝ) * (S * (2 * (M : ℝ) / 2 ^ 43)))
      ≤ (4 : ℝ) ^ 2 * ((2 * 607 * (M : ℝ)) / 2 ^ 43) := by
    nlinarith [hSX, hX]
  calc Real.sqrt (4 * ((607 : ℝ) * (S * (2 * (M : ℝ) / 2 ^ 43))))
      ≤ Real.sqrt ((4 : ℝ) ^ 2 * ((2 * 607 * (M : ℝ)) / 2 ^ 43)) := Real.sqrt_le_sqrt h16
    _ = 4 * Real.sqrt ((2 * 607 * (M : ℝ)) / 2 ^ 43) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

#verify_clean
  FormalRV.Audit.GidneyEkera2021.EHFoldTightConcreteHdev.ehTwoBase_tight_dev_clears_hdev_ge2021

end FormalRV.Audit.GidneyEkera2021.EHFoldTightConcreteHdev
