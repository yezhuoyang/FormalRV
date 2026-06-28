/-
  FormalRV.Audit.GidneyEkera2021.GE2021ResourceLedger — relate the EXACT GE2021 EH semantic
  exponent-register width `ge2021_ne 2048 = 3029` to the width `n_e = 3072` (the `1.5·n` approximation)
  used by the resource/cost files (`WorkloadAssembly` uses `(n, n_e, lg n) = (2048, 3072, 11)`).

  Honest statement: the cost model `toffoliCount n n_e L = (2·n·n_e/25)·(1025/1024)·perLookupToffoli n L`
  is monotone increasing in `n_e`, and `3029 ≤ 3072`, so the resource count computed at `n_e = 3072` is a
  CONSERVATIVE UPPER BOUND for the exact GE2021 width `3029` — i.e. the published 3072-based estimate
  over-counts (never under-counts) relative to the exact semantic width.

  This does NOT claim the optimized resource weld (that the verified circuit achieves the exact 3029-width
  cost); it only certifies the published number is conservative.  The optimized resource weld remains OPEN.
-/
import FormalRV.Audit.GidneyEkera2021.GE2021Params
import FormalRV.Arithmetic.Windowed.WindowedCostModel
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.GE2021ResourceLedger

open FormalRV.Audit.GidneyEkera2021.GE2021Params (ge2021_ne)
open FormalRV.Shor.WindowedCostModel (toffoliCount lookupAdditionCount perLookupToffoli)

/-- The exact GE2021 RSA-2048 exponent width is below the resource-file width: `3029 ≤ 3072`. -/
theorem ge2021_ne_2048_le_resource_width : ge2021_ne 2048 ≤ 3072 := by decide

/-- **`toffoliCount` is monotone in the exponent width `n_e`** (for `n ≥ 0` and nonneg per-lookup cost). -/
theorem toffoliCount_mono_ne (n L ne₁ ne₂ : ℚ) (hn : 0 ≤ n)
    (hpl : 0 ≤ perLookupToffoli n L) (h : ne₁ ≤ ne₂) :
    toffoliCount n ne₁ L ≤ toffoliCount n ne₂ L := by
  unfold toffoliCount lookupAdditionCount
  apply mul_le_mul_of_nonneg_right _ hpl
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  nlinarith [hn, h]

/-- **The published 3072-width Toffoli count conservatively upper-bounds the exact GE2021 (3029) count.**
    So using `n_e = 3072` in the resource files over-estimates (never under-estimates) the cost at the exact
    semantic width `ge2021_ne 2048 = 3029`. -/
theorem ge2021_toffoli_le_resource :
    toffoliCount 2048 (ge2021_ne 2048 : ℚ) 11 ≤ toffoliCount 2048 3072 11 := by
  have hne : (ge2021_ne 2048 : ℚ) = 3029 := by
    rw [FormalRV.Audit.GidneyEkera2021.GE2021Params.ge2021_rsa2048.2.2]; norm_num
  rw [hne]
  apply toffoliCount_mono_ne 2048 11 3029 3072 (by norm_num) ?_ (by norm_num)
  unfold perLookupToffoli; norm_num

#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021ResourceLedger.ge2021_ne_2048_le_resource_width
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021ResourceLedger.toffoliCount_mono_ne
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021ResourceLedger.ge2021_toffoli_le_resource

end FormalRV.Audit.GidneyEkera2021.GE2021ResourceLedger
