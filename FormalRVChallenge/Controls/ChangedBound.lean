import FormalRV.QPE.QPEAmplitude

/-!
# Control: a statement that the library does not prove

The peak bound of phase estimation with `5/π²` in place of `4/π²`. `lake comparator --config
FormalRVChallenge/Controls/ChangedBound.json` judges it against `FormalRVChallenge.Proofs.Core` and must
reject it: the statement here is not the one proved there.
-/

set_option warn.sorry false

namespace FormalRV.Headline

open FormalRV.Framework

theorem qpe_prob_peak_bound (m y : ℕ) (θ : ℝ) (hφ : |qpe_phase_discrepancy m y θ| ≤ 1 / 2) :
    qpe_prob m y θ ≥ 5 / Real.pi ^ 2 := sorry

end FormalRV.Headline
