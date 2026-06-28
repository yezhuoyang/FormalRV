/-
  FormalRV.Audit.GidneyEkera2021.GE2021Params — paper-faithful GE2021 RSA Ekerå–Håstad parameters.

  GE2021's ancillary cost estimator (Library/1905.09749/source/anc/estimate_costs.py, line ~450) sets, for
  an `n`-bit RSA modulus:

      delta = 20,   m = ceil(n/2) - 1,   ℓ = m - delta,   n_e = m + 2·ℓ

  with the comment "Required to respect assumptions in the analysis" — i.e. `ℓ = m - 20` (NOT `ℓ = m`) is
  chosen so the Ekerå–Håstad no-wrap / order-size condition (1702.00249 l.453, `2^(ℓ+m) + 2^ℓ·d ≤ r`) can
  hold.  The earlier `EHWeldSetting.h_ge : ℓ = m` field was therefore NOT paper-faithful and has been removed
  (`ℓ = m` makes no-wrap impossible — `ge2021_rsa_no_wrap_incompatible`).

  For `n = 2048` this gives `n_e = 3029` (the exact total exponent-register width), NOT `1.5·n = 3072`
  (which is only the asymptotic approximation).
-/
import Mathlib
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.GE2021Params

/-- GE2021 RSA offset: `delta = 20`. -/
def ge2021_delta : ℕ := 20

/-- GE2021 RSA second-register width: `m = ⌈n/2⌉ - 1` (here `⌈n/2⌉ = (n+1)/2`). -/
def ge2021_m (n : ℕ) : ℕ := (n + 1) / 2 - 1

/-- GE2021 RSA first-register-offset width: `ℓ = m - 20` (the paper-faithful relation, NOT `ℓ = m`). -/
def ge2021_ell (n : ℕ) : ℕ := ge2021_m n - ge2021_delta

/-- GE2021 RSA total exponent-register width `n_e = m + 2·ℓ`. -/
def ge2021_ne (n : ℕ) : ℕ := ge2021_m n + 2 * ge2021_ell n

/-- For `n = 2048`: `m = 1023`, `ℓ = 1003`, `n_e = 3029` (exact) — NOT `1.5·n = 3072` (approximation). -/
theorem ge2021_rsa2048 :
    ge2021_m 2048 = 1023 ∧ ge2021_ell 2048 = 1003 ∧ ge2021_ne 2048 = 3029 := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

/-- The exact GE2021 RSA width `n_e = 3029` is strictly below the `1.5·n = 3072` approximation. -/
theorem ge2021_ne_2048_lt_three_halves_n : ge2021_ne 2048 < 3 * 2048 / 2 := by decide

/-- Paper-faithful relation: GE2021 RSA uses `ℓ = m - 20`, so `ℓ ≠ m` whenever `m > 0`. -/
theorem ge2021_ell_ne_m (n : ℕ) (hm : 0 < ge2021_m n) : ge2021_ell n ≠ ge2021_m n := by
  unfold ge2021_ell ge2021_delta; omega

#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021Params.ge2021_rsa2048
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021Params.ge2021_ne_2048_lt_three_halves_n
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021Params.ge2021_ell_ne_m

end FormalRV.Audit.GidneyEkera2021.GE2021Params
