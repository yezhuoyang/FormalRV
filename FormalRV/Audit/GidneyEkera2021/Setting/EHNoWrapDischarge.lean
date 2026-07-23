/-
  FormalRV.Audit.GidneyEkera2021.EHNoWrapDischarge
  ════════════════════════════════════════════════════════════════════════════
  Discharging `EHNoWrap` into a legible LOWER BOUND on the multiplicative order.

  `EHNoWrap S` (EkeraHastadFaithfulOracleWeld.lean:434) is `2^(ℓ+m) + 2^ℓ·d ≤ r` — the one analytic
  hypothesis on every GE2021 capstone (the Ekerå–Håstad no-wrap condition).  Here we turn it from an opaque
  condition into a minimal, legible LOWER BOUND on `g`'s multiplicative order `r`:

  - (A) MINIMAL: from `d < 2^m` (`S.h_dlt`) alone, `2^ℓ·d < 2^(ℓ+m)`, so `2^(ℓ+m) + 2^ℓ·d < 2^(ℓ+m+1)`.
    Hence `2^(ℓ+m+1) ≤ r ⟹ EHNoWrap S`.  NO `ℓ`-vs-`m` hypothesis needed.
  - (B) GE2021-CONVENTION COROLLARY: with additionally `ℓ + 20 ≤ m` (the GE2021 register convention,
    `ge2021_delta = 20` / `ge2021_ell = m − 20`, GE2021Params.lean), `2^(ℓ+m+1) ≤ 2^(2m−19)`, so
    `2^(2m−19) ≤ r ⟹ EHNoWrap S`.

  HONEST PAYOFF: this replaces "assume `EHNoWrap`" with "assume `r ≥ 2^(ℓ+m+1)` (equivalently `≥ 2^(2m−19)` at
  the GE2021 schedule)" — a concrete lower bound on `g`'s multiplicative order.  It holds COMFORTABLY for random
  RSA (`r ≈ λ(N) ≈ 2^(n−1)`, `m ≈ n/2`, so `2^(2m−19) ≈ 2^(n−19) ≪ 2^(n−1)`), but that is NOT proven here — it
  is order statistics of a random `g mod N`, a separate probabilistic effort.  The residual is honestly a
  minimal lower bound on the order, assumed (not derived).
-/
import FormalRV.Audit.GidneyEkera2021.Oracle.OracleWeld.EkeraHastadFaithfulOracleWeld
namespace FormalRV.Audit.GidneyEkera2021.EHNoWrapDischarge

open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting EHNoWrap)

/-- **★ (A) The MINIMAL EHNoWrap reduction.**  `EHNoWrap S` from a lower bound `2^(ℓ+m+1) ≤ r` on the order,
    using only `S.h_dlt : d < 2^m` (`2^ℓ·d < 2^(ℓ+m)`, so the sum is `< 2^(ℓ+m+1) ≤ r`).  No `ℓ`-vs-`m`
    assumption. -/
theorem ehNoWrap_of_order_lb (S : EHWeldSetting) (hr : 2 ^ (S.ℓ + S.m + 1) ≤ S.r) :
    EHNoWrap S := by
  unfold EHNoWrap
  have hℓpos : 0 < 2 ^ S.ℓ := by positivity
  have hd : 2 ^ S.ℓ * S.d < 2 ^ (S.ℓ + S.m) := by
    have h := mul_lt_mul_of_pos_left S.h_dlt hℓpos
    rwa [← pow_add] at h
  have hpow : 2 ^ (S.ℓ + S.m + 1) = 2 ^ (S.ℓ + S.m) + 2 ^ (S.ℓ + S.m) := by rw [pow_succ]; ring
  omega

/-- **★ (B) The GE2021-convention corollary.**  Under the GE2021 register convention `ℓ + 20 ≤ m`
    (`ge2021_delta = 20`; the `ℓ = m − 20` relation, GE2021Params.lean), a lower bound `2^(2m−19) ≤ r` on the
    order implies `EHNoWrap S`, via (A) and `2^(ℓ+m+1) ≤ 2^(2m−19)` (`ℓ+m+1 ≤ 2m−19 ⟺ ℓ+20 ≤ m`; Nat
    subtraction well-defined since `ℓ+20 ≤ m ⟹ m ≥ 20`).  `ℓ + 20 ≤ m` is a CITED convention, not a
    strengthening of `S`'s fields. -/
theorem ehNoWrap_of_order_lb_ge2021 (S : EHWeldSetting) (hℓm : S.ℓ + 20 ≤ S.m)
    (hr : 2 ^ (2 * S.m - 19) ≤ S.r) : EHNoWrap S := by
  apply ehNoWrap_of_order_lb
  have hle : S.ℓ + S.m + 1 ≤ 2 * S.m - 19 := by omega
  exact le_trans (Nat.pow_le_pow_right (by norm_num) hle) hr

#verify_clean FormalRV.Audit.GidneyEkera2021.EHNoWrapDischarge.ehNoWrap_of_order_lb
#verify_clean FormalRV.Audit.GidneyEkera2021.EHNoWrapDischarge.ehNoWrap_of_order_lb_ge2021

end FormalRV.Audit.GidneyEkera2021.EHNoWrapDischarge
