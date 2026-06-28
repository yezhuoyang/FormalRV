/-
  FormalRV.Audit.GidneyEkera2021.EHGroupFibreResidue — Workstream A, layer 1: the EH group target is a
  PURE POWER of `g`.

  The genuine RSA target `GoodGroupFibreSumBound` needs DIRECT modulo-`r` group-fibre analysis (NOT the
  RSA-incompatible no-wrap/integer-`ehProb` route).  The first reusable layer is to remove `y_inv` from the
  group target `(g^x · y_inv^y) % N` and express it as a single power of `g`:

      (g^x · y_inv^y) % N  =  g^(x + d·y·(r-1)) % N.

  This is exact (no `h_no_wrap`), using only `g^d · y_inv ≡ 1` and the period `g^r ≡ 1`.  It is the bridge to
  the paper's exponent `x − y·d (mod r)`: the exponent `x + d·y·(r-1) ≡ x − d·y (mod r)` (since
  `d·y·(r-1) = d·y·r − d·y ≡ −d·y`), and `g^· % N` depends only on the exponent mod `r`.

  NEXT layers (NOT here, still OPEN): (2) `g^E % N` depends only on `E mod r`, and on the subgroup the residue
  `E mod r` injects to the group element (this needs `S.h_r_minimal` — true multiplicative order); (3) reindex
  `fiberCtrl` by that residue class and connect to the `EkeraLemma7` phasor/count peak bound to discharge
  `GoodGroupFibreSumBound`.

  Reuse: `ehGroupTarget_exponent_congr` (its `key`), `EHWeldSetting` fields `h_y_inv`/`h_r_period`/`h_r_pos`,
  `Nat.ModEq` API.  No `sorry`/axioms/native_decide.
-/
import FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHGroupFibreResidue

open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting ehModexpGroupTarget)

/-- **The EH group target is a pure power of `g` (generic, exact).**  Given `g^d · y_inv ≡ 1 [MOD N]`,
    `g^r ≡ 1 [MOD N]`, and `0 < r`:
      `(g^x · y_inv^y) % N = g^(x + d·y·(r-1)) % N`.
    Eliminates `y_inv` by `y_inv^y ≡ g^(d·y·(r-1))` (both invert `g^(d·y)` mod `N`). -/
theorem groupTarget_eq_gpow (g y_inv N d r x y : ℕ)
    (h_inv : g ^ d * y_inv ≡ 1 [MOD N]) (h_period : g ^ r ≡ 1 [MOD N]) (hr : 0 < r) :
    (g ^ x * y_inv ^ y) % N = g ^ (x + d * y * (r - 1)) % N := by
  -- `y_inv^y · g^(d·y) ≡ 1` (the `key` from `ehGroupTarget_exponent_congr`).
  have hyy : y_inv ^ y * g ^ (d * y) ≡ 1 [MOD N] := by
    have e1 : y_inv ^ y * g ^ (d * y) = (y_inv * g ^ d) ^ y := by
      rw [mul_pow y_inv (g ^ d) y, Nat.pow_mul g d y]
    rw [e1]
    calc (y_inv * g ^ d) ^ y
        ≡ 1 ^ y [MOD N] := Nat.ModEq.pow y (by rw [mul_comm]; exact h_inv)
      _ = 1 := one_pow y
  -- `g^(d·y·(r-1)) · g^(d·y) ≡ 1` (combines to `g^(r·(d·y)) = (g^r)^(d·y) ≡ 1`).
  have hexp : d * y * (r - 1) + d * y = r * (d * y) := by
    have h1 : r - 1 + 1 = r := by omega
    calc d * y * (r - 1) + d * y
        = d * y * (r - 1 + 1) := by ring
      _ = d * y * r := by rw [h1]
      _ = r * (d * y) := by ring
  have hgg : g ^ (d * y * (r - 1)) * g ^ (d * y) ≡ 1 [MOD N] := by
    calc g ^ (d * y * (r - 1)) * g ^ (d * y)
        = g ^ (d * y * (r - 1) + d * y) := (pow_add g _ _).symm
      _ = (g ^ r) ^ (d * y) := by rw [hexp, Nat.pow_mul]
      _ ≡ 1 ^ (d * y) [MOD N] := Nat.ModEq.pow (d * y) h_period
      _ = 1 := one_pow _
  -- Inverse uniqueness mod `N`: `y_inv^y ≡ g^(d·y·(r-1))`.
  have hyinv : y_inv ^ y ≡ g ^ (d * y * (r - 1)) [MOD N] := by
    calc y_inv ^ y
        = y_inv ^ y * 1 := (mul_one _).symm
      _ ≡ y_inv ^ y * (g ^ (d * y * (r - 1)) * g ^ (d * y)) [MOD N] :=
          Nat.ModEq.mul_left _ hgg.symm
      _ = (y_inv ^ y * g ^ (d * y)) * g ^ (d * y * (r - 1)) := by ring
      _ ≡ 1 * g ^ (d * y * (r - 1)) [MOD N] := Nat.ModEq.mul_right _ hyy
      _ = g ^ (d * y * (r - 1)) := one_mul _
  -- Multiply by `g^x` and fold the exponent.
  have hfinal : g ^ x * y_inv ^ y ≡ g ^ (x + d * y * (r - 1)) [MOD N] := by
    calc g ^ x * y_inv ^ y
        ≡ g ^ x * g ^ (d * y * (r - 1)) [MOD N] := Nat.ModEq.mul_left _ hyinv
      _ = g ^ (x + d * y * (r - 1)) := by rw [pow_add]
  exact hfinal

/-- **EH specialization.**  For `S : EHWeldSetting`, the group target is `g^(x + d·y·(r-1)) % N`. -/
theorem ehModexpGroupTarget_eq_gpow (S : EHWeldSetting) (x y : ℕ) :
    ehModexpGroupTarget S.g S.y_inv S.N x y = S.g ^ (x + S.d * y * (S.r - 1)) % S.N := by
  unfold ehModexpGroupTarget
  exact groupTarget_eq_gpow S.g S.y_inv S.N S.d S.r x y S.h_y_inv S.h_r_period S.h_r_pos

#verify_clean FormalRV.Audit.GidneyEkera2021.EHGroupFibreResidue.groupTarget_eq_gpow
#verify_clean FormalRV.Audit.GidneyEkera2021.EHGroupFibreResidue.ehModexpGroupTarget_eq_gpow

end FormalRV.Audit.GidneyEkera2021.EHGroupFibreResidue
