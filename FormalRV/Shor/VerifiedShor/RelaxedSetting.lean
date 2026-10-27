import FormalRV.Arithmetic.ModMult

/-!
# Relaxed Shor setting and verified-circuit sizing predicates

This module defines the Shor setting predicates for the verified modular multiplier:
`BasicSettingRelaxed`, the `BasicSetting` of the Shor port without the unused bound `2^n ≤ 2N`, and
`VerifiedCircuitSizing`, the sizing requirement `2N ≤ 2^bits` of the verified SQIR multiplier. It
contains no proofs.
-/

namespace FormalRV.Arithmetic

open FormalRV.Framework

/-- Relaxed `BasicSetting` (drops the unused `2^n ≤ 2N` bound).
**Deprecated 2026-05-29:** `VerifiedShor.ShorSetting` is an `abbrev` for this. -/
def BasicSettingRelaxed (a r N m n : Nat) : Prop :=
  (0 < a ∧ a < N) ∧
  FormalRV.SQIRPort.Order a r N ∧
  (N ^ 2 < 2 ^ m ∧ 2 ^ m ≤ 2 * N ^ 2) ∧
  N < 2 ^ n

/-- Sizing predicate for the verified SQIR multiplier (`2N ≤ 2^bits`).
**Deprecated 2026-05-29:** `VerifiedShor.CircuitSizing` is an `abbrev` for this. -/
def VerifiedCircuitSizing (N bits : Nat) : Prop :=
  1 ≤ bits ∧ N ≤ 2 ^ bits ∧ 2 * N ≤ 2 ^ bits

end FormalRV.Arithmetic
