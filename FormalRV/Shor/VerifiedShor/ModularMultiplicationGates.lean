import FormalRV.Arithmetic.ModMult
import FormalRV.Shor.VerifiedShor.CanonicalBitWidth

/-!
# Canonical bit width of the verified modular multiplier

This module defines `canonicalBits N = Nat.log2 (2 * N) + 1`, the canonical data-register width of
the verified modular multiplier, and proves that it always satisfies the sizing requirements for
`0 < N` (`circuitSizing_canonical`, from `CircuitSizing.canonical`).
-/

namespace FormalRV.Shor.VerifiedShor
open FormalRV.SQIRPort
open FormalRV.Arithmetic
open FormalRV.Framework (Gate)
open FormalRV.Arithmetic
open FormalRV.Framework (Gate update)
open FormalRV.Arithmetic
open FormalRV.Framework (Gate)
open FormalRV.Arithmetic
open FormalRV.Framework (Gate)
open FormalRV.SQIRPort
open FormalRV.Arithmetic
open FormalRV.Framework (Gate)
open FormalRV.SQIRPort
open FormalRV.Arithmetic
open FormalRV.Framework (Gate)
open FormalRV.Arithmetic
open FormalRV.Framework (Gate update)


/-! ## Canonical bit width and sizing discharge -/

/-- **Canonical bit width** for the verified modular multiplier:
`Nat.log2 (2 * N) + 1`.  Always satisfies `CircuitSizing N _`. -/
def canonicalBits (N : Nat) : Nat := Nat.log2 (2 * N) + 1

/-- **Canonical sizing is always satisfiable** for `0 < N`. -/
theorem circuitSizing_canonical (N : Nat) (hN : 0 < N) :
    CircuitSizing N (canonicalBits N) :=
  CircuitSizing.canonical N hN

/-! ## Verified modular multiplication layer -/

end FormalRV.Shor.VerifiedShor
