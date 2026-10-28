import FormalRV.Arithmetic.ModMult
import FormalRV.Shor.VerifiedShor.ShorSettingLemmas

/-!
# Canonical bit width for the Shor circuit sizing

This module proves `CircuitSizing.canonical`: for every `0 < N`,
`CircuitSizing N (Nat.log2 (2*N) + 1)` holds. It is a public alias for
`VerifiedCircuitSizing_canonical_pow2_succ`.
-/

namespace FormalRV.Shor.VerifiedShor
namespace CircuitSizing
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


/-- **Canonical sizing**: `CircuitSizing N (Nat.log2 (2*N) + 1)` holds
whenever `0 < N`.  Public alias for
`VerifiedCircuitSizing_canonical_pow2_succ`. -/
theorem canonical (N : Nat) (hN : 0 < N) :
    CircuitSizing N (Nat.log2 (2 * N) + 1) :=
  FormalRV.Arithmetic.VerifiedCircuitSizing_canonical_pow2_succ N hN

end CircuitSizing
end FormalRV.Shor.VerifiedShor
