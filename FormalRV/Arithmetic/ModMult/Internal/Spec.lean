import FormalRV.Arithmetic.ModMult.ModMultDef

/-!
# Classical specification of the modular multiplier

This module defines the classical shift-and-accumulate loop that the modular multiplier implements,
as a pure `Nat` recursion: `modmult_acc_spec N a m k` is the accumulator after the first `k`
multiplier bits starting from `0`, adding `(a * 2^k) % N` modulo `N` whenever bit `k` of `m` is set,
and `modmult_acc_spec_from` starts from a given `acc` (for the uncompute step). These are the
reference values the gate-level correctness proofs decode to; the module contains definitions only.
-/

namespace FormalRV.Arithmetic

/-- Accumulator after the first `k` multiplier bits, starting from 0. -/
def modmult_acc_spec (N a m : Nat) : Nat → Nat
  | 0     => 0
  | k + 1 =>
    if m.testBit k then (modmult_acc_spec N a m k + (a * 2 ^ k) % N) % N
    else modmult_acc_spec N a m k

/-- Like `modmult_acc_spec` but starting from `acc` (for the uncompute step). -/
def modmult_acc_spec_from (N a m acc : Nat) : Nat → Nat
  | 0     => acc
  | k + 1 =>
    if m.testBit k then (modmult_acc_spec_from N a m acc k + (a * 2 ^ k) % N) % N
    else modmult_acc_spec_from N a m acc k

end FormalRV.Arithmetic
