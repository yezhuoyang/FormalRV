import FormalRV.Arithmetic.ModMult.ModMultDef

/-!
# Verified modular-multiplier oracle families for Shor

This module defines the `BaseUCom` oracle families built from `modmult_MCP_gate` and indexed for
Shor's order finding: iterate `i` multiplies by `a^(2^i) mod N`, with `ainv^(2^i) mod N` as its
inverse. `f_modmult_circuit_verified` works at dimension `(n+1) + sqir_modmult_rev_anc (n+1)`, and
`f_modmult_circuit_verified_bits` is the version parameterized by the register width `bits`. These
are the bridge objects the Shor wiring consumes; the module contains definitions only.
-/

namespace FormalRV.Arithmetic

open FormalRV.Framework
open FormalRV.Framework.Gate

/-- Verified modular-multiplier family at dimension `(n+1) + sqir_modmult_rev_anc (n+1)`. -/
noncomputable def f_modmult_circuit_verified (a ainv N n : Nat) :
    Nat → FormalRV.Framework.BaseUCom ((n + 1) + sqir_modmult_rev_anc (n + 1)) :=
  fun i =>
    Gate.toUCom ((n + 1) + sqir_modmult_rev_anc (n + 1))
      (modmult_MCP_gate (n + 1) N ((a ^ (2 ^ i)) % N) ((ainv ^ (2 ^ i)) % N))

/-- Bits-parameterized verified modular-multiplier family. -/
noncomputable def f_modmult_circuit_verified_bits (a ainv N bits : Nat) :
    Nat → FormalRV.Framework.BaseUCom (bits + sqir_modmult_rev_anc bits) :=
  fun i =>
    Gate.toUCom (bits + sqir_modmult_rev_anc bits)
      (modmult_MCP_gate bits N ((a ^ (2 ^ i)) % N) ((ainv ^ (2 ^ i)) % N))

end FormalRV.Arithmetic
