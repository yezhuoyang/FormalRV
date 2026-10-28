import FormalRV.Arithmetic.ModMult.ModMultDef

/-!
# Input encoding for the SQIR modular multiplier

This module defines the basis-state input encoding used to state the modular multiplier's
correctness theorems. `modmult_input_F` places the Cuccaro accumulator state at `q_start = 2` and
the multiplier bits `m.testBit j` in the control register, and `mult_input_F_shifted` is the same
encoding shifted up by `bits`, with positions `[0, bits)` reserved for the external data register.
It contains definitions only.
-/

namespace FormalRV.Arithmetic

open FormalRV.Framework
open FormalRV.Framework.Gate

/-- Input state for the modular multiplier: Cuccaro accumulator state at
`q_start = 2` plus the multiplier bits `m.testBit j` in the control register. -/
def modmult_input_F (bits m acc : Nat) : Nat → Bool := fun q =>
  if q < 2 + 2 * bits + 1 then
    cuccaro_input_F 2 false 0 acc q
  else if q < 2 + 2 * bits + 1 + bits then
    m.testBit (q - (2 + 2 * bits + 1))
  else false

/-- The input encoding shifted up by `bits` (positions `[0,bits)` reserved for
the external data register). -/
def mult_input_F_shifted (bits x acc : Nat) : Nat → Bool :=
  fun q => if q < bits then false else modmult_input_F bits x acc (q - bits)

end FormalRV.Arithmetic
