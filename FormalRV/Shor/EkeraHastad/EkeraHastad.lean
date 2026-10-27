import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Balanced residues and good pairs for Ekerå–Håstad

This module defines the canonical balanced residue `cresid` and the good-pair predicate `EHGoodPair`
used by the Ekerå–Håstad probability analysis.
-/

namespace FormalRV.Shor.EkeraHastad.EkeraHastad

/-- The balanced residue used in the Ekerå–Håstad good-pair event. -/
def cresid (u : Int) (n : Nat) : Int := Int.bmod u n

/-- The good-pair event for register widths `ℓ + m` and `ℓ`. -/
def EHGoodPair (m ℓ d j k : Nat) : Prop :=
  |cresid ((d : Int) * j + 2 ^ m * k) (2 ^ (ℓ + m))| ≤ 2 ^ (m - 2)

end FormalRV.Shor.EkeraHastad.EkeraHastad
