import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Order.Ring.Abs

/-!
Canonical balanced-residue and good-pair definitions, recovered unchanged from
`d76de297^`. The former module also contained unrelated classical recovery and
abstract success interfaces; those are not needed by the probability analysis.
-/

namespace FormalRV.Shor.EkeraHastad.EkeraHastad

/-- The balanced residue used in the Ekerå–Håstad good-pair event. -/
def cresid (u : Int) (n : Nat) : Int := Int.bmod u n

/-- The good-pair event for register widths `ℓ + m` and `ℓ`. -/
def EHGoodPair (m ℓ d j k : Nat) : Prop :=
  |cresid ((d : Int) * j + 2 ^ m * k) (2 ^ (ℓ + m))| ≤ 2 ^ (m - 2)

end FormalRV.Shor.EkeraHastad.EkeraHastad
