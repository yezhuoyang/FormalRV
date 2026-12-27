import FormalRV.Compile.Target.TargetComposition

/-!
# Extra call fuel in target derivations

This module increases the call fuel of a constructed target derivation (`add`, `of_le`), preserving its
syntax budget, resolved gadget table and exact decoded tree. This also applies inside guards and loops.
-/

namespace FormalRV.Compile.TargetDerivationFuel

open TargetComposition (Derivation)

noncomputable def add (d : Derivation gadgets budget fuel ctx program tree) (extra : Nat) :
    Derivation gadgets budget (fuel + extra) ctx program tree := by
  induction d with
  | nil => exact .nil
  | protocol p continuation ih => exact .protocol p ih
  | primitive kind decoded continuation ih => exact .primitive kind decoded ih
  | preparation decoded continuation ih => exact .preparation decoded ih
  | guard selected inside continuation ia ib => exact .guard selected ia ib
  | range trees steps continuation ia ib => exact .range trees ia ib
  | call resolved body continuation ia ib =>
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using!
        (Derivation.call resolved ia
          (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using! ib))

noncomputable def of_le (d : Derivation gadgets budget fuel ctx program tree)
    (enough : fuel ≤ calls) : Derivation gadgets budget calls ctx program tree := by
  simpa only [Nat.add_sub_of_le enough] using! add d (calls - fuel)

#verify_clean add
#verify_clean of_le

end FormalRV.Compile.TargetDerivationFuel
