/-
  FormalRV.Shor.GidneyControlledAncWidth — the CONTROLLED ancilla-width constant `cGcAnc`, extracted into a
  dependency-free leaf module so that lightweight reusable consumers (e.g. the `cGcAnc`-width reversible
  family `GidneyControlledRevFamily`) can name the width WITHOUT pulling in the heavy controlled
  multiplier chain (which transitively touches the `Audit` layer through the Gidney-adder resource
  accounting).  `GidneyControlledInPlace` re-uses this same def (same namespace).
-/

namespace FormalRV.Shor.GidneyControlledInPlace

/-- Controlled ancilla width above the `bits` data wires: includes `cGcLocalCtrl` + the source register.
    (`cGcAnc = 4·bits + w + 9`; total controlled dimension `bits + cGcAnc = 5·bits + w + 9`.) -/
def cGcAnc (w bits : Nat) : Nat := 4 * bits + w + 9

end FormalRV.Shor.GidneyControlledInPlace
