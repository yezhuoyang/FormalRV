import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Tail.TailAfterPrimes
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Tail.Loop4
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Tail.Unloop3Step
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Tail.Unloop3Circuit
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Tail.Unloop3Spec

/-!
# Gidney2025 resource proof: the tail columns

Four more resource columns, each the elaborated call welded to the gadget's parsed `resource`
line: `tailAfterPrimes`, the first gadget whose free names are not all parameters; `gLoop4`, with
`gLoop4Step` summed; `gUnloop3Step`, the vent ledger's third and last call site; and `gUnloop3`,
the first column with a reflected sum, where the double reflection is stated once at
`g : Nat → Nat` and the fuel floor is computed at each of four loop levels.

The parts, in order: `TailAfterPrimes`, `Loop4`, `Unloop3Step`, `Unloop3Circuit` (the parse pins,
the ledger, the reflection and the circuit half of `gUnloop3`), `Unloop3Spec` (its spec half, the
weld and the controls).
-/
