import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.OnePrime.Parse
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.OnePrime.SpecLemmas
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.OnePrime.Ledger
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.OnePrime.Weld

/-!
# Gidney2025 resource proof: `gOnePrime`

The resource column of `gOnePrime`, the elaborated call welded to its parsed `resource` line. The
parse of its body with its two parameters abstracted; the ten spec lemmas of the `L2`/`U2`, `L3`
and `U3` lines restated at an arbitrary `Ctx`, with `pAt`; the ledger of the six calls, the two
`.lit`-pinned callee columns reopened, and the circuit half; the three `OnePrime` lines off the
parse; and the weld. The numeric anti-vacuity controls of this column are in
`Resource/Logical/Witnesses/ResourceWitness.lean`, a separate module because elaborating them
here ran out of memory.

The parts, in order: `Parse`, `SpecLemmas`, `Ledger`, `Weld`.
-/
