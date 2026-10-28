import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Qft.QftMeasure
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Qft.LookupPP
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Qft.Loop1

/-!
# Gidney2025 resource proof: the QFT ladder, `lookupPP` and the first loop

Three more resource columns, each the elaborated call welded to the gadget's parsed `resource`
line: `gQftMeasure`, the semi-classical QFT's own ladder; `lookupPP`, whose cost model is measured
and exact and which is the first column with a real table on both channels; and `gLoop1`, the
windowed-exponent loop and the first composite over `lookupPP`.

The parts, in order: `QftMeasure`, `LookupPP`, `Loop1`.
-/
