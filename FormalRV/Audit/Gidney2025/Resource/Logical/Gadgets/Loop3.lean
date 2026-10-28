import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Loop3.Loop3Step
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Loop3.NestedLoop
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Loop3.VentLedger
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Loop3.VentSpec

/-!
# Gidney2025 resource proof: the third loop and the fourth-loop vents

Resource claims for the repaired third loop and the fourth-loop vents, each column the elaborated
call welded to the gadget's parsed `resource` line: `gLoop3Step`, whose lookup products are kept
until the measured lookup value has been phase-corrected; `gLoop3`, the first nested loop; and the
vent ledger, one record-parity grid per phaseup, built once at arbitrary widths and an arbitrary
table, which gives `gLoop4Step`, the first column with a vent.

The parts, in order: `Loop3Step`, `NestedLoop` (`gLoop3`), `VentLedger` (the vent ledger and the
circuit half of `gLoop4Step`), `VentSpec` (the vent spec ledger and the `gLoop4Step` column).
-/
