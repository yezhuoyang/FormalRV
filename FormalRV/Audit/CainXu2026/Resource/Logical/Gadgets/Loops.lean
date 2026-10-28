import FormalRV.Audit.CainXu2026.Resource.Logical.Gadgets.Loops.CarryTree
import FormalRV.Audit.CainXu2026.Resource.Logical.Gadgets.Loops.OutOfPlace
import FormalRV.Audit.CainXu2026.Resource.Logical.Gadgets.Loops.InPlace
import FormalRV.Audit.CainXu2026.Resource.Logical.Gadgets.Loops.Runway

/-!
# CainXu2026 resource proof: the loop columns

The resource columns of the gadgets whose cost runs through loops: the QCLA carry tree
(`qclaCarry`, `qclaCarryInv`), Draper's out-of-place adder, Draper's mod-2ⁿ in-place adder, and
the runway adders `qclaRunwayAdd` / `qclaRunwayAddC`, the loop rule at a call cell. Each column
is about the elaborated call (`elabAt cxGadgets` at polymorphic fuel), and its obligation is the
artifact's own `resource` line read by `qparmspec_def`.

The parts, in order: `CarryTree`, `OutOfPlace`, `InPlace`, `Runway`.
-/
