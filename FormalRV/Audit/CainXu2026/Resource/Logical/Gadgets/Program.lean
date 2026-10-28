import FormalRV.Audit.CainXu2026.Resource.Logical.Gadgets.Program.Model
import FormalRV.Audit.CainXu2026.Resource.Logical.Gadgets.Program.SpecHalf
import FormalRV.Audit.CainXu2026.Resource.Logical.Gadgets.Program.Weld

/-!
# CainXu2026 resource proof: the whole-program column

The resource column of the `cainxu2026` program block. The program is not a gadget, so its subject
is `elabAt cxGadgets aenv F env cxProgC`. The circuit half prices the program at one parameter
point by `rfl`; the spec half states that the program's `resource` line reads `cxTopCost` at
arbitrary parameters and an arbitrary lookup table; the two are welded at that point, so the
whole-program column holds at one point, not for all parameters. The controls show the point
violates the program's own `requires`, and an admissible point with a nonzero cost vector is the
column's anti-vacuity certificate.

The parts, in order: `Model` (the blocked column measured, the generic `evalF` bridges, the ℕ
model, the `define` values), `SpecHalf` (the Clifford and measurement chains, the context and the
spec half), `Weld` (the weld at the point, the controls, the admissible point and the anti-vacuity
certificate).
-/
