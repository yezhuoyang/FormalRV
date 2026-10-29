import FormalRV.Compile.Passes.Layout.LayoutSim.Records
import FormalRV.Compile.Passes.Layout.LayoutSim.Ports
import FormalRV.Compile.Passes.Layout.LayoutSim.Derivations
import FormalRV.Compile.Passes.Layout.LayoutSim.PortDerivations
import FormalRV.Compile.Passes.Layout.LayoutSim.Relation

/-!
# L5 simulation framework: environments, bindings, the branch relation, simulation

**Two environments.**  The VQEC program runs in a `VContext`; the emitted QEC program runs in an
`Env` that also binds the reserved names the rules introduce (branch trips, descending
counters).  `Agrees` states that the two agree on every other name.  A rule copies only
reserved-free expressions from VQEC (`srcFree`), so those evaluate alike on both sides.

**Bindings.**  A record binding is evaluated in the QEC environment: its slot index gives the
source slot, its band the `c` bits.  `Holds` states that every binding not shadowed by a newer
entry holds — the source bit is the parity of its band.  A barrier shadows its slot, and its
whole register when its index is not a literal; that set does not depend on the environment,
so a barrier stays meaningful after the loop whose binder it mentions.  `Fresh`: every bound
band lies below the record cursor.

**Ports.**  A port binding is evaluated in the QEC environment too: its slot gives the source
ancilla wire, its patch the logical-ancilla block.  The physical state encodes an *extended*
logical state `R` over the data wires and every logical-ancilla block (`ancWire`), and the
source state is its view through a wiring (`WireView`): which source wire each extended wire
carries.  `PortsOK` states that data wires carry themselves, every port binding not shadowed
holds (`PHolds`), and every live logical-ancilla wire lies below the cursor, so a preparation's
blocks are fresh.

**The branch relation.**  A VQEC branch and a QEC branch are related (`Rel`) when the physical
state is `V R V† ⊗ |0⟩` for an extended state `R` whose view is the source state, the seam is
idle, and the bindings hold and are fresh.  `V` is any isometric encoding in which each logical
product the program measures has a code representative intertwining it, `P̄ V = V P`, the
stabilizers of the blocks it addresses fix the code image, and the model's delivery prepares
the resource state on the encoded blocks (`Encoding`).

**Simulation.**  Branch lists are simulated up to mixture (`SimR`): the target list has the same
mixture as a list pointwise related to the source list.  A step is simulated through a kernel
(`SimKR`); `simR_follow` composes one step.  The relations are arbitrary here, so the loop
proofs can use an invariant between trips.

The parts, in order: `Records` (environments, the encoding, record bindings), `Ports` (port
bindings and a preparation on the wiring), `Derivations` (structural facts about derivations for
record bindings), `PortDerivations` (the same for port bindings), `Relation` (the branch relation
and simulation of branch lists). The same framework over a family table, and the structural facts
about `LayoutM.Lays` derivations, are in `LayoutSimM`.
-/
