import FormalRV.Compile.Passes.Layout.LayoutSound.Rules
import FormalRV.Compile.Passes.Layout.LayoutSound.Measure
import FormalRV.Compile.Passes.Layout.LayoutSound.Loops
import FormalRV.Compile.Passes.Layout.LayoutSound.FusedCore
import FormalRV.Compile.Passes.Layout.LayoutSound.Fused

/-!
# L5 is sound

The per-rule simulation lemmas of the layout pass L5, from which `lays_simK` is assembled: for every
derivation `Lays Γ v q Γ'`, running the emitted QEC program `q` under the per-statement semantics
simulates running the VQEC program `v` in agreeing environments (`Agrees`). Premises: the code
model's stabilizer laws, an encoding whose logical products have intertwining representatives and
whose deliveries prepare on encoded blocks, a fixed number of stabilizers per block, at least one
surgery round, and operands that address logical wires at the parameter point (`LeavesOK`, `QOK`).

The parts, in order: `Rules` (environments, the encoding, straight-line rules), `Measure`
(measurement, readout, preparation, the parameter branch), `Loops` (trip-by-trip loop simulation and
exports), `FusedCore` and `Fused` (the fused lattice-surgery gate).
-/
