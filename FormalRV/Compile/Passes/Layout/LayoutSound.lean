import FormalRV.Compile.Passes.Layout.LayoutSound.Rules
import FormalRV.Compile.Passes.Layout.LayoutSound.Measure
import FormalRV.Compile.Passes.Layout.LayoutSound.Loops
import FormalRV.Compile.Passes.Layout.LayoutSound.FusedCore

/-!
# L5: the lemmas the family-table simulation shares

The lemmas of the layout pass L5 that hold for any data family: the QEC environment of a VQEC
context, the operand and program conditions (`LeavesOK`, `StmtOK`, `QOK`), the simulation relation
`Simulates`, the kernels of the rules, the records of a measurement and a readout, the loop
invariant and loop exports, and the fused gate's operator algebra. The per-rule simulation lemmas
over a family table (`LayoutSoundM`, `LayoutSoundFusedM`, `LayoutSoundHadM`, `LayoutSoundPairM`,
`LayoutSoundFanM`, `CczTargetM`) are built on them.

The parts, in order: `Rules` (environments, conditions, kernels), `Measure` (measurement, readout
and preparation), `Loops` (the loop invariant and exports) and `FusedCore` (the fused gate).
-/
