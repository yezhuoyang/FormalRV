import FormalRV.Arithmetic.RippleCarryAdder.UncomputeCascade.FrameLemmas
import FormalRV.Arithmetic.RippleCarryAdder.UncomputeCascade.Correctness
import FormalRV.Arithmetic.RippleCarryAdder.UncomputeCascade.WellTypedBackbone
import FormalRV.Arithmetic.RippleCarryAdder.UncomputeCascade.WellTypedTight

/-!
# Patched Gidney adder: uncompute cascade, correctness and well-typedness

This module re-exports the `UncomputeCascade/` submodules: `FrameLemmas` (patched and unpatched reverse
cascades agree on the target and read registers), `Correctness` (correctness of the carry-clearing patched
adder), `WellTypedBackbone` (well-typedness at `adder_n_qubits bits = 3 * bits + 2` and the bundled
primitive `gidney_adder_patched_primitive`) and `WellTypedTight` (the same well-typedness at the sharp bound
`3 * bits`, the span of the width-`bits` adder). The two extra wires of the `WellTypedBackbone` bound block
`gLoop2Step`, whose `conditionalAddPNC(n, 3*n+1, …)` must move a flag at `3*n+1` past a width-`n` adder. It
keeps this import path for existing importers.
-/
