import FormalRV.PauliRotation.Gadgets.CuccaroAdder
import FormalRV.PauliRotation.Gadgets.GidneyAdder
import FormalRV.PauliRotation.Gadgets.ModularAdderCuccaro
import FormalRV.PauliRotation.Gadgets.ModularAdderGidney
import FormalRV.PauliRotation.Gadgets.ModMult
import FormalRV.PauliRotation.Gadgets.ModExp
import FormalRV.PauliRotation.Gadgets.UnaryLookup
import FormalRV.PauliRotation.Gadgets.Windowed

/-!
# Arithmetic gadget families compiled to Pauli rotations

This umbrella module imports the arithmetic gadget families compiled to Pauli rotations through
`GateBridge`, one file per family: `CuccaroAdder` (the n-bit adder and constant-arithmetic
variants), `GidneyAdder` (faithful and patched Gidney ripple adders), `ModularAdderCuccaro`
(`(x + c) mod N` and its controlled form), `ModularAdderGidney` (the Gidney modular-addition
pipeline), `ModMult` (constant multiplier and in-place MCP multiplier), `ModExp` (Shor
modular-exponentiation chains), `UnaryLookup` (unary-iteration QROM and Gray-code read) and
`Windowed` (windowed, mod-N, in-place and Gray-code windowed multipliers). Each gadget has the same
shape: `<g>Rot`, the parallelized rotation program; `<g>Rot_countPi8`, its symbolic rotation
T-count composed from the family's `tcount` theorem; and, where small, a `gateRotSchedule_denote`
correctness instance with `decide` side conditions.
-/
