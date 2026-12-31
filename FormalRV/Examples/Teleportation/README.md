# Teleportation, ket by ket

[FormalRV](../../../README.md) · [All examples](../README.md) · [Hoare logic](../../QParamSpec/Hoare/README.md) · [Python package](../../../python/README.md)

Wire 0 holds an unknown qubit `α|0⟩ + β|1⟩`. Two gates make a Bell pair on the wires 1 and 2, two more turn
the Bell basis of the wires 0 and 1 into the basis that is measured, and two conditional gates correct wire 2.

| Statement | What it says |
|---|---|
| `bell_pair` | `H 0 ;; CNOT 0 1` takes `\|00⟩` to `(\|00⟩ + \|11⟩)/√2` |
| `teleport` | from `(α\|0⟩ + β\|1⟩)\|00⟩`, for all complex `α` and `β`, wire 2 ends in `α\|0⟩ + β\|1⟩` for each of the four pairs of outcomes |

Both are triples `{{ P }} C {{ Q }}` about the density semantics, proved by the tactic `kets`, which finds
the state after every command and proves each step. They are statements about the ideal circuit, without
noise.

In Python the same proof is an interactive page beside the circuit:

```python
import formalrv

formalrv.Lean().FormalRV.Examples.Teleportation.teleport()
```

`lake build FormalRV.Examples.Teleportation.Proof` checks the file.
