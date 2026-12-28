# GidneyReadoutHistory: a second specification of a readout, for comparison

[Examples](../README.md) · [Compiler](../../../compiler/README.md) · [Resource VM](../../../ftq_vm/README.md)

`before_graph.prog` is a variant of the Gidney2025 program in which the readout gadget `mxDescending` is specified on
basis states. In the program of the audit, `FormalRV/Audit/Gidney2025/Gidney2025.prog`, the same gadget has a
specification on superpositions, with the extra guard `top <= cb`.

`FormalRV/Audit/Gidney2025/Semantic/Readout/Graph/HoareReadoutGraphSyntax.lean` reads both and compares the two guards
(theorem `guard`):

```sh
lake build FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphSyntax
```

The folder has no other use: no stage is compiled from it, and it gives no resource result.
