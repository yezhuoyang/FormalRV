# Controlled modular addition: a contract walkthrough

This example separates the modular adder's arithmetic, layout, cleanup and resource obligations so they can be discharged independently.

## A small example

With control c, $`x\leftarrow(x+a)\bmod N`$ when c=1 and $`x\leftarrow x`$ when c=0. For N=7,a=3,x=5, the controlled-on result is 1; the flag must be restored in both branches.

The branch values must arise from the same coherent circuit. Proving only a classical case split is not a substitute for the relevant quantum-state bridge.

## Source map

This directory currently contains no Lean implementation files. The older
module list is no longer an available proof endpoint. Use the
[resource counters](../../Resource/README.md) and the
[paper audits](../../Audit/README.md) for current evidence.

The [authored source](ctrlmodadd.prog) remains here. Current implementation guides are [Cuccaro](../ModularAdder/Cuccaro/README.md) and [Gidney](../ModularAdder/Gidney/README.md).
