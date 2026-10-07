# Phase lookup

Phaseup applies a table-indexed sign while preserving the computational-basis value. This is an amplitude-level operation, so Boolean value equality cannot certify it.

## A small example

For a table bit F(a), $`|c,a\rangle\mapsto(-1)^{cF(a)}|c,a\rangle`$. If c=1 and F(a)=1 the basis label is unchanged but its sign flips; that relative phase is observable in superposition.

This directory retains an authored skeleton, not the former standalone Lean wrapper. A skeleton and its cost formula do not by themselves prove a coherent phase-lookup implementation.

## Source map

This directory currently contains no Lean implementation files. The older
module list is no longer an available proof endpoint. Use the
[resource counters](../../Resource/README.md) and the
[paper audits](../../Audit/README.md) for current evidence.

Read the [authored phaseup skeleton](phaseup.prog) through the shared reader, and inspect the [corpus resource development](../Corpus/CorpusArithResourcePhaseup.lean) for the precise constructed objects.
