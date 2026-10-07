# Oblivious carry runways

Runway addition stores deferred carries between segments to reduce long carry dependencies. The stored representation and its decoding are part of the specification.

## A small example

Ordinary addition propagates a carry across a segment boundary immediately. A runway stores that carry in extra bits; correctness compares decoded values, not just the raw low-bit register.

Exact encoded arithmetic and approximate decoding/error bounds have different hypotheses. Do not read a runway size as a proved full-algorithm failure probability.

## Source map

This directory currently contains no Lean implementation files. The older
module list is no longer an available proof endpoint. Use the
[resource counters](../../Resource/README.md) and the
[paper audits](../../Audit/README.md) for current evidence.

The [authored runway source](runway.prog) and [diagram](diagrams/oblivious_runway_adder_g2_k2.png) remain. For the selected paper's source-linked guarantees, see [GE2021](../../Audit/GidneyEkera2021/README.md).
