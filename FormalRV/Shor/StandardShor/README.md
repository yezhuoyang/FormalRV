# Textbook Shor baseline

Textbook Shor is a teaching baseline for understanding phase estimation and arithmetic before the papers' optimizations. This directory's older implementation modules are absent.

## A small example

For N=15 and a=7, $`7^4\equiv1\pmod{15}`$ and the order is 4. This small example illustrates the algorithm structure without representing RSA-scale resource demand.

Baseline examples are not substitutes for the actual optimized code families and workloads in the three paper audits.

## Source map

This directory currently contains no Lean implementation files. The older
module list is no longer an available proof endpoint. Use the
[resource counters](../../Resource/README.md) and the
[paper audits](../../Audit/README.md) for current evidence.

Use the [current verified assembly](../VerifiedShor/README.md) and [worked examples](../../Examples/README.md).
