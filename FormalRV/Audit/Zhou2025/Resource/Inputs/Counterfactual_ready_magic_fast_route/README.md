# Counterfactual machine: magic states ready, routes of 1 µs

[Runtime attribution](../../Reports/RUNTIME_ATTRIBUTION.md) · [Inputs](../README.md)

[Counterfactual_ready_magic](../Counterfactual_ready_magic/README.md) with `route_latency_ns`
1,000 ns instead of 500,000 ns. A 1 µs route is not the paper's figure (a patch-width move is about
500 µs, Eq. (1)); the point measures how much of the listing rides on routes, in particular on the
729 routes of a controlled transversal CZ that the listing issues one after another.

| Item | Value |
|---|---|
| Recipe | as [Counterfactual_ready_magic](../Counterfactual_ready_magic/README.md), `--machine paper.machine` of this folder (2026-10-20) |
| Listing | 7,263,030 bytes, md5 `9694a5a04350bb536d63e12760056842` (not stored) |
| Program contract | 18,214,128 qubits, 147,129,162,174,493,520 ns = **1,702.9 d** |
| Lookup-addition (`gLaRwAtLoaded`) | 133,069,196,400 ns |
| VM verdict | not run |

[compile.report.json](compile.report.json) is the compiler's report.
