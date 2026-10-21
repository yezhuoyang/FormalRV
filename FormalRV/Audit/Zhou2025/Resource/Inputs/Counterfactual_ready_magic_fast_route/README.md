# Counterfactual machine: magic states ready, routes of 1 µs

[Runtime attribution](../../Reports/RUNTIME_ATTRIBUTION.md) · [Inputs](../README.md)

[Counterfactual_ready_magic](../Counterfactual_ready_magic/README.md) with `route_latency_ns`
1,000 ns instead of 500,000 ns. A 1 µs route is not the paper's figure (a patch-width move is about
500 µs, Eq. (1)); the point measures how much of the listing rides on routes, in particular on the
729 routes of a controlled transversal CZ that the listing issues one after another.

| Item | Value |
|---|---|
| Recipe | as [Counterfactual_ready_magic](../Counterfactual_ready_magic/README.md), `--machine paper.machine` of this folder; 210 s, 3.2 GB (2026-10-21) |
| Listing | 6,461,461 bytes, md5 `f57870e83f4bec75c6f9d1b14b89e53d` (not stored) |
| Program contract | 19,959,960 qubits, 178,712,202,053,915,600 ns = **2,068.4 d** |
| Lookup-addition (`gLaRwAtLoaded`) | 160,776,357,616 ns |
| VM verdict | not run |

[compile.report.json](compile.report.json) is the compiler's report.
