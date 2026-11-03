# The code distance from the error budget (F30)

[Assumed point](../README.md) · [Feature closure](../../../../../../../docs/maintenance/FEATURE_CLOSURE_2026-11-01.md) · [Distance rule](../../../../../../../FormalRV/QParamSpecSys/Machine/DistanceScaling.lean)

The paper chooses its code distance from an error budget: an operation of A logical steps on B tiles fails with probability at most A·B·P(d), with P(d) = 0.03·(p/p_th)^((d+1)/2), and d is the smallest distance whose logical failure stays within its share of ε = 1/3 (Eq. 10). The paper applies the rule to its own 17.72-hour estimate and gets d = 13. `compiler/bin/distance_budget.exe` (`Distance_budget`) applies it to the compiled run instead, and repeats compile, pick and recompile until the distance it picks is the one it compiled at.

[`budget.model`](budget.model):

| Key | Value | Source |
|---|---|---|
| `a`, `p`, `p_th` | 3/100, 1/10000, 1/100 | the paper's model; P(13) = 3·10⁻¹⁶ per tile and step (F32) |
| `budget` | 1/9 | the logical share ε/3 of ε = 1/3, as the paper splits it |
| `round_ns` | 600 | **ours**: one syndrome round of our compiled surface code (F25); a logical step is d rounds |
| `tile_per_d2` | 2 | a tile is 2d² qubits, 338 at d = 13 (F16) |

A step reads the run's steps and tiles at the distance it was compiled at (the VM's runtime and qubit bounds) and reprices only P(d). `distance_budget scale` writes the machine at the new distance by the owner's distance rule: decode latency ⌈t₀·d³/d₀³⌉, a distilled factory's latency and output period t₀·d/d₀, its output patch d² qubits; board, counts and bandwidths as they are. The factory's 5,760 workspace qubits stay the paper's figure.

Results, 2 November 2026:

- **The stored System row** (`Reports/HierarchicalRuntime/Beverland2022.system.vm.json`, 11,864 h on 3.12 M qubits) needs d = 17: at d = 13 its logical failure is 15.2, at 15 it is 0.152 and at 17 it is 0.0015. This is the first step of the fixed point; the program has not been recompiled at d = 17.
- **A small point** (two PSSPC MAJ and two UMA cells, the closure recipe with `factory-supply`): compiled at d = 13, 8.410 ms on 112,665 qubits, it needs d = 5; recompiled at d = 5 on the scaled machine, 2.963 ms on 105,049 qubits, both `RESOURCE_VALIDATED`, it needs d = 5 again, the fixed point. A short run needs less distance, which is why the small point falls below 13.
