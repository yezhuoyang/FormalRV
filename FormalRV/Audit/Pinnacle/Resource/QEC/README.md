# Pinnacle sparse QEC components

[SparseGadgets.json](SparseGadgets.json) is an OCaml-generated component receipt. It records explicit physical checks, graph edges, the surviving logical observables, split-frame corrections and physical extraction instructions for the actual Pinnacle code families. It is not a `.qec` or `.sysprog` program stage and carries no full-paper or VM verdict.

The construction follows [Webster, Smith and Cohen v1](https://arxiv.org/html/2511.15989v1), Sections II.1-II.2, Table 1 and Appendix A, as cited by [Pinnacle v2](https://arxiv.org/html/2602.11457v2), Section V and Table I. The source provides the augmentation budgets but does not give the added-edge lists. The receipt records **our explicit searched edge witnesses**, independently checked against all graph cuts, within those budgets. It does not attribute our chosen edges to the authors.

| Data code | Seed weight | Base edges | Added edges | Gauge checks | Gadget physical qubits | Direct bridge physical qubits |
|---|---:|---:|---:|---:|---:|---:|
| `[[126,12,10]]` | 10 | 15 | 0 | 6 | 31 | 19 |
| `[[254,14,16]]` | 16 | 24 | 4 | 13 | 57 | 31 |
| `[[510,16,24]]` | 26 | 39 | 10 | 24 | 99 | 51 |

Gadget counts exclude the parent block's `2n` physical qubits. Each edge adds one gadget data qubit; one ancilla measures each vertex or cycle-space check. The distance-24 seed has weight 26. Each direct bridge joins two disjoint same-width seed gadgets by a perfect matching, adding `w` edge data and `w-1` cycle checks. The footprint matches the published bridge budget. This component does not yet implement overlapping gadgets inside a single block.

The checker establishes pairwise check commutation, signed consistency, merged stabilizer rank, exact measured target parity and absence of additional measured logical information. It enumerates all nontrivial cuts modulo complementation for each single seed graph (up to `2^25-1`), requiring boundary at least the smaller side. Bridge expansion follows from checked components and the verified perfect-matching structure. Graph expansion is not a proof of the parent code's distance or the circuit-level distance.

Split-frame recovery covers the complete `2k-1` dimensional logical centralizer of the measured Pauli. Each preserved observable receives a checked Z-edge lift commuting with the merged checks. A spanning-tree physical Pauli recovery restores the parent stabilizer signs and all surviving logical signs. The checker covers the entire cycle-compatible edge-readout subspace through its incidence generators. Fresh edges start in `|0>` and all positive Z-cycle checks remain +1 in the noiseless protocol; a noisy decoder must supply corrected outcomes satisfying these constraints. This is an ideal Pauli-algebra check; it does not establish noisy decoder correctness.

The complete ideal unit starts with parent data in the declared codespace, prepares fresh graph edges, repeatedly extracts all merged checks, reads the edge qubits in Z, requests decoding, records the last vertex parity, and applies physical Pauli recovery. The decoder is an explicit service and correctness assumption, not an implemented decoding algorithm. The physical record result is `pinnacle_result[0]` before allocation.

Physical extraction reuses `Sysc_expand.check_circuit`. Existing C2 symbolic stabilizer simulation checks each actual emitted check circuit for every input state. Independent protocol readback validates preparation, split measurements, decoder bands, the returned parity and the emitted recovery. Every finite round must preserve the checked physical circuit while writing its own distinct syndrome slots; wrong parity and wrong round stride are rejected. The compiler inserts physical initialization, routing, gates and measurement, checks resource lifetimes, allocates physical ancillas, and schedules against a complete caller-supplied machine. Regression scheduling uses an explicitly labeled test service fixture, not inferred paper timing. No machine defaults are supplied by these components.

Remaining integration obligations include fault-tolerant extraction ordering, decoder and noisy-gadget evidence, overlapping multi-seed gadgets, the full memory-port protocol, the in-block magic engine, algorithm placement, and the full System/VM schedule. In particular, the existing factory interface returns a separate encoded output block, whereas Pinnacle consumes states kept inside its engine block; that mismatch must be resolved explicitly.

Implementation and regeneration commands are indexed in [Inputs/README.md](../Inputs/README.md). The implementation extends `compiler/analysis/system_sensitivity/pinnacle_code.ml`; no grammar or DSL construct has been added.