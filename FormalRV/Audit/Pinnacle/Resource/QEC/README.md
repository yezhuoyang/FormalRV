# Sparse measurement gadgets

[Resource audit](../README.md) · [Code catalog](../Inputs/README.md) · [System stage](../System/README.md)

The paper measures logical operators of its generalized-bicycle codes through sparse gadgets. The OCaml analysis code builds
these gadgets for the paper's codes, checks them, and lowers measurements of the program through them. The compiler uses
the single-operator gadgets in the installed [`Pinnacle.qec`](../../Pinnacle.qec/sources). The other parts below are
checked components.

| File | Content |
|---|---|
| [SparseGadgets.json](SparseGadgets.json) | Every gadget: physical checks, graph edges, surviving logical operators, split corrections and extraction circuits |
| [LogicalPaulis.json](LogicalPaulis.json) | Composed logical measurements for distances 10, 16 and 24, and an inventory of the measurements in the installed `Pinnacle.qppm` |

Both are written by the OCaml exporters. Neither is a program stage or a VM verdict.

## One gadget

The construction follows [Webster, Smith and Cohen v1](https://arxiv.org/html/2511.15989v1), Sections II.1-II.2, Table 1 and Appendix A, as cited by [Pinnacle v2](https://arxiv.org/html/2602.11457v2), Section V and Table I. The source provides the augmentation budgets but does not give the added-edge lists. The receipt records **our explicit searched edge witnesses**, independently checked against all graph cuts, within those budgets. It does not attribute our chosen edges to the authors.

| Data code | Seed weight | Base edges | Added edges | Gauge checks | Gadget physical qubits | Direct bridge physical qubits |
|---|---:|---:|---:|---:|---:|---:|
| `[[126,12,10]]` | 10 | 15 | 0 | 6 | 31 | 19 |
| `[[254,14,16]]` | 16 | 24 | 4 | 13 | 57 | 31 |
| `[[510,16,24]]` | 26 | 39 | 10 | 24 | 99 | 51 |

Gadget counts exclude the parent block's `2n` physical qubits. Each edge adds one gadget data qubit; one ancilla measures each vertex or cycle-space check. The distance-24 seed has weight 26. Each direct bridge joins two disjoint same-width seed gadgets by a perfect matching, adding `w` edge data and `w-1` cycle checks. The footprint matches the published bridge budget.

## What is checked

The checker establishes pairwise check commutation, signed consistency, merged stabilizer rank, exact measured target parity and absence of additional measured logical information. It enumerates all nontrivial cuts modulo complementation for each single seed graph (up to `2^25-1`), requiring boundary at least the smaller side. Bridge expansion follows from checked components and the verified perfect-matching structure. Graph expansion is not a proof of the parent code's distance or the circuit-level distance.

Split-frame recovery covers the complete `2k-1` dimensional logical centralizer of the measured Pauli. Each preserved observable receives a checked Z-edge lift commuting with the merged checks. A spanning-tree physical Pauli recovery restores the parent stabilizer signs and all surviving logical signs. The checker covers the entire cycle-compatible edge-readout subspace through its incidence generators. Fresh edges start in `|0>` and all positive Z-cycle checks remain +1 in the noiseless protocol; a noisy decoder must supply corrected outcomes satisfying these constraints. This is an ideal Pauli-algebra check; it does not establish noisy decoder correctness.

The complete ideal unit starts with parent data in the declared codespace, prepares fresh graph edges, repeatedly extracts all merged checks, reads the edge qubits in Z, requests decoding, records the last vertex parity, and applies physical Pauli recovery. The decoder is an explicit service and correctness assumption, not an implemented decoding algorithm. The physical record result is `pinnacle_result[0]` before allocation.

Physical extraction reuses `Expand_checks.check_circuit`. Existing C2 symbolic stabilizer simulation checks each actual emitted check circuit for every input state. Independent protocol readback validates preparation, split measurements, decoder bands, the returned parity and the emitted recovery. Every finite round must preserve the checked physical circuit while writing its own distinct syndrome slots; wrong parity and wrong round stride are rejected. The compiler inserts physical initialization, routing, gates and measurement, checks resource lifetimes, allocates physical ancillas, and schedules against a complete caller-supplied machine. Regression scheduling uses an explicitly labeled test service fixture, not inferred paper timing. No machine defaults are supplied by these components.

## Products of several operators

`pinnacle_pauli.ml` composes up to four shifted seeds per block into any logical Pauli measurement, Y and negative
operators included. It adds the bridges first and then merges the pairs of X checks, the pairs of Z checks and the
remaining X/Z pairs at each shared physical site.

Single-seed expansion certificates and the two-component bridge argument do not establish full boundary expansion one for an arbitrary longer chain. Before contraction, a four-component chain cut containing its first two components has only `w` boundary edges and `2w` vertices on each side. The checker instead establishes the weaker bound `boundary >= min(side size, complement size, d)`: cyclic graph isomorphisms transport the exhaustively checked single-seed cuts; a finite dynamic program checks the chain's cut-size lower bound for every total size; vertex contraction preserves the bound. Connecting this bound to the merged code's distance still needs a separate theorem. The receipt therefore does **not** certify distance preservation or refute the paper's claimed distance. Ideal signed parity and recovery are checked separately.

## Measurements of the program

- **A readout loop.** `mzDescending(f, pnAcc, 1, pnTop + pnRead)` lowers on GB254 with its loop, its block addresses, its
  record destinations and its conditional reset. The 14 possible positions in a block give 14 checked templates, 3,962
  check rows in all.
- **The Toffoli helper.** The whole `jonesFourT` body lowers at distance 16: 32 in-block Y resets, 72 Pauli measurements and
  its frames, 104 measurement protocols with 38,818 check rows. Its four T states must be there before it starts. The
  component produces and stores none.
- **In-block Y reset.** It measures logical Y and applies logical X on the negative outcome. The checker rejects a
  correction that changes another logical qubit of the block.
- **Inventory.** `Pinnacle.qppm` has 1,959 Pauli-measurement sites in 48 gadgets. 1,825 have symbolic operands, 1,902
  touch ancilla or engine cells and 981 touch data. These are places in the text, not executed operations.

The placements in these tests are ours. The inputs must be in their codespaces and the decoder must return outcomes that
satisfy the cycle checks.

## Open

- certificates of distance and of fault-tolerant extraction for a composed gadget;
- evidence for the decoder and for noisy gadgets;
- the memory port protocol and the magic engine inside a block. The factory contract returns a separate encoded block,
  whereas the paper consumes states that stay inside the engine's block.

## Reproduce

From `compiler/`:

```text
pinnacle_pauli_cases.exe --full
pinnacle_pauli_cases.exe --jones-only --source ../FormalRV/Audit/Pinnacle/Pinnacle.qppm --jones-distance 16
pinnacle_pauli_cases.exe --jones-contract-only --symbolic --source ../FormalRV/Audit/Pinnacle/Pinnacle.qppm
```

From the repository root, `export_pinnacle_pauli.exe FormalRV/Audit/Pinnacle/Resource/QEC/LogicalPaulis.json
FormalRV/Audit/Pinnacle/Pinnacle.qppm` writes the second file. The first is written with the
[code catalog](../Inputs/README.md). The output of the test runs is in [PhysicalTests.log](../Reports/PhysicalTests.log).
