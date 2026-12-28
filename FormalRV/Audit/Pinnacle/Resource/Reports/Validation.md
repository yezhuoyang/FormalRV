# Validation status

[Resource audit](../README.md) · [Runtime](../Runtime/README.md) · [Semantic evidence](../../Semantic/README.md)

## Milestones

Four of the eight milestones are complete. The same eight apply to Beverland2022. They measure what is implemented, not
proof coverage or confidence: the first three cover the authored source and its compiled stages, and complete fidelity
to the paper needs milestones 4 and 5 as well. A component result does not close a whole-paper milestone.

| Milestone | Status | Evidence or remaining work |
|---|---|---|
| 1. Current parameterized audit source accepted with imports resolved | Complete | The parameterized serial program is accepted. It is not an instance of the paper's optimized parameters. |
| 2. Whole authored source compiled reproducibly to logical QPPM | Complete | `Pinnacle.qppm`: 3,801,232 bytes, md5 `416b1ec5`. The driver now writes a different text for the same program ([stage provenance](../../README.md)). |
| 3. Whole logical stage compiled to matching code-family QEC with parser readback | Complete | `Pinnacle.qec`: `[[254,14,16]]` generalized-bicycle blocks in separate memory, processing and ancilla families, 63 gadgets, 54,312,225 bytes, md5 `8d2dac77`; the compiler reads its own output back before writing the stage. |
| 4. Paper-specific transformations, protocols and architecture implemented | Partial | Measurements of one logical qubit use the paper's sparse gadgets. Open: full Clifford-frame elimination, graph measurements over two or three blocks, packing, the shared magic engine and the maintained memory. |
| 5. Concrete target-point inputs and source/layout obligations admitted | Open | The parameter point and the machine services are chosen by us ([`Inputs/Assumed`](../Inputs/Assumed/README.md)). The lookup tables, the optimizing tuple of the paper and the layout obligations that the QEC stage carries as `requires` are open. |
| 6. Complete paper System schedule generated and admitted | Open | Not admitted: the compiler's report-only listing checks (C5, C6, L1-L3) have not been run on the installed listing (`Pinnacle.sysprog`, md5 4e03c94e, compiled on the machine of the seven-audit standard on 13-14 November 2026 with `SYSC_LISTING_CHECKS=off`, as in the recipe of record). The point is ours, not the paper's. |
| 7. Independent resource VM validates the full-paper listing | Complete | The whole-program listing at the assumed point on the standard machine (`Pinnacle.sysprog`, md5 4e03c94e; [machine](../Inputs/Standard/README.md)) is RESOURCE_VALIDATED by the VM `0a2ebfcc` in strict `--require-specs` mode: D_sys 116,377,453,281,404,243 ns (1,346.96 days, 3.69 years), peak 83,596 qubits of 84,000 (`Reports/HierarchicalRuntime/Pinnacle.system.json`). Caveats: the point is ours (milestone 5; Inputs/Assumed), five capacities are the program's peaks by the standard's rule, and the listing's checks have not been run (milestone 6). |
| 8. Published resource point reproduced or discrepancy reconciled from the admitted full program | Open | The separate equation replay does not establish a compiler/VM resource comparison. |

## What the result establishes about the languages

| Requirement | Evidence and remaining boundary |
|---|---|
| Parameterized algorithm and addresses | The whole program compiles through the logical, QEC and System stages with the existing syntax. |
| Paper code families and physical measurements | The five generalized-bicycle codes, the sparse single-qubit gadgets and their recovery are represented and checked. Products over two or three blocks are lowered as serial merges, not as the paper's bridged gadgets. |
| Contracts across stages | Readable requirements are carried on an entry gadget; the predicates that have no `.qec` form are reported and not carried. |
| Whole architecture and resources | A shared magic engine that keeps its states inside one block has no form in the factory contract, which returns a separate output block ([System](../System/README.md)). |

## Results at the assumed point

- **Runtime of each stage** ([Runtime](../Runtime/README.md)): 47.203 h for the program, 675.471 h for the `.qppm`,
  703.039 h for the `.qec` and 3.69 years for the System listing, per useful sample. The paper's own formula gives
  54.079 h at this point; it prints no runtime there.
- **System listing** (`Pinnacle.sysprog`, md5 4e03c94e): `RESOURCE_VALIDATED` by the independent VM in strict
  `--require-specs` mode, 116,377,453,281,404,243 ns and 83,596 of 84,000 qubits. The recipe, the binaries and the
  caveats are in [the System report](HierarchicalRuntime/Pinnacle.system.json).
- **Requests.** Four T states and one logical measurement per Toffoli, as in the paper (main.tex:934).
- **Success** ([`Pinnacle.success`](../Runtime/Pinnacle.success)): the rows below the paper's model take the paper's own
  sample factor, 0.92385, which is not proved for this program.
- **The paper's equations** ([author model](AuthorModel.md)): their replay finds serial points that agree with the
  paper's rounded one-month entries. It is separate from the compiled program.
