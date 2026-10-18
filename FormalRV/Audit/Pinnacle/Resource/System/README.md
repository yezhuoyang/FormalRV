# Pinnacle system verification

[Resource audit](../README.md) · [Hardware inputs](../Inputs/Hardware/README.md)

The full paper has no admitted `.sysprog` or resource VM verdict yet. This
directory is reserved for the same system evidence used by the established
audits: exact input snapshots, compiler settings, generated listing provenance,
VM admission and explicit physical assumptions.

The following connections must be established before promoting a result:

| Connection | Required evidence |
|---|---|
| Algorithm to logical program | Compact processing workspace, residue-prime inputs and the paper's deferred phase handling; no substitution of an inflated Gidney layout |
| Logical program to GB measurements | Sparse seed-orbit decomposition, all gadget gauge checks, expansion edges and bridges for the selected physical code |
| Measurements to physical schedule | The actual extraction circuit and outcome parity; compatible extraction ordering, maintained memory and magic-engine sharing |
| Physical schedule to machine | Complete authored service timings/capacities, explicit rejection policy, matching input and output payloads |
| System result | Full-listing VM admission at the stated RSA-2048 input, with source/stage provenance and remaining error-model assumptions |

The existing surgery declaration represents vertex and deformed checks but
does not directly represent the additional Z-only cycle checks of the cited
measurement gadget. Existing physical system primitives can express those
checks. The [sparse-gadget implementation](../QEC/README.md) uses those primitives
for a complete ideal seed-measurement protocol, with explicit decoder obligations
and checked outcome parity and split recovery. Overlapping logical Pauli gadgets
now have checked physical contractions, signed parity and spectator recovery;
the installed QFT data-readout node is linked to 560 checked physical rows.
Integration with the full logical program, memory and the shared engine remains open.
Its test-machine schedule is not the paper's full physical schedule.

The [published hardware ledger](../Inputs/Hardware/Published.json) deliberately
keeps unspecified machine services open. An equation replay or a checked
individual seed gadget is not a full-program timing result.
