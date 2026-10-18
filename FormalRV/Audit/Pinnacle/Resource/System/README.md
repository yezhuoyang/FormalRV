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

## Standard compiler integration route (inspection, 2026-10-18)

The existing `Surgery`, `ExtractSurgery` and `SplitSurgery` statements are the
appropriate production interface. Their `part`/`system` declarations already
describe vertex incidence, parent-check deformation, bridges, logical outcome
products and split frames. The standard staged compiler consumes these through
`Sysc_expand.open_window`, `extract_window`, `decode_window` and `split_window`;
`check_circuit`, `window_certs` and `Sysc_templates.check_window` provide the
existing physical circuit and C2 validation path. This inspection did not change
the compiler or run a new compilation.

There is a concrete reuse point for the cycle checks. A part's existing
`pcokernel` is checked by `Qec_surgery_certificate.check_part` as
`ancilla - rank(PrNew incidence)`. `Pinnacle_code.gadget_from_edges` constructs
the Z-only cycle operators from the null space of that same vertex-edge
incidence. These operators have eigenvalue +1 after the declared edge `|0>`
preparation and commute with the vertex checks and Z deformations. Their
stabilization is therefore entailed by the ideal preparation and check shapes;
**repeatedly extracting them is not a schedule specified by the present
declarations**. Deriving and extracting a chosen basis would be an additional
compiler policy, with explicit syndrome, workspace and timing costs. The basis
and edge ordering must match the retained construction, rather than assuming
that every basis has the same circuit cost. No new language syntax is proposed.

The smallest coordinated production change is to make a single-seed graph
part usable at actual full-program measurement sites, then retain explicit
refusals for the remaining shapes. It requires all of the following existing
interfaces, rather than a separate audit-only compiler:

| Existing interface | Required connection |
|---|---|
| `prepare_qec` catalog import | It currently retains imported `SSym` entries only; authored `SPart`/`SSystem` entries are not selected as measurement implementations. |
| `Surgery_windows_pass.gshape` and `lower_with_windows` | Select a matching checked graph part instead of always calling `Surgery_generator.build`/`generate_system`; reserve and propagate its exact bands through the existing tail mechanism. |
| `Qec_surgery_certificate` and surgery row counts | Check the chosen cycle basis and count all extracted rows consistently with the declared graph and resulting bands. |
| `Sysc_expand` window helpers and existing C2 path | Extract those rows and preserve the required outcome parity and split recovery using the existing physical primitives. |

`--opt surgery-windows` currently requires a symmetry that permutes declared
logical basis rows. Pinnacle's cyclic orbit of nonzero sector products is not
such a basis-row orbit: for GB254 its order is 127 while the entire code has 14
logical qubits. `--opt merge-windows` avoids that symmetry requirement, but
currently handles only top-level, unguarded groups with literal X/Z logical
indices and literal record bands. Neither option presently accepts the sparse
provider or establishes coverage of the full Pinnacle source.

Complete composite measurements have further boundaries. The checked
`Pinnacle_pauli.construct` can attach several Z-edge factors to one parent
check, whereas `PrDeform` permits one and admission rejects duplicate
deformations. Cyclic representatives can agree with a requested logical product
only modulo parent stabilizers; `PrGives` requires an exact signed row product
using new and kept base checks. Finally, `PrBy` names logical-row frames, whereas
the checked sparse protocol also restores parent-check signs with physical
data-Pauli corrections. These obligations must be connected explicitly; omitting
cycle extraction or substituting the generic support graph is not the paper's
sparse construction. Resident magic-engine state sharing remains separate.

The surgery generator/pass, surgery admission/algebra and staged window backend
are actively claimed by other sessions in
[the ownership map](../../../../../docs/codemap/owners.json). Work in the
currently assigned Pinnacle modules or catalog importer alone cannot complete
this integration. Changes to those shared paths require coordination with their
owners; no such edits were made by this investigation.

The [published hardware ledger](../Inputs/Hardware/Published.json) deliberately
keeps unspecified machine services open. An equation replay or a checked
individual seed gadget is not a full-program timing result.
