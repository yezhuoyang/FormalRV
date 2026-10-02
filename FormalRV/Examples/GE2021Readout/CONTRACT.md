# Readout resource contract under review

This contract concerns the complete `readout.sysprog` file at its printed witness:
`bits=1, gSep=1, pieceLen=1, pBase=0, wBase=0, numMults=0, cb=0, dataBlocks=3`.
It is a small instance of the audited GE2021 readout, not the complete RSA-2048 Shor workload.

The storage, service and enclosing whole-file `VMResources.Certificate` proofs pass a fresh
transitive Lean build and the independent full-file audit. [VM_BOUNDARY_AUDIT.json](VM_BOUNDARY_AUDIT.json)
records the exact input hashes, 199 clean-check invocations, a matching full VM execution,
seven accepted controls and eight rejected invalid variants. The independent import took
212.228 seconds; the VM execution and controls together took 308.053 seconds on this run.
These are measured audit costs, not a claim that full-workload verification or retuning is fast.

| Contract field | Meaning at this witness |
| --- | --- |
| Borrowed quantum ports | Exactly `data[0:2186]`, already allocated and ready at entry |
| Exclusion | Borrowed ports are unavailable to overlapping calls for the whole call interval |
| Additional private storage | 684 physical qubits reserved until return |
| Total reserved peak | 2,871 physical qubits, including the 2,187 borrowed qubits |
| Private identities | The actual local allocation and factory-workspace identities of the source; none aliases a borrowed data port |
| Returned quantum ports | The original borrowed ports; no retained private ancilla |
| Readiness | Every returned port is ready by 116,787,945 ns |
| Nested calls | All 243 extraction calls retain their own service and private-memory contracts |
| Protocol at this program entry | No existing classical records; the whole-program protocol proof checks writes, decoding and routing |
| Protocol at program exit | Complete; the whole-program proof also establishes unique SSA writes |

The private reservation includes caller ancillas and the largest concurrent child workspace.
It is not the number of different virtual ancilla addresses used during execution. Addresses
can be reused in time; allocated physical qubits remain charged until explicitly released.

The full-call service envelope is:

| Service | Capacity reserved | Unit |
| --- | ---: | --- |
| Gates | 96 | total |
| Factories | 0 | total |
| Decoders | 12 | total |
| Classical communication | 192 | bits/us |
| Qubit routing | 12 | qubits/us |
| Ancilla preparation | 20 | qubits/us |

These are conservative whole-call reservations. Physical activity can use less; callers do
not inspect idle gaps inside a child to recover capacity. `ReadoutReservations.service_capacities_iff`
gives the six capacity inequalities for the fixed instruction timings. Changing a latency can
change instruction overlap and requires another schedule/admission proof.

The concrete schedule has a proved physical completion bound of 107,127,345 ns and a source
call-return bound of 116,787,945 ns. Its printed budget is 2,916 qubits and 721,740,000 ns.
The scheduling-independent routing-work bound is 85,536,000 ns on the 12-qubits/us machine;
the resident data requires at least 2,187 qubits. The reserved peak is not used as an unjustified
physical lower bound for every alternative schedule.
`ReadoutVM.authored_lower` connects those universal bounds to the actual printed minimum
fields: 2,187 qubits and 12,700 ns. It quantifies over independently admitted schedules of
the same required work.

`ReadoutStorage.localProof` packages storage and nested memory admission. `ReadoutCall` binds
that package to the actual source call. `ReadoutVM` combines it with the saved physical,
ownership and completion certificates. Their proofs use existing composition rules; they do
not rerun the readout interpreter or construct its 1,481,505-instruction trace.

**Remaining public-language work:** the listing still lacks checked `resource_interface`
clauses for `readout`, `surfaceRound` and `surfaceRoundLogicalAncilla`. This document makes the
current proved facts reviewable but does not replace those machine-checked declarations or
claim a general parametric caller/protocol interface. The full Shor arithmetic and factory
contracts also remain separate work.
