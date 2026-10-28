# Concrete upper bounds and independent lower bounds

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

An upper bound comes from a feasible schedule; a lower bound needs compulsory work or dependencies that survive rescheduling. Here the causal extraction floor includes 550 ns measurement plus 10,000 ns decoding. Sequential and parallel schedules can have different admitted completion times and peaks.

No Lean module checks the files of this folder.

<details>
<summary>Earlier design notes and hand calculations</summary>

These checkpoint notes include retired modules and superseded status claims.

All listings contain an explicit machine, helper reservations and a named program
resource contract. `qubits`/`runtime` are upper bounds;
`qubits_min`/`runtime_min` are lower bounds, with `total`/`ns` units.

| Listing | Admitted execution | Declared time interval | Declared qubit interval |
|---|---|---|---|
| `causal.sysprog` | 25,700 ns, 10 qubits | [10,550, 25,700] ns | [9, 20] |
| `parallel.sysprog` | 16,725 ns, 17 qubits | [10,550, 25,700] ns | [9, 20] |
| `service.sysprog` | 16,725 ns, 17 qubits | [2,000, 25,700] ns | [9, 20] |
| `loop_chunks.sysprog` | 8,768 ns, 1 qubit | [8,768, 8,768] ns | [1, 1] |
| `wide_ledger.sysprog` | 411 ns, 65 qubits | [411, 411] ns | [65, 65] |
| `primitive_local.sysprog` | 1,575 ns work, 1,600 ns return, 3 qubits | [1,301, 1,600] ns | [1, 3] |
| `arithmetic_route_history.sysprog` | 7,800 ns, 2 qubits | [3,300, 7,800] ns | [2, 2] |

The resource VM validates equivalent closed arithmetic and refuses free
parameters (`UNBOUND_PARAMETER`) and insufficient routing bandwidth (`CAPACITY_NOT_ADMITTED`).
It validates the listing whose decoder reads the wrong record and counts it in the report-only
findings `read_unwritten` and `syndrome_never_decoded` of `protocol_findings`; a read with no
completed producer is refused by the Python VM (`RECORD_NOT_READY`), under a rule listed in
`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`. These are the cases of
`ftq_vm/ocaml/test/cases/arithmetic_route_history.cases`.

The first three listings are distance-three surface extraction followed by decoding. Machine values
are provisional test assumptions, not a claim about a paper's physical machine.
The sequential and parallel witnesses have identical machine and resource contracts,
including helper reservations.

The causal floor is measurement latency (550 ns) plus decoding latency (10,000 ns)
along an actual shared syndrome record. It applies to every admitted retiming that
preserves the source dependencies. The qubit floor is the nine initial data qubits.

The work example deliberately selects a different proof rule: eight routing requests
cover 32 total qubit operands. At 1,000 ns per request and 16 qubits/us capacity,
routing work forces at least 2,000 ns. This floor is weaker than the causal floor.
It uses exactly the integer service rates charged by the VM, including per-request rounding.

The independent VM compares every quantum and classical identity's ordered instruction stream.

The scheduler regression covers route-bundle invalidation: rerouting one member
invalidates the entire old bundle, even if the next gate uses another member. A
mutation that starts the second route at 1,325 ns is rejected with `ROUTE_REQUIRED`.
The fixed schedule waits until 1,375 ns. Source release does not erase the ordering
obligation to the old bundle's users.

Recompile `parallel.qec` with `parallel.machine` and `parallel.sysspec` for the parallel
listing, or with `service.sysspec` for the work-bound listing. Run `python3 -m unittest ftq_vm.test_scalable_resources` for independent
VM controls, including recompilation of the routing regression.

The distance-25 component's faster schedule passes the VM.

`loop_chunks.sysprog` has 64 opaque `pulse` calls inside a witnessed loop. Its different machine uses a 137 ns one-qubit gate and
one gate slot: mandatory work is `64 * 137 = 8768` ns, exactly matching the schedule. VM controls
increase the gate duration to 138 ns (call span rejected), decrease it to 136 ns
(old work evidence insufficient), then reschedule and update both bounds to 8704 ns.

`wide_ledger.sysprog` has 65 qubits and exactly 411 ns:
three mandatory 137 ns gates share one gate slot. Gates touch indices 31, 32 and 64,
crossing the shared-lease boundaries, while all untouched data remain allocated. VM controls reject 64-qubit capacity and reject the old 411 ns lower bound
after increasing the number of gate slots to two.

The new hand-written fixture uses 1,301 ns preparation, 137 ns gates and an
ancilla bandwidth of 2 qubits/us. Two ancillas plus one borrowed data qubit require three
qubits. Work ends at 1,575 ns, both ancillas are released, and the gadget returns at
1,600 ns. The local data lease becomes ready at
137 ns, while the caller sees it locked until 1,600 ns.

Seven independent VM tests accompany this fixture in
`ftq_vm/ocaml/test/cases/primitive_local_assembly.cases`.

`permuted_ports.sysprog` adds a complete source with two
parallel 137 ns gates, a 750 ns measurement, a 1700 ns decoder, and a private ancilla
prepared in 1250 ns and explicitly released. Physical execution and the opaque call
both finish at 2587 ns with a three-qubit peak. The printed lower bounds are two
qubits and 1700 ns; the latter is a conservative mandatory-decoder bound, not a claim
that the chosen schedule attains it.

The gadget first uses data inputs in order `[1, 0]`. Eight cases of
`ftq_vm/ocaml/test/cases/permuted_ports.cases` check both orders, missing decoding/release,
gate and classical capacities, and changed preparation and measurement latencies. The
resource VM validates both orders and refuses the missing release (`ANCILLA_LEAK`), the
two capacity controls (`CAPACITY_NOT_ADMITTED`) and the two latency controls (`QUBIT_BUSY`,
`RECORD_NOT_READY`). It validates the listing without the decoder and counts its bit in the
report-only finding `syndrome_never_decoded` of `protocol_findings`; an undecoded syndrome
is refused by the Python VM (`PENDING_SYNDROME`), under a rule listed in
`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`.

`looped_private_ports.sysprog` exercises a loop inside a gadget with a different machine:
700 ns preparation, 180 ns gates, one gate slot and 2 qubits/us ancilla bandwidth. Each of
three iterations prepares one fresh ancilla identity, applies two sequential gates and releases
the ancilla. Three declared data qubits plus one live ancilla give a four-qubit peak; the physical
finish is 3260 ns and the opaque return is 3300 ns. The time floor is a conservative ancilla-service work bound, not a tight optimum.

Seven independent VM controls include the initial mistake caught during development: reusing
the same retired ancilla identity in later iterations. Fresh SSA identities preserve the
four-qubit peak because release permits reuse of physical capacity. Missing release, too little
ancilla bandwidth, changed preparation/gate latency and a shortened call span remain rejected.

`permuted_decoder_band.sysprog` uses another machine: 900 ns measurement, 1700 ns decoding,
one decoder and 4 bits/us classical bandwidth. Two parallel measurements produce syndrome
12 and then syndrome 11; the decoder reads band 11:12 at 900 ns.

Five cases of `ftq_vm/ocaml/test/cases/permuted_decoder_band.cases` cover the exact result,
a decoder one nanosecond too early, an omitted syndrome input, no decoder slot and
insufficient simultaneous classical bandwidth. The resource VM gives the exact result and
refuses the early decoder (`RECORD_NOT_READY`) and the two capacity controls
(`CAPACITY_NOT_ADMITTED`). It validates the listing with the omitted syndrome input and
counts that bit in the report-only finding `syndrome_never_decoded`; the Python VM refuses
it (`PENDING_SYNDROME`, a rule listed in
`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`).

`repeated_route_history.sysprog` calls the same two-data-qubit gadget three times. Each call
routes for 700 ns, performs a 300 ns CNOT, measures for 500 ns and decodes for 1100 ns. The
two-qubit peak and 7800 ns upper bound include the whole-call borrowed-qubit reservations.
The printed 3300 ns lower bound is conservative: three decoder jobs require that much service
time on one decoder under every admitted instruction-preserving schedule.

Eight cases of `ftq_vm/ocaml/test/cases/repeated_route_history.cases` cover the result,
3 qubits/us routing bandwidth for two routed qubits over 700 ns, 2 bits/us classical bandwidth
for a 500 ns measurement, decoder capacity, route latency, missing routes/decoding and
overlapping calls with shared borrowed qubits. The resource VM gives the result and refuses
the routing, classical and decoder capacity controls and the overlapping calls
(`CAPACITY_NOT_ADMITTED`) and a longer route latency (`QUBIT_BUSY`). It validates the
listings without the routes and without the decodes, and counts them in the report-only
findings `gate_without_route` and `syndrome_never_decoded`; the Python VM refuses them
(`ROUTE_REQUIRED`, `PENDING_SYNDROME`, rules listed in
`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`).

`variable_call_decoder.sysprog` varies each opaque call's size and duration and follows it
with a nested decoder loop. Its separate machine uses 300 ns preparation, 500 ns measurement,
700 ns decoding, 4 qubits/us ancilla bandwidth and 2 bits/us classical bandwidth.

| Iteration | Private samples | Call interval (ns) | Decoder intervals (ns) |
| --- | --- | --- | --- |
| 0 | 0 | 0 to 0 | none |
| 1 | 1 | 3000 to 3800 | 3800 to 4500 |
| 2 | 2 | 6000 to 7600 | 7600 to 8300; 8300 to 9000 |

Each sample prepares one ancilla for 300 ns, measures for 500 ns and releases it. The retained
data input plus one live private ancilla gives an exact two-qubit peak, including the data
that the gadget never touches. Three samples produce 12 physical instructions. The printed
program bounds are 1 to 2 qubits and 3600 to 9000 ns: the lower time bound follows from 7200
units of reserved classical service work divided by the two-unit capacity. The concrete
schedule supplies the upper bound; optimality is not asserted.

The nine VM regressions vary ancilla/classical bandwidth, decoder count/latency, call spacing,
qubit capacity and SSA freshness, and reject a singleton route in the routed sibling example.

</details>
