# Resource certificates that include gadget calls

The commands `sys_certify_resources` and `sys_certify_scheduled_resources`
([README](README.md)) prove in Lean that a `.sysprog` listing fits its machine and its stated resource budget.
A certificate for the expanded list of operations is not enough for this. When a call is expanded, the
reservation that the call makes for its whole duration is lost: the qubits it keeps for itself, the services in
its specification, and the time of its return. This page describes the certificate that keeps both views, and
the theorems that move a certificate to renamed qubits or records.

## The two certificates of a command

| Constant | Content | Use |
|---|---|---|
| `vm_certificate` | The operations together with the obligations of the calls | The claim that a listing is admitted |
| `certificate` | The operations only | Theorems about the operations, such as `TextResourceAudit.ScheduledMatches` |

The type of `vm_certificate` is `VMResources.Certificate`, or `VMResources.ScheduledCertificate` for the second
command, which first sorts the operations by time ([VMResources.lean](Commands/VMResources.lean)). It has a
part for the operations and a part for the calls, and both speak about the same file, machine, factory
contracts and budget. The part for the calls, `SourceObligations`, has three fields:

| Field | What it proves |
|---|---|
| `ownership` | A call shares no qubit with another call or operation that overlaps it in time. The whole duration of the call counts |
| `services` | The reservations of all calls together fit the machine and the budget |
| `completion` | Every call returns before the end of the program budget |

The main theorems are:

| Theorem | Statement |
|---|---|
| `Certificate.same_source` | The calls expand to exactly the certified operations |
| `Certificate.qubits` | The peak of the operations and the peak of the reservations are at most the stated number of qubits |
| `Certificate.machine_qubits` | Both peaks are at most the number of qubits of the machine |
| `SourceObligations.reserved_services` | At every time the reserved gates, factories, decoders, classical data, routing and ancilla preparation fit the machine |
| `SourceObligations.call_returns` | Each call ends within the budget |
| `SourceObligations.quantum_exclusion` | Regions that interfere use disjoint sets of qubits |

The first three exist for `ScheduledCertificate` as well. No result of the resource VM is a hypothesis of these
theorems.

A gadget can state which qubits it borrows, keeps and returns, and which records it reads and writes, in a
`resource_interface` clause. The clause is described in
[PublicGadgetInterface](../Examples/PublicGadgetInterface/README.md).

## Example

The listing `rebound_pair` of [CallStorage](../Examples/CallStorage/README.md) calls a factory gadget twice at
the same time, at different addresses:

```
program[data: 0, ancilla: 46, c: 0, syndrome: 0]:
  for 0 <= i < 2 every 0 ns:
    @0 ns  call produceMagic(40 + 3*i)
    @6000 ns  release_ancilla  count=1  ancilla[40 + 3*i]
```

Each call reserves three qubits and one unit of each service for 6,000 ns. The two calls together need 6 qubits
and two units of each service. A machine with one unit of any service is refused. The listing
`rebound_pair_sequential` makes the calls one after the other and needs 3 qubits, one unit of each service and
12,000 ns.

## Renamed qubits and records

A certificate can be used again for a listing that differs only in the names of its qubits and records.
`IdentityTransport.Renaming` ([IdentityTransport.lean](Composition/IdentityTransport.lean)) is a pair of
injective maps, one for qubits and one for records. `OpImage` states that one instruction is the image of
another: the opcode, the start time and the sizes agree, and the operands are renamed. It is checked for each
instruction and does not mention the success of the run.

| Theorem | Statement |
|---|---|
| `memory_run`, `protocol_run` | The interpreters for allocations and for records give the renamed result. A failure stays a failure |
| `execution` | An execution certificate carries over with the same bound on the peak |
| `OpImage.comp` | Two renamings compose |
| `service_load`, `service_peak` ([IdentityServices.lean](Services/IdentityServices.lean)) | The load on each service does not change, factory traffic included |

## How it is checked

`lake build FormalRV.Targets.Examples` builds the listings that use the commands, among them
[DeliveryPorts](../Examples/DeliveryPorts/README.md), [PublicCalls](../Examples/PublicCalls/README.md) and
[SignedExtraction](../Examples/SignedExtraction/README.md).

The listings below have no Lean certificate. The resource VM checks them, with changed copies that it has to
refuse, in `ftq_vm/ocaml/test/cases` (`dune runtest --root ftq_vm/ocaml`):

| Listing in `FormalRV/Examples` | Subject | Runtime | Peak qubits | Case file |
|---|---|---:|---:|---|
| `GadgetServices/parametric_loop`, `parametric_calls` | Calls in a loop and the same calls written out | 1,000 ns | 2 | `parametric_calls` |
| `GadgetServices/timed_parametric_loop` | Three calls in a row on one data qubit | 3,000 ns | 2 | `parametric_calls` |
| `GadgetServices/composite_delayed` | A program moved in time by 700 ns | 4,700 ns | 4 | `clock_translation` |
| `GadgetServices/scoped_offset` | Nested loops and calls with an offset | 4,000 ns | 4 | `scoped_offset` |
| `MixedSystemCalls/mixed_renamed` | Renamed qubits and records, all services | 23,800 ns | 6 | `identity_transport` |
| `MixedSystemCalls/boundary_relocated` | Release, return and reuse at one time | 1,100 ns | 2 | `ordering_transport` |
| `CallStorage/rebound_pair` | Two factory calls at the same time | 6,000 ns | 6 | `rebound_pair` |
| `CallStorage/rebound_pair_sequential` | The same calls one after the other | 12,000 ns | 3 | `rebound_pair` |
| `CallStorage/automatic_nested` | Four nested calls at descending addresses | 6,000 ns | 12 | `automatic_templates` |

## Limits

- A certificate is about one listing at one parameter point. It is not a theorem about the compiler.
- A renaming does not change the number of trips or the amount of work. A listing with other loop counts
  needs its own certificate.
- Renaming compares the fields that the resource checks read. It does not prove that two listings are the same
  quantum operation.
