# GadgetServices: a call reserves its services until it returns

[Examples](../README.md) · [Compiler](../../../compiler/README.md) · [Resource VM](../../../ftq_vm/README.md)

The contract of a gadget states six services beside qubits and runtime: gate slots, factories, decoders,
classical bandwidth, routing bandwidth and ancilla bandwidth. The caller reserves them for the whole call and
does not look inside it. The machines are artificial test machines.

`disjoint` calls the gadget `pulse` twice. Each call contains one `H` of 100 ns and lasts 1000 ns:

```
spec pulse:
  resource { qubits: 1 total, runtime: 1000 ns, gates: 1 total, ... }

gadget pulse[data: 1, ancilla: 0, c: 0, syndrome: 0](q) spans 1000 ns:
  @0 ns  H  data[q]

program[data: 2, ancilla: 0, c: 0, syndrome: 0]:
  @0 ns  call pulse(0)
  @500 ns  call pulse(1)
```

The two gates never overlap. The calls overlap from 500 to 1000 ns, so the program needs two gate slots.

## Five calls worked out

| Listing | Peak qubits | Last instruction ends | Last call returns | Reserved gate slots |
|---|---:|---:|---:|---:|
| `disjoint` | 2 | 600 ns | 1500 ns | 2 |
| `sequential` | 1 | 1100 ns | 2000 ns | 1 |
| `nested` | 2 | 600 ns | 1500 ns | 2 |
| `private_calls` | 4 | 1100 ns | 1100 ns | 2 |
| `factory` | 3 | 6000 ns | 6000 ns | 1 |

- `sequential` calls `pulse` twice on the same qubit. The second call starts when the first returns, at 1000
  ns, and uses the same slot.
- `nested` puts the two calls of `disjoint` into a gadget `outer`. The contract of `outer` must state two gate
  slots, although only one gate runs at a time.
- `private_calls` runs two calls at once. Each prepares two ancillas, applies one `H` and releases them.
- `factory` prepares one output qubit and takes two workspace qubits for the production of a `T` state. It
  releases all three. Its contract uses each of the six services.

The return time of the last call is the runtime of the program. The numbers are requirements of these
schedules. They are not lower bounds.

## The same program on three machines

In `quantified_nested` a wrapper calls two batches of `n` and `m` trips. Each trip prepares one ancilla and,
at the same time, calls `pulse` on a data qubit. It releases the ancilla at the end of the trip. Three more
listings are the same program for other machines, at `n = 3`, `m = 2`:

| Listing | Preparation | One-qubit gate | Ancilla bandwidth | Trip | Runtime |
|---|---:|---:|---:|---:|---:|
| `quantified_nested_fast_prepare` | 400 ns | 100 ns | 3 qubits/us | 400 ns | 2,000 ns |
| `quantified_nested_gate_limited` | 250 ns | 900 ns | 4 qubits/us | 900 ns | 4,500 ns |
| `quantified_nested_slow_prepare` | 1,750 ns | 100 ns | 1 qubit/us | 1,750 ns | 8,750 ns |

A trip takes the longer of preparation and gate, and the runtime is `n + m = 5` trips. One qubit prepared in
400 ns needs `1000/400`, rounded up to 3 qubits/us. Each program needs two qubits, the data qubit and one
ancilla. With no trips it needs only the data qubit.

A machine with other latencies needs another schedule. A machine with less capacity refuses the schedule as it
is.

## The other listings

| Listing | Shows |
|---|---|
| `quantified_nested`, `quantified_nested_zero` | the wrapper with trips of 1000 ns, started at 700 ns and at 0 ns |
| `resolved_batch_scopes` | the batch called `n` times from a loop, with `m + 1` trips each |
| `parametric_calls`, `parametric_loop` | two calls written out, and the same calls from a loop |
| `timed_parametric_loop` | three calls in a row on one data qubit, each beside an ancilla |
| `composite_calls`, `composite_delayed` | two nested gadgets at once, and the same program 700 ns later |
| `scoped_offset` | the program of `composite_calls` with a loop that starts at 2 and calls from a loop |

[VM_CERTIFICATES.md](../../QParamSpecSys/VM_CERTIFICATES.md) lists their runtimes, qubits and test cases.

## Check this example

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
python3 -m unittest ftq_vm.test_batch_machine_variants
```

[`gadget_services.cases`](../../../ftq_vm/ocaml/test/cases/gadget_services.cases) validates the first table,
with the return time as the runtime, and tests these changes:

| Change | Resource VM |
|---|---|
| `disjoint` on a machine with one gate slot | `CAPACITY_NOT_ADMITTED` |
| `nested` with one gate slot in the contract of `outer` | `GADGET_PROFILE_NOT_ADMITTED` |
| `factory` with 0 for any one of the six services | `GADGET_PROFILE_NOT_ADMITTED` |
| A contract that leaves out one service | `GADGET_PROFILE` |
| A service without its unit | `UNIT` |
| A contract that leaves out all six services | validated; the VM measures the services of the body |

The Python VM refuses the last one. The difference is listed in
[VM_RULES_PYTHON_ONLY_2026-10-11.md](../../../docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md).

[`batch_machine_variants.cases`](../../../ftq_vm/ocaml/test/cases/batch_machine_variants.cases) runs the three
machines with (`n`, `m`) = (0, 0), (0, 2), (3, 2) and (11, 4). It refuses each program with less ancilla
bandwidth, no gate slot or one qubit (`CAPACITY_NOT_ADMITTED`).

In Lean, `machine_check_of_reservations`
([GadgetServices.lean](../../QParamSpecSys/Services/GadgetServices.lean)) proves that a program passes the
check of the machine if the reservations of its calls and its peak of qubits fit, and each instruction has the
length that the machine gives. `fits_sound`
([ReservationAdmission.lean](../../QParamSpecSys/Services/ReservationAdmission.lean)) proves that comparing
them at the start of each call is enough for every moment. No Lean module checks the files of this folder.
