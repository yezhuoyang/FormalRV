# CompactGuardedFrames: a loop of guarded calls, scheduled without expanding it

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

The six listings are outputs of the compiler test
[`compact_frames.ml`](../../../compiler/test/compact_frames.ml) for six machines. Each keeps one loop over a
parameter `n` with two calls per iteration, and its body is the same for `n = 0` and for one billion. From
[`fast.sysprog`](fast.sysprog):

```
gadget guardedCell[data: 2, ancilla: slot + 1, c: slot + 1, syndrome: 0](q, slot) spans 3500 ns:
  @0 ns  measure  basis=Z  data[q]  -> c[slot]
  @300 ns  c[slot] -> decode_syndrome  rounds=1
  @1000 ns  c[slot] -> pauli_frame_update
  when c[slot]:
    @1500 ns  request_ancilla  count=1  ancilla[slot]
    @2500 ns  H  ancilla[slot]
    @3500 ns  release_ancilla  count=1  ancilla[slot]

program[data: 2, ancilla: 2*n, c: 2*n, syndrome: 0]:
  for 0 <= i < n every 3500 ns:
    @0 ns  call guardedCell(0, 2*i)
    @0 ns  call guardedCell(1, i*2 + 1)
```

A call measures its data qubit (300 ns), decodes the record (700 ns) and transfers the selector (500 ns). If the
record is 1, it prepares an ancilla (1000 ns), applies H (1000 ns) and releases it. The caller reserves the full
3500 ns and all services of the gadget even when the branch is skipped. Each call has its own ancilla and record
name. The declaration `ancilla: 2*n` counts names, not live qubits: a released qubit serves later iterations.

## Six machines

One call reserves one gate slot, one decoder, 4 bits/us of classical data and 1 qubit/us of preparation. The
fast machine has twice of each, and four qubits. Halving one service, or leaving three qubits, puts the two
calls in sequence:

| File | Changed capacity | Time bound | Peak qubits for n > 0 |
| --- | --- | --- | --- |
| [`fast.sysprog`](fast.sysprog) | none: gates 2, decoders 2, classical 8 bits/us, ancilla 2 qubits/us, qubits 4 | 3500*n ns | 4 |
| [`gates_one.sysprog`](gates_one.sysprog) | gates 1 | 7000*n ns | 3 |
| [`decoder_one.sysprog`](decoder_one.sysprog) | decoders 1 | 7000*n ns | 3 |
| [`classical_four.sysprog`](classical_four.sysprog) | classical 4 bits/us | 7000*n ns | 3 |
| [`ancilla_one.sysprog`](ancilla_one.sysprog) | ancilla 1 qubit/us | 7000*n ns | 3 |
| [`qubits_three.sysprog`](qubits_three.sysprog) | qubits 3 | 7000*n ns | 3 |

For `n = 0` the time is zero and the two data qubits remain. Routing and factories are not used. The files also
state the lower bounds 2 qubits and `700*n` ns (one decode per iteration), which the resource VM does not check.

## What the scheduler accepts

It schedules one iteration and repeats it. For this, the private names must advance by the same amount in every
iteration, stay inside the frame of their iteration and the declared registers, and be returned. Operation
counts, widths, times and budgets may not depend on the loop variable. Otherwise the compiler keeps the original
schedule and prints the reason. The scheduler tries three priorities and does not claim an optimal result.

## Check

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
```

[`compact_guarded_frames.cases`](../../../ftq_vm/ocaml/test/cases/compact_guarded_frames.cases) validates all
six listings for `n = 0` to `5` with the bounds of the table; every guard is charged as taken. The resource VM
refuses:

| Change | Refusal |
|---|---|
| A longer measurement, so the decode reads the record too early | `RECORD_NOT_READY` |
| A longer decode, so the selector transfer starts too early | `RECORD_UNDECODED` |
| Preparation in 999 ns, which needs 2 qubits/us; or a contract without a decoder | `GADGET_PROFILE_NOT_ADMITTED` |
| A longer gate that outlasts the release; or two calls on one data qubit at once | `QUBIT_BUSY` |
| Names of an earlier iteration used again | `LOOP_PRIVATE_ALIAS`, `SSA_REALLOCATION` |
| No release of the ancilla | `GUARD_RETURNS_STORAGE` |
| A smaller service or qubit capacity; or overlapping calls on the three-qubit machine | `CAPACITY_NOT_ADMITTED` |
| A selector that reads `c[slot + 1]`, outside the register | `REGISTER_BOUNDS` |
| An unknown gadget name | `UNKNOWN_GADGET` |

It validates three changes that the Python VM refuses: a guarded body that starts before the selector transfer
ends (`GUARD_NOT_READY`), overlapping calls that measure one data qubit at different times (`CALL_OWNERSHIP`),
and a gadget without a contract (`MISSING_SPEC`). The rules are listed in
[VM_RULES_PYTHON_ONLY_2026-10-11.md](../../../docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md).

No Lean module checks the files of this folder. The test compares schedules, not quantum meaning.
