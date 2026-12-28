# CallMemory: a call holds its private qubits until it returns

[Examples](../README.md) · [Compiler](../../../compiler/README.md) · [Resource VM](../../../ftq_vm/README.md)

The contract of a gadget says how many qubits a call uses at most. The caller reserves the private ones among
them for the whole call, also after the call has released them. The gadget `delayedPair` shows the difference:

```
spec delayedPair:
  resource { qubits: 2 total, runtime: 2000 ns, ..., ancilla_bandwidth: 2 qubits/us }

gadget delayedPair[data: 0, ancilla: 2, c: 0, syndrome: 0](base) spans 2000 ns:
  @0 ns  request_ancilla  count=2  ancilla[base:base + 1]
  @1000 ns  release_ancilla  count=2  ancilla[base:base + 1]
```

The two ancillas exist for the first 1000 ns. The call reserves two qubits for 2000 ns.

## Nine listings

| Listing | Calls | Live qubits, peak | Reserved qubits, peak | Last instruction ends | Last call returns |
|---|---|---:|---:|---:|---:|
| `overlap` | two `delayedPair`, at 0 and 1000 ns | 2 | 4 | 2000 ns | 3000 ns |
| `touching` | two `delayedPair`, at 0 and 2000 ns | 2 | 2 | 3000 ns | 4000 ns |
| `reverse_touching` | the same, with the later call written first | 2 | 2 | 3000 ns | 4000 ns |
| `nested` | the calls of `overlap` inside a gadget `outer` | 2 | 4 | 2000 ns | 3000 ns |
| `loop` | three `delayedPair`, 1000 ns apart | 2 | 4 | 3000 ns | 4000 ns |
| `outside` | two `delayedPair` beside a data qubit and an ancilla of the caller | 4 | 6 | 4000 ns | 4000 ns |
| `borrowed_private` | two calls, each with one borrowed data qubit and one private ancilla | 3 | 4 | 2000 ns | 3000 ns |
| `borrowed_private_reverse` | the same, with the later call written first | 4 | 4 | 2000 ns | 3000 ns |
| `borrowed` | two calls that use one borrowed data qubit each and no ancilla | 2 | 2 | 600 ns | 1500 ns |

- In `overlap` the two calls are active together from 1000 to 2000 ns, so 2 + 2 qubits are reserved. In `loop`
  at most two of the three calls are active together.
- In `touching` the second call starts when the first returns, and uses the same two qubits.
- In `nested` the contract of `outer` must state 4 qubits, although only 2 are live at any time.
- A borrowed data qubit belongs to the caller and is counted once. `borrowed_private` therefore reserves 2
  data qubits and 2 private ones, not 6 qubits.
- In `borrowed_private_reverse` the request of one call and the release of the other fall on 1000 ns. The
  request is written first, so both ancillas are live for that instant.

## Programs with a parameter

[`symbolic_prepare`](symbolic_prepare.sysprog) prepares one ancilla in each trip of a loop, applies `H` and
releases it:

```
gadget prepare[data: 0, ancilla: base + 1, c: 0, syndrome: 0](base) spans 1100 ns:
  @0 ns  request_ancilla  count=1  ancilla[base]
  @1000 ns  H  ancilla[base]
  @1100 ns  release_ancilla  count=1  ancilla[base]

program[data: 0, ancilla: n, c: 0, syndrome: 0]:
  for 0 <= i < n every 1100 ns:
    @0 ns  call prepare(i)
```

Preparation takes 1000 ns and `H` takes 100 ns, so the program ends at `1100·n` ns. It declares `n` ancilla
names, but one physical qubit is enough, because each ancilla is released before the next is requested. For
`n = 0` it uses none.

[`pulse_family`](pulse_family.sysprog) applies `n` gates of 100 ns to one data qubit from the time `epoch` on
and ends at `epoch + 100·n` ns.

## Check this example

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
python3 -m unittest ftq_vm.test_symbolic_prepare
```

[`call_memory.cases`](../../../ftq_vm/ocaml/test/cases/call_memory.cases) runs the nine listings. For eight of
them the bounds of the resource VM are the reserved peak and the return time of the table. It refuses
`reverse_touching` and these changes:

| Change | Resource VM |
|---|---|
| `reverse_touching` as it is: the later call, written first, does not reuse the two qubits | `CAPACITY_NOT_ADMITTED` |
| `overlap` on a machine with two qubits | `CAPACITY_NOT_ADMITTED` |
| `overlap` with a program budget of two qubits | `PROGRAM_BUDGET` |
| `nested` with a budget of two qubits for `outer` | `GADGET_BUDGET` |
| `touching` with the second call at 1999 ns | `CAPACITY_NOT_ADMITTED` |

The Python VM accepts `reverse_touching`. Section 8 of
[VM_RULES_PYTHON_ONLY_2026-10-11.md](../../../docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md) lists the
difference.

[`symbolic_prepare.cases`](../../../ftq_vm/ocaml/test/cases/symbolic_prepare.cases) runs the calls with index
0, 1, 7 and 99999 one at a time and tests these changes of the loop:

| Change | Resource VM |
|---|---|
| No release | `ANCILLA_LEAK` |
| `H` at 999 ns, before the preparation ends | `QUBIT_BUSY` |
| One trip every 1099 ns | `CAPACITY_NOT_ADMITTED` |
| No ancilla bandwidth | `CAPACITY_NOT_ADMITTED` |
| A program budget of 3299 ns for `n = 3` | `PROGRAM_BUDGET` |

The Python test runs the loop for `n` = 0, 1, 2, 3, 10 and 1000. The cases of `pulse_family` are in
[`scheduled_extraction.cases`](../../../ftq_vm/ocaml/test/cases/scheduled_extraction.cases).

In Lean, [CallMemoryRefinement.lean](../../QParamSpecSys/CallLeases/CallMemoryRefinement.lean) proves that at
every moment of a call the live private qubits are at most the reserved ones (`private_at_prefix`), and that
the live qubits of the program are at most the caller's qubits plus all reservations (`Snapshot.live_bound`).
No Lean module checks the files of this folder.
