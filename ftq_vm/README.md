# FTQ-VM: does this printed schedule fit this machine?

[FormalRV](../README.md) · [Compiler](../compiler/README.md) · [MeasureReset example](../FormalRV/Examples/MeasureReset/README.md) · [Machine fields](../MachineSpectable.md) · [Design documents](../docs/README.md)

The resource VM reads a `.sysprog` listing (its machine block, contracts and timed physical
operations) and recomputes storage, service demand and completion time on its own. It does not
trust the compiler's totals, links no compiler or Lean code, and does not simulate quantum
amplitudes. It has two implementations:

- The OCaml VM, [`ocaml/resource_vm.ml`](ocaml/resource_vm.ml) with
  [`ocaml/symsum.ml`](ocaml/symsum.ml), is the evaluator of record: paper verdicts and machine
  points take its output only. It summarises loops and calls symbolically with exact big
  integers, so paper-scale listings run without expanding every trip. Reference:
  [SYMBOLIC_OCAML.md](SYMBOLIC_OCAML.md).
- The Python VM, [`sysprog.py`](sysprog.py), is a test oracle for small concrete listings. A
  `PASS` from it is a comparison, not an admission. It is retired once the rules only it checks
  are ported to OCaml ([migration plan](../docs/design/PYTHON_TO_OCAML_MIGRATION.md));
  no Python check is added or extended.

Verdicts are stored in machine point folders (machine input, parameter point, listing, compile
report, `vm.json`), installed and verified by the OCaml tool `point_folder` in
[`ocaml/points`](ocaml/points) ([layout and check levels](../docs/design/PROGRAM_STAGE_FOLDERS.md#machine-points)).
Every stored verdict records the SHA-1 of `resource_vm.ml` and `symsum.ml` (`vm_source_sha1`,
`vm_symsum_sha1`): editing either file, even a comment, invalidates every stored machine point
until the VM is run on all of them again.

## Build and run

Requirements: OCaml 5.3 with Dune 3 and Zarith. From the repository root:

```sh
eval $(opam env)
(cd ftq_vm/ocaml && dune build)
ftq_vm/ocaml/_build/default/resource_vm.exe FormalRV/Examples/SystemAudit/factory.sysprog
```

`dune install` in `ftq_vm/ocaml` (opam package `formalrv-vm`) installs the same program as `formalrv-vm`;
the compiler package's `formalrv vm` runs it.

After ten `location` lines (a count of operations and qubit-time), it prints:

```
RESOURCE_VALIDATED: 4 qubits; 6000 ns
5 dynamic instructions summarized in 5 nodes; 0 gadget summaries
Resource admission checked; quantum semantics, classical causality and lower bounds are outside this mode.
```

The [factory example](../FormalRV/Examples/SystemAudit/README.md) holds one resident data qubit,
one prepared output and two factory workspace qubits; the workspace stays charged until its
explicit release. `--json` prints the full verdict. `python3 -m ftq_vm run-symbolic PATH --json`
builds and runs the same OCaml VM and adds SHA-256 provenance of its inputs;
`python3 -m ftq_vm run-sysprog PATH --json` runs the Python oracle.

For a listing compiled from source, see [`MeasureReset`](../FormalRV/Examples/MeasureReset/README.md)
and the [compiler guide](../compiler/README.md#compile-a-small-example): a one-qubit reset,
`RESOURCE_VALIDATED` at 18 qubits, 36,875 ns, 2 decoders and 219 dynamic instructions.

## Verdicts and exit codes

| Status | Exit | Meaning |
|---|---|---|
| `RESOURCE_VALIDATED` | 0 | The printed schedule fits the machine and every checked contract (the default mode) |
| `RESOURCE_BOUND` | 0 | `--bounds-only`: conditional envelopes without allocation admission; `full_resource_validation: false` |
| `ERROR` | 2 | A refusal with a `code`, `message` and `line`, for example `CAPACITY_NOT_ADMITTED`, `PROGRAM_BUDGET`, `RECORD_NOT_READY`, `UNIT` |
| `INCONCLUSIVE` | 3 | A work limit ended the run (`STRUCTURE_LIMIT`, `TIME_LIMIT`, ...); no verdict either way |
| `VM_FAILURE` | 4 | The VM itself failed (I/O, an unhandled exception); never a verdict |

`CAPACITY_NOT_ADMITTED` means a conservative reservation does not fit: a real overload or a loose
envelope, not proof that every schedule fails. Main options (`resource_vm.exe --help` lists all):

| Option | Effect |
|---|---|
| `--json` | Structured verdict |
| `--inputs FILE` | Parameter values: `n=3`, tables `T=[2,7,3]` |
| `--machine FILE` | Require the listing's machine block and factory contracts to equal this file |
| `--require-specs` | Judge on the printed contracts: every called gadget has a complete constant contract, each checked against its body |
| `--provenance` | Add md5 of the listing, machine and inputs and the VM source hashes (always on with `--require-specs`) |
| `--statement K`, `--root "G(args)"` | Walk one piece of the listing; the verdict is then not the listing's |

A verdict of record, as stored in a machine point, is the default mode with
`--json --require-specs --machine M --inputs P`.

## What a verdict establishes

`RESOURCE_VALIDATED` establishes resource upper admission of the printed schedule under its
declared machine: register bounds, allocation and release identities, exclusive qubit use, the
six service capacities, gadget and program upper budgets, and the timing and order of record
reads (`RECORD_NOT_READY`, `RECORD_UNDECODED`, `RECORD_REWRITTEN`).

It does not establish quantum correctness, fault tolerance or a logical error rate, complete
classical causality, or a lower bound or optimality. Two-qubit gates without a route, reads before
decode and similar protocol rules of the Python VM are counted in `protocol_findings` and do not
refuse. Factory internals and maintenance contracts are authored assumptions. A missing paper
routine can be missing from a valid schedule, and changing a machine capacity is a new assumption,
not a repair of the paper's estimate. The VM checks the printed schedule; it does not retime it.

## The resource model

Time is an integer number of nanoseconds. An operation reserves resources on a half-open interval
`[s, s+D)`, so a service ending at `t` is free for an operation starting at `t`. Allocation and
release at the same time keep source order. For `N` items transferred or prepared in `D` ns the
reserved rate is `ceil(1000·N/D)` items/µs.

The six service axes are gate slots, factory slots, decoder slots, classical bits/µs, routed
qubits/µs and prepared ancillas/µs. Overlapping reservations add, and at every time each sum must
stay within its capacity. Physical qubits use a separate live-allocation ledger; an ancilla
register's width is its address space, not a count of simultaneous qubits, and a released
identity is never allocated again.

A call must fit its declared span, qubit budget and service envelope; borrowed inputs are reserved
over their use windows. A loop is summarised, not expanded: a trip of width `D` repeated `N` times
with period `P` has at most `min(N, ceil(D/P))` copies in flight. Unsupported shapes and exhausted
limits refuse.

## Instruction reference

| Instruction | Duration | Reservation or state change |
|---|---|---|
| `H`, `S`, `Sdg`, `X`, `Z` | `gate1q_ns` | One gate slot; the qubit exclusively |
| `CNOT`, `CZ`, `CY` | `gate2q_ns` | One gate slot; both qubits exclusively |
| `measure basis=X`, `measure basis=Z` | `measure_ns` | The qubit exclusively; the output record and its classical traffic |
| `request_ancilla count=N` | `reset_ns` | Allocates N identities at the rate `ceil(1000·N/reset_ns)`; ready at completion |
| `release_ancilla count=N` | 0 | Releases exactly those live allocations |
| `route` | `route_latency_ns` | Its operands exclusively and routing bandwidth |
| `decode_syndrome rounds=k` | `decoder_latency_ns` (plus `input_ns` when given) | One decoder and its input traffic; the records are decoded at completion |
| `request_magic state=... with ...` | its factory contract's `latency` (else `magic_state_latency_ns`) | One factory slot, the workspace, and the contract's internal services; the contract is `factory_autoccz` for AutoCCZ, `factory_ccz` or `factory_y` (when declared) for CCZ or Y, else `factory` |
| `pauli_frame_update` | `pauli_frame_update_ns` | Its operands; record traffic for the conditional form |
| `parity bits=N` | `pauli_frame_update_ns` | N input bits and one output bit of classical traffic |

`idle_extract` and `ppm_rotate` are refused (`IMPLEMENTATION_REQUIRED`): an operation without a
physical implementation gets no zero cost. Streamed decodes, maintained patches (`spec
maintenance`), factory supply and frame tables have their own rules in
[SYMBOLIC_OCAML.md](SYMBOLIC_OCAML.md) and
[VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md](../docs/design/VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md).

A worked fragment, two resident data qubits on a machine with `route_latency_ns: 1000 ns`,
`gate2q_ns: 200 ns`, `measure_ns: 300 ns`, `decoder_latency_ns: 2000 ns` and
`pauli_frame_update_ns: 50 ns`:

```
@0 ns     route  data[0:1]
@1000 ns  CNOT  data[0], data[1]
@1200 ns  measure  basis=Z  data[1]  -> c[0]
@1500 ns  c[0] -> decode_syndrome  rounds=1
@3500 ns  c[0] -> pauli_frame_update  X data[0]
```

The route reserves 2 qubits/µs. The decoded record is usable at 3500 ns. The frame update reads
one bit in 50 ns, which reserves 20 bits/µs: with `classical_data_bandwidth: 32 bits/us` the
listing is `RESOURCE_VALIDATED` (2 qubits, 3,550 ns); with 10 bits/µs it is refused,
`CAPACITY_NOT_ADMITTED`. More complete examples: [SystemAudit](../FormalRV/Examples/SystemAudit/README.md),
[record scheduling](../FormalRV/Examples/RecordScheduling/README.md),
[streaming maintenance](../FormalRV/Examples/StreamingMaintenance/README.md).

## Long runs

A paper listing can take hours. `FORMALRV_VM_PROGRESS_EVERY=S` writes one `PROGRESS` line to
stderr every S CPU seconds (the statements reached and the walk's current frames, outermost
first) and a last line at exit. It is diagnostics only: `ocaml/test/progress_lines.ml` checks
that the verdict is byte for byte the same with and without it. `FORMALRV_VM_TIME_LIMIT` and the
VM's structure limits end a run as `INCONCLUSIVE`.

## Code layout

| Path | Holds |
|---|---|
| `ocaml/resource_vm.ml`, `ocaml/symsum.ml`, `ocaml/vm_progress.ml` | The OCaml VM |
| `ocaml/test/` | Its tests: `vm_verdicts` (fixture listings with `expected.tsv`, and `cases/*.cases`), `vm_equiv` (two builds give the same verdicts), and the loop, cache and progress gates |
| `ocaml/points/` | `point_folder`, the machine point tool |
| `__main__.py`, `symbolic.py` | `python3 -m ftq_vm`: the launcher of both VMs |
| `sysprog.py`, `guard_paths.py` and the other analyses | The Python oracle ([TEXT_SYSPROG.md](TEXT_SYSPROG.md)) |
| `differential/` | Differential campaigns of the OCaml VM against written-out forms and an independent sweep |
| `test_*.py`, `*_cases.py` | Python tests and fixture generators |

## Tests

```sh
dune runtest --root ftq_vm/ocaml          # the OCaml VM's tests
python3 -m unittest ftq_vm.test_sysprog   # one Python test module; CI runs all with pytest
```

A new VM test is OCaml: a listing in `ocaml/test/fixtures` with a row of `ocaml/test/expected.tsv`,
or a case in `ocaml/test/cases`. A change that is not meant to move a verdict is gated by
`vm_equiv BASE CAND` on the corpus. Agreement between the engines is evidence, not a proof that
either is free of bugs.

On Windows, `--reactive-uniform` ends with `VM_FAILURE` (`REACTIVE_PASS`) and gives no verdict: the VM
starts its second pass through the system shell, and `cmd.exe` drops the quotes around the command.
Use Linux or macOS for this option; every other mode, `--require-specs` included, runs on Windows as
well. The tests of the option fail on Windows, and so do the `neutral_cache` runs that make a
temporary or diagnostic file unwritable. CI runs the tests on Linux, where all must pass.
