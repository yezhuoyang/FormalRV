# Machine-dependent nested batch audit

These are synthetic test machines, not inferred hardware claims about the three papers.
Each program calls a wrapper containing two batches. Every trip prepares one ancilla and calls
an opaque data-qubit pulse concurrently, then releases the ancilla at the trip boundary.
The witness uses three plus two trips, starting at zero.

| Fixture | Preparation | One-qubit gate | Ancilla bandwidth | Trip period | Final time |
|---|---:|---:|---:|---:|---:|
| `quantified_nested_fast_prepare.sysprog` | 400 ns | 100 ns | 3 qubits/us | 400 ns | 2,000 ns |
| `quantified_nested_gate_limited.sysprog` | 250 ns | 900 ns | 4 qubits/us | 900 ns | 4,500 ns |
| `quantified_nested_slow_prepare.sysprog` | 1,750 ns | 100 ns | 1 qubit/us | 1,750 ns | 8,750 ns |

Every nonempty case needs two physical qubits, with no live ancillas on completion. Empty batches
borrow nothing, though the root program still owns its one data qubit. Gadget and program specs,
explicit machine units, full call spans, and release instructions are present in every fixture.

`MachineBatchFamily` quantifies timing, capacity, loop count, ancilla base, and launch epoch.
The feasible period is `max(resetNs, gate1qNs)`. Admission requires two qubits and all six service
capacities. The preparation reservation is `ceil(1000/resetNs)` qubits/us, not one unit per call
regardless of duration. Its admitted capacity implies `1000 <= ancillaBandwidth * resetNs`.
This uses the existing conservative integral-rate model, with half-open reservation windows.

`FastPrepare`, `GateLimited`, and `SlowPrepare` certify the actual parsed programs, including
opaque nested-call ownership. Their instruction-work lower bounds hold for every separately
admitted retiming/permutation of the same instructions. The concrete schedules attain those
bounds. They also instantiate arbitrary-length physical batch upper and lower time theorems;
those symbolic body results are distinct from the finite nested-wrapper certificates.

The batch activates gates and ancilla preparation. It does not exercise decoding, routing,
factory production, or classical traffic. `ftq_vm/ocaml/test/cases/machine_sensitivity.cases`
separately holds an active mixed witness with one machine field changed per case, each refused by
the resource VM. `test_batch_machine_variants.py`
tests each machine at four count pairs and rejects unchanged schedules when ancilla bandwidth,
gate capacity, or physical-qubit capacity is reduced below demand. This distinguishes a timing
change requiring a new schedule from a capacity violation of an existing schedule.

The new inference rule in `QParamSpecSys/BorrowedInference.lean` combines resolved child-region
summaries associatively and proves exact agreement with the canonical borrowed-input scanner.
`BatchBorrowedFamily` proves the batch interface for arbitrary counts. `BatchStorageFamily`
constructs the canonical named physical lifetime contract with that inferred interface, exact
ordering, ready returns, preserved inputs, and an explicit authored runtime-budget condition.
It does not infer quantum semantics or justify an arbitrary compiler output.

`BatchLocalContract.source_proof` additionally seals physical and opaque memory into the
existing `LocalProof` for the actual parsed batch body, with arbitrary count/base/epoch on the
original fixture machine and data input zero. The caller need not re-run the body checkers.
The authored one-billion-nanosecond budget is an explicit count constraint. General automatic
caller-scope reconstruction is now supplied by `ResolvedCallFamily` with proved gadget providers;
`BatchIdentityFamily` removes the zero-data-index restriction. See
[the caller-scope audit](../../QParamSpecSys/CALLER_SCOPE_AUDIT.md) for the precise scope and
remaining universal QEC-to-SysProg compiler correctness obligations.

Independent audit evidence is under `compiler/_scratch/resource-review/`:
`MACHINE_VARIANTS_AUDIT.json` contains source hashes and full VM outputs;
`machine-family-vm-full.log` records 214 passing tests, including all-machine-field mutations.
`inferred-machine-final-checked.log` records 3840 successful Lean build jobs: all new contracts
and machine variants, the small QEC input readers, mixed-call regressions, and the individual
machine-parameter rejection proofs. New theorem gates use only standard Lean axioms, with no
proof holes or native evaluation admitted as proof. An optional extra rebuild of the older
`MixedSystemCalls.MachineSensitivity` dependency chain was stopped in its expensive
`AutomaticComposition` proof; that broader rebuild is not part of this successful target set.
