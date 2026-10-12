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

No Lean module checks the files of this folder.

The batch activates gates and ancilla preparation. It does not exercise decoding, routing,
factory production, or classical traffic. `ftq_vm/ocaml/test/cases/machine_sensitivity.cases`
separately holds an active mixed witness with one machine field changed per case, each refused by
the resource VM. `test_batch_machine_variants.py`
tests each machine at four count pairs and rejects unchanged schedules when ancilla bandwidth,
gate capacity, or physical-qubit capacity is reduced below demand. This distinguishes a timing
change requiring a new schedule from a capacity violation of an existing schedule.
