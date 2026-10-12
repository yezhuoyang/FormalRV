# Bandwidth-aware physical ancilla preparation

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These inputs exercise the `.qec → .sysprog` compiler's fixed-duration allocation batches.
Each input has an explicit machine and program contract. There are no gadget calls, so no
gadget contract is needed. The machine values are engineering assumptions; the GE2021
case uses the existing paper component machine and its distance-27, 729-qubit block width.

An allocation of `n` physical qubits uses batches of at most
`floor(ancilla_bandwidth * reset_ns / 1000)` qubits. Each request still lasts `reset_ns`.
The compiler advances the source clock to completion of all batches, preserves every
physical identity, and keeps the whole block allocated until its last use. A zero-size
allocation emits no request or release. A machine unable to prepare even one qubit at its
authored latency is refused; machine parameters are never increased to obtain admission.

| Input | Ancilla bandwidth | Reset latency | Witness qubits | Authored time lower bound | Concrete upper bound |
|---|---:|---:|---:|---:|---:|
| `bandwidth5` | 5 qubits/us | 400 ns | 17 | 3,400 ns | 4,280 ns |
| `bandwidth20` | 20 qubits/us | 400 ns | 17 | 850 ns | 1,880 ns |
| `bandwidth40` | 40 qubits/us | 400 ns | 17 | 425 ns | 1,480 ns |
| `ge2021_block` | 20 qubits/us | 400 ns | 729 | 36,450 ns | 36,800 ns |

The first three programs apply H to each physical qubit after the entire allocation is
ready. The last program allocates and returns one physical block; it does not implement
the encoded state's initialization circuit. Its 92 requests contain 91 batches of eight
qubits and a final batch of one. Every case declares its exact qubit count as both lower
and upper bound. The compiler retains the symbolic H-loop schedule in the first three
files; their upper bounds are feasible schedules, with no global optimality claim.

Run the resource VM's cases from the repository root:

```text
dune runtest --root ftq_vm/ocaml
```

The cases of `ftq_vm/ocaml/test/cases/ancilla_preparation.cases` hold 198 combinations
(`n=0..65` on three bandwidths) and the paper-sized allocation, which the resource VM
validates, and three negative controls, for bandwidth, overlap and premature release, which
it refuses (`CAPACITY_NOT_ADMITTED` twice, `QUBIT_BUSY`). Two controls carry an unsupported
lower claim: `qubits_min: 730` on the paper-sized block, and a floor of two for a peak of
two when independent qubits can be released separately. The resource VM validates both and
counts nothing for them in `protocol_findings`: it does not read authored lower bounds, one
of the rules listed in `docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`.
Eighteen compiler loop
cases (`compiler/test/loop_frames.ml`) vary allocation width and reset latency (900 and
1,700 ns), checking translated identities, bounded loop periods and whole-block retirement.

This closes the former GE2021 physical-allocation bandwidth blocker. Full encoded-state
preparation, admitted factories, arithmetic gadget contracts, whole-program maintenance,
universal compiler correctness and the three complete paper resource theorems remain
separate obligations.

## Check this example

No Lean module checks the files of this folder. From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
