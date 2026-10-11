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

`Artifacts.lean` reads the actual files and proves their complete machine/resource,
ownership, protocol, SSA and upper-bound admission at the declared witnesses.
`Bounds.lean` binds the authored lower fields and proves them for **every independently
admitted reordering and retiming of the same instructions**. Its time proof uses ancilla
service work and machine capacity; its space proof uses the collective release footprint.
It does not infer a universal floor from the selected schedule's observed peak or finish.

The general rules are [AncillaPreparation.lean](../../QParamSpecSys/Machine/AncillaPreparation.lean) and
[ReleaseQubitFloor.lean](../../QParamSpecSys/LowerBounds/ReleaseQubitFloor.lean). Partition and capacity proofs reuse `DecodeBatching`;
space proofs reuse the canonical lifetime ledger. The generic arithmetic is parametric;
the four full text certificates are concrete witness certificates, not full proofs for
every value of `n`.

The paper-sized certificate uses `sys.resource.primitiveParts`: the canonical command
checks the exact source expansion, rejects calls and guards in this mode, and reuses one
segmented memory proof for both source-service and physical admission. `PrimitiveFileAdmission`
assembles existing certificates; it introduces no alternate resource semantics.
`WholeAllocationRelease` proves the complete-allocation release transition from linear
identity/readiness checks. Other releases retain the ordinary interpreter check. These rules
avoid the large repeated computation encountered during this example's original proof build.
An unchanged indexed schedule uses one general named-order proof instead of checking the
same ordering separately for every physical qubit.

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
The universal lower bounds are the Lean theorems of `Bounds.lean`. Eighteen compiler loop
cases (`compiler/test/loop_frames.ml`) vary allocation width and reset latency (900 and
1,700 ns), checking translated identities, bounded loop periods and whole-block retirement.

This closes the former GE2021 physical-allocation bandwidth blocker. Full encoded-state
preparation, admitted factories, arithmetic gadget contracts, whole-program maintenance,
universal compiler correctness and the three complete paper resource theorems remain
separate obligations.

## Check this example

The local [Artifacts.lean](Artifacts.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.AncillaPreparation.Artifacts
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
