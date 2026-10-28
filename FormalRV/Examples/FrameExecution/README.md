# Executable source-linked logical frames

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

`compiler/test/frame_execution.ml` exports the four complete `.qec` / `.sysprog`
programs below directly through R2, with explicit machine and program specifications.
Each performs one declared logical Pauli frame on one data block.

| Program | Source representative | Physical qubits | Exact runtime |
|---|---|---:|---:|
| steane_x | X[0]X[1]X[2] | 7 | 50 ns |
| steane_y | -Y[0]Y[1]Y[2] | 7 | 125 ns |
| five_y | Y[0]Y[1]Y[2]Y[3]Y[4] | 5 | 80 ns |
| negative_x | -X[0]X[1]X[2] | 7 | 75 ns |

The exact runtimes have concrete upper certificates and lower bounds for every
independently admitted reordering/retiming of the same instruction. Data-qubit lower
bounds match the certified peaks. No sequential multi-instruction optimality claim
is inferred from these single-instruction examples.

## Conditional-frame compiler fix

R2 previously placed overlapping, duplicate or possibly empty selector bands directly
on one frame operation. Such an operation fails canonical record-band admission.
The corrected `CondFrame` branch reuses ordinary guard lowering for those cases.
Each transfer is valid; the original parity groups stay on the guard. Known positive,
disjoint selectors retain the compact direct-frame lowering.

The `conditional_slow` / `conditional_fast` files contain the actual lowering of a
QEC conditional-frame fragment, preceded by a manually authored two-measurement/decode
test harness. They are not represented as full QEC compiler exports. The selected paths have:

| Profile | Frame latency | Classical capacity | Skipped finish | Taken finish | Peak |
|---|---:|---:|---:|---:|---:|
| slow | 2000 ns | 2 bits/us | 5500 ns | 7500 ns | 7 qubits |
| fast | 500 ns | 6 bits/us | 4000 ns | 4500 ns | 7 qubits |

At n=2, transfers carry c[0:1] and c[1] separately. Reserved rates are 1+1 bits/us
on the slow machine and 4+2 bits/us on the fast machine. The independent quantum audit checks
all four measurement outcomes against the original grouped predicate.

## Reusing local proofs in an entangled caller

Caller storage still needs resource admission. The independent eight-qubit audit adds
one explicitly declared data qubit, checks a non-product input and preservation of the
spectator marginal, and verifies peak eight. Leaving the machine at seven qubits is
rejected.

## Validation and boundary

```sh
python3 -m unittest ftq_vm.test_frame_execution
python3 -m unittest discover -s ftq_vm
```

The independent VM checks machine limits and both conditional paths. A separate small
state-vector oracle checks actual frame annotations on every basis vector and a coherent
input, including the two negative source signs. The full compiler regression suite
checks the changed lowering branch.

All 518 independent VM tests pass. Universal QEC compiler correctness
still needs the remaining source-linked lowering/context proofs and automatic assembly.

## Check this example

No Lean module checks the files of this folder. From the repository root:

```sh
python3 -m unittest ftq_vm.test_frame_execution
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
