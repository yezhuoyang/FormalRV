# CallStorage: which qubits a call uses, keeps and returns

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

The contract of a gadget counts the qubits the call uses at most, and with `returned_ancilla_qubits` the
ancillas it hands to its caller. The listings use the artificial test machine of
[GadgetServices](../GadgetServices/README.md).

| Case | Peak of the call | Returned | Peak of the program | Last instruction ends | Call returns |
|---|---:|---:|---:|---:|---:|
| [`returned_ancilla`](returned_ancilla.sysprog) | 1 | 1 | 1 | 1000 ns | 1000 ns |
| [`returned_magic`](returned_magic.sysprog) | 3 | 1 | 3 | 6000 ns | 6000 ns |
| [`private_pair`](private_pair.sysprog) | 2 | 0 | 4 | 1000 ns | 1000 ns |
| [`borrowed_data`](borrowed_data.sysprog) | 1 | 0 | 3 | 100 ns | 1000 ns |
| [`nested_return`](nested_return.sysprog) | 1 | 0 | 1 | 1100 ns | 1100 ns |

- Preparing an ancilla takes 1000 ns. A magic request takes 5000 ns more and opens two workspace qubits, so the
  peak of `returned_magic` is 1 + 2 = 3. The gadget releases the workspace and returns its output, which the
  caller releases.
- `private_pair` and `borrowed_data` hold two data qubits of the caller that the call does not touch. The budget
  of the call leaves them out; the peak of the program includes them.
- In `nested_return` an inner gadget returns a prepared ancilla to its parent, which applies H (100 ns) and
  releases it.

Four more listings repeat the magic gadget at other addresses: `returned_magic_relocated` (3 qubits, 6000 ns),
`rebound_pair` with two calls at once (6 qubits, 6000 ns), `rebound_pair_sequential` with one after the other (3
qubits, 12,000 ns), and `automatic_nested` with four calls at once through a second gadget (12 qubits, 6000 ns).

## Check

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
```

The cases in [`call_storage.cases`](../../../ftq_vm/ocaml/test/cases/call_storage.cases) validate the table and
test these changes:

| Change | Resource VM |
|---|---|
| The budget leaves out the factory workspace | `GADGET_BUDGET` |
| The contract states a wrong number of returned ancillas | `GADGET_RETURN_SPEC` |
| The caller uses the returned ancilla before the call returns | `QUBIT_BUSY` |
| [`borrowed_reallocation`](controls/borrowed_reallocation.sysprog): the call releases a borrowed ancilla and requests it again | `SSA_REALLOCATION` |
| [`borrowed_release`](controls/borrowed_release.sysprog): the call releases a borrowed ancilla | validated (1,100 ns, 1 qubit) |
| The contract leaves out the number of returned ancillas | validated |

The Python VM refuses the last two (`GADGET_BORROW`, `GADGET_RETURN`). The resource VM reads a release inside a
call as storage that is used up, and it checks the returned count only when it is written. The difference is
listed in [VM_RULES_PYTHON_ONLY_2026-10-11.md](../../../docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md).

In Lean, [CallLifetimeContract.lean](../../QParamSpecSys/CallMemory/CallLifetimeContract.lean) states the same
contract for one call: every prefix of the call stays within its budget (`Certificate.prefix_bound`), borrowed
qubits are still there at the end (`Certificate.borrowed_present`), returned ancillas are ready
(`Certificate.returned_ready`), and the result holds beside any other storage of the caller
(`Certificate.framed`). The resource certificate commands require it at every call. No Lean module checks the
files of this folder, and the contract says nothing about quantum states.
