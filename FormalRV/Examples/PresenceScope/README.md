# Allocation and retirement scope

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These two QEC files are compiled by `compiler/test/presence_scope.ml`. The source
parameter deliberately collides with a former generated allocation or release binder.
Both actual SysProg outputs carry explicit machine and program specifications.

For positive n, allocation prepares n qubits in 1000 ns, n H gates take 125 ns each,
and retirement follows the final gate. Thus the hand result is n qubits and
1000 + 125*n ns; n=0 performs no work. The printed n=3 witnesses use 3 qubits and 1375 ns.

The independent VM checks n=0,1,3,6, rejects restored capture and premature release,
and varies reset duration and ancilla bandwidth together. Validation: the isolated OCaml
suite and all 478 VM tests pass.

## Check this example

No Lean module checks the files of this folder. From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
