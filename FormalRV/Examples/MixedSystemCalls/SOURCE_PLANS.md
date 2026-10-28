# Source plans and parametric namespaces

`boundary_release.sysprog` isolates the equal-time boundary. At 1000 ns the sequence is:

1. Release the inner gadget's ancilla.
2. Return from `inner`.
3. Return from `outer`.
4. Let the caller use its borrowed data qubit again.

Its peak is two physical qubits, and completion is 1100 ns. The independent VM checks the same file and
rejects moving caller reuse to 999 ns or the internal release to 1001 ns.

Run the VM checks from the repository root:

```text
python3 -m unittest ftq_vm.test_compiled_maintenance ftq_vm.test_mixed_calls
dune runtest --root ftq_vm/ocaml
```
