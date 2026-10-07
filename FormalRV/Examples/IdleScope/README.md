# Positive maintenance inside fresh wrappers

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

`compiler/test/idle_scope.ml` exports these actual R2 helper outputs. They exercise
data-block exclusions, dynamically sized encoded-ancilla families, and a separately
allocated encoded block. They are local lowering fixtures, not complete source QEC
programs. Each SysProg has explicit machine and program specifications.

The [[4,2,2]] code has checks XXXX and ZZZZ. A round takes 7700 ns on these machines;
decoding adds either 2000 or 3500 ns. Those durations come from the gate, reset,
measurement, routing and decoder parameters, with no primitive QEC-cycle parameter.

The eleven listings deliberately use five old generated names as original parameters.
Data examples use two physical four-qubit blocks and exclude one by physical address.
One active round therefore takes 9700 or 11200 ns and peaks at 9 qubits. Family
examples allocate two blocks, maintain both, then retire them: their concrete schedules
take 20400 or 23400 ns and peak at 10 qubits. The single-block example takes
10700 ns and peaks at 6 qubits. The two-check ancilla leases in the encoded-ancilla
cases are conservatively retained until their enclosing round ends.

`Certificate.lean` certifies the actual data wrapper, the slower family wrapper, and
the single-block wrapper. Its data-body freshness theorem is independent of parameter
values. The general `SystemWrapperScope` rule preserves complete materialized
instructions, using the existing canonical operation substitution rather than a new
resource model. It covers consumed sites, workspace, records, payloads and all time
units. Zero-or-one wrapper execution preserves the complete outcome list and errors
of any nested body. These are local scope and execution rules, not a universal proof
of source-code quantum correctness.

The independent VM tests rounds/counts 0 through 3, exclusions at 0, 4 and outside
the data region, exact record addresses, explicit retirement and all used capacity
axes. Restoring the captured name must change the operation trace or fail admission.
The patch-loop control uses two rounds: with one round and only patch 1 active, the
old capture is accidentally invisible. Compiler tests also cover logical frame
selection and a 100000-node sequence without expanding loops or calls.

The bandwidth audit also varies the original round count: 2*n syndrome bits decoded
in 2000 ns require n bits/us. The VM admits n=1,2,3 at that capacity and rejects
one bit/us less. The compiled data example retains an atomic decoder request; this
is a payload check, not an implicit rescheduling or rebatching operation.
Final validation: all 15 new explicit Lean gates and three complete resource certificates
pass the targeted build; the isolated OCaml regression suite passes; all 486 independent
VM tests pass. No new axioms or admitted proofs are used.

## Check this example

The local [Certificate.lean](Certificate.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.IdleScope.Certificate
python -m unittest ftq_vm.test_idle_scope
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
