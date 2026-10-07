# Repeated magic requests without scalar capture

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

`compiler/test/magic_scope.ml` compiles these QEC programs with explicit machine,
factory and program contracts. The source count deliberately uses `rv_m` or
`rv_m_1`, names that used to collide with the generated draw-loop binder.

Each program allocates all output qubits, makes n serial requests, releases each
two-qubit private factory workspace at completion, and finally releases the outputs.
For n>0, the hand result is n*output_width + 2 peak qubits and
1000 + n*factory_latency ns. For n=0, both are zero.

| Example | Output qubits per draw | Factory latency | Peak at n=3 | Time at n=3 |
| --- | ---: | ---: | ---: | ---: |
| t_fast | 1 | 500 ns | 5 | 2500 ns |
| t_slow | 1 | 1700 ns | 5 | 6100 ns |
| ccz | 3 | 900 ns | 11 | 3700 ns |

Every factory reserves one gate slot, one decoder, 1 bit/us of classical traffic
and 1 qubit/us of routing throughput throughout its duration. Preparing its two
workspace qubits also costs ceil(2000/latency) qubits/us of ancilla bandwidth.
The VM rejects t_fast at 3 qubits/us and admits it at 4 qubits/us, while its
initial three-output allocation only needs 3 qubits/us.

`SystemMagicScope` proves inherited stride/address and clock preservation, separation
of private identities between draws, and nonoverlap of serial factory service windows.
`Certificate.lean` checks the actual emitted T addresses and releases for arbitrary
counts and iterations and the actual per-request factory and ancilla demands. Its
three canonical whole-program certificates use the printed n=3 witnesses.

The VM checks n=0,1,2,3,7 for all three machines and rejects restored capture, missing
workspace releases and insufficient capacities. The OCaml regression also exercises
nonzero inherited output/workspace bases and clocks without a supplied scalar scope.
These address, scheduling and resource results do not prove the quantum state made
by a factory or universal correctness of every QEC lowering branch.

Validation: all 15 explicit new Lean proof gates and the three canonical resource
certificates pass the final targeted build (4037 jobs). The complete isolated OCaml
regression suite passes, and the independent VM suite passes all 481 tests. No new
axioms or admitted proofs are used.

## Check this example

The local [Certificate.lean](Certificate.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.MagicScope.Certificate
python -m unittest ftq_vm.test_magic_scope
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
