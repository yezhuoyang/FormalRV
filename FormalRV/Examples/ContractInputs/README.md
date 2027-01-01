# Authored system contracts are compiler inputs

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

`parallel_frames.qppm` calls a Steane X-frame gadget on two distinct logical blocks.
The machine charges 50 ns per frame update. Each call has a 7-qubit, 50-ns contract;
the program target is 14 qubits and 50 ns. In the stored listing both calls begin at zero. Initial data
occupies 14 physical qubits; virtual Pauli-frame updates use no gate, decoder,
factory, preparation, routing, or classical-transfer service in this model.

The machine and the contracts are the arguments `--machine FILE` and `--system-spec FILE` of the
compiler from `.qec` to `.sysprog`:

```text
qec_sys_staged parallel_frames.qec --machine parallel_frames.machine --system-spec parallel_frames.sysspec --maintenance none -o OUT.sysprog
```

The compiler places the two calls one after the other, so it refuses this target by name: ``the schedule of
`program` spans 100 ns, above its authored runtime 50 ns``. It compiles the program with a target of 100 ns.

A `.sysspec` file states named resource envelopes with explicit units. Gadgets require qubits, runtime,
and all six service reservations. A program contract requires qubits and runtime. Unknown gadgets, missing
units, malformed or incomplete profiles and duplicates are refused. The compiler requires a contract for every
gadget and prints it in the listing; the resource VM then checks each body against its contract. Compilation
is not a resource proof.

`compiler/test/qec_to_sys/system_contract_input.ml` tests the parser and the required contracts. No Lean module
checks the files of this folder.
