# Authored system contracts are compiler inputs

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

`parallel_frames.qppm` calls a Steane X-frame gadget on two distinct logical blocks.
The machine charges 50 ns per frame update. Each call has a 7-qubit, 50-ns contract;
the program target is 14 qubits and 50 ns. Both calls begin at zero. Initial data
occupies 14 physical qubits; virtual Pauli-frame updates use no gate, decoder,
factory, preparation, routing, or classical-transfer service in this model.

The driver selects `<source>.machine` and `<source>.sysspec`, or explicit
`--machine FILE --system-spec FILE` arguments. Contracts enter R2 **before** scheduling.
For example, from `compiler`, using the configured OCaml environment:

```text
dune exec --build-dir _build_system_contracts bin/main.exe -- sys ../FormalRV/Examples/ContractInputs/parallel_frames.qppm -o ../FormalRV/Examples/ContractInputs/parallel_frames.qec
```

The first `.sysspec` format accepts constant named resource envelopes with explicit units.
Gadgets require qubits, runtime, and all six service reservations. A program contract
requires qubits and runtime. Unknown gadgets, missing units, malformed/incomplete
profiles, duplicates, and conflicting carried contracts are rejected. During bounded
concrete scheduling, each called gadget's implementation is checked against its
authored qubit/time envelope and service profile; the selected program schedule is
checked against its envelope. Symbolic or otherwise unsupported scheduling still
requires the separate Lean/VM admission path; compilation is not a resource proof.

`scripts/tests/test_system_contract_input.py` tests the actual driver and independent VM,
including understated qubit/time bounds. `compiler/test/system_contract_input.ml`
also tests the R1/R2 API and contract parser. The source-linked quantum and resource
proofs for the corresponding Steane frame case are in `../DirectFrames/steane_x.lean`.
