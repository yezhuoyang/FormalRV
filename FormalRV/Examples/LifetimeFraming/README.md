# Gadget lifetime framing

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These hand-calculated examples test the rule that a separately verified gadget runs safely
while its caller retains disjoint qubits. The independent VM reads the actual `.sysprog` text.

| Example | Local peak | Global peak | Last primitive (ns) | Call/program horizon (ns) |
|---|---:|---:|---:|---:|
| data_frame | 1 | 3 | 100 | 1000 |
| private_frame | 2 | 5 | 1200 | 1200 |
| factory_frame | 3 | 5 | 6000 | 6000 |
| retained_frame | 2 | 4 | 2100 | 2100 |
| history_frame | 2 | 5 | 2100 | 2100 |

`data_frame` borrows one of three data qubits. `private_frame` prepares and releases two
private ancillas while the caller retains three data qubits. `factory_frame` additionally
counts the magic output and both factory workspace qubits, which are explicitly released.
`retained_frame` keeps two caller ancillas while the gadget uses two different identities.
`history_frame` allocates and releases five qubits before the gadget uses two: the program's
peak remains five.

The alias control is deliberately valid in isolation but invalid with caller allocations:
changing `preparePair(2)` to `preparePair(0)` in `retained_frame` must fail. The VM reports `DOUBLE_ALLOCATION`. Additional VM
controls reject insufficient machine qubits for caller-plus-private or caller-plus-factory
work, and a program budget that forgets the historical peak after release.

Run from the repository root:

```sh
dune runtest --root ftq_vm/ocaml
```

This suite covers a retained foreign frame during a local run. Arbitrary
interleaving of independently changing frames, full-call private-memory reservations, borrowed
ownership return contracts, and quantum correctness still require further infrastructure.
The concrete timestamps and declared gadget spans do not establish schedule-independent
runtime lower bounds.

## Check this example

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
