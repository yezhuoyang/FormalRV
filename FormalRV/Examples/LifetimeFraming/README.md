# Gadget lifetime framing

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These hand-calculated examples test the rule that a separately verified gadget runs safely
while its caller retains disjoint qubits. The proof uses the canonical `Lifetimes.run`
interpreter. The independent VM reads the actual `.sysprog` text; its results are not Lean premises.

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

`LifetimeFraming.run_framed_with_history` lifts the local run into the caller. It preserves
the foreign leases, including readiness times, and gives the bound
`max priorPeak (foreign.length + localPeakBound)`. The examples bind the local operations to
an actual named call through `CallServiceContract`, then use this general rule to prove an
actual prefix of the materialized source program. A further theorem bounds the number of
live physical qubits at every prefix of each local call, using the incoming allocation invariant. The full program certificate independently
checks the canonical lifetime, protocol, machine, and resource obligations. The companion
source-completion certificate checks call return deadlines as well as primitive finishes.

The alias control is deliberately valid in isolation but invalid with caller allocations:
changing `preparePair(2)` to `preparePair(0)` in `retained_frame` must fail. Lean proves both
the isolated success and global rejection; the VM reports `DOUBLE_ALLOCATION`. Additional VM
controls reject insufficient machine qubits for caller-plus-private or caller-plus-factory
work, and a program budget that forgets the historical peak after release.

Run from the repository root:

```powershell
python -m unittest ftq_vm.test_lifetime_framing
python -m ftq_vm.audit --suite LifetimeFraming --lean --report compiler/_scratch/resource-review/LIFETIME_FRAMING_AUDIT.json
```

The audit checks hand expectations, VM results, fresh Lean elaboration, kernel cleanliness,
and unchanged input hashes. It requires both the positive composition proofs and negative
alias proofs. This suite covers a retained foreign frame during a local run. Arbitrary
interleaving of independently changing frames, full-call private-memory reservations, borrowed
ownership return contracts, and quantum correctness still require further infrastructure.
The concrete timestamps and declared gadget spans do not establish schedule-independent
runtime lower bounds.

## Check this example

The local [Proofs.lean](Proofs.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.LifetimeFraming.Proofs
python -m unittest ftq_vm.test_lifetime_framing
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
