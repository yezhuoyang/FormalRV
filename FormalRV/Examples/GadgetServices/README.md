# Whole-call service contracts

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These artificial examples declare all six gadget service reservations with units. The independent
VM reads the text directly. `Proofs.lean` also reads the same text and proves canonical primitive
admission, actual source-call expansion, and service admission through whole-call reservations.
No VM result is a Lean premise.

| File | Actual peak qubits | Last primitive (ns) | Reserved until (ns) | Reserved gate slots |
|---|---:|---:|---:|---:|
| disjoint | 2 | 600 | 1500 | 2 |
| sequential | 1 | 1100 | 2000 | 1 |
| nested | 2 | 600 | 1500 | 2 |
| private_calls | 4 | 1100 | 1100 | 2 |
| factory | 3 | 6000 | 6000 | 1 |

`pulse` executes one 100 ns H gate but reserves one gate slot for its 1000 ns call. In `disjoint`,
calls start at 0 and 500 ns on distinct borrowed qubits. Their primitive gates never overlap,
but both slots are reserved from 500 to 1000 ns. Reducing the machine to one gate slot must fail.
`sequential` calls on the same borrowed qubit meet at the 1000 ns boundary and reuse one slot.

`nested` places those two pulse calls inside `outer`. Its profile must reserve two gate slots,
although the expanded primitive peak is one. A parent profile of one must fail. The parent proof
uses the child certificates and their interval/profile bounds; the final admission charges the
parent once. `private_calls` prepares two pairs concurrently, gates them, and explicitly releases
both pairs. `factory` prepares one output, acquires two workspace qubits for production, and
explicitly releases all three; each of its six service reservations is positive and tested.

Run from the repository root:

```sh
dune runtest --root ftq_vm/ocaml
```

The cases of `ftq_vm/ocaml/test/cases/gadget_services.cases` run the five files: the resource
VM's bounds are the peak and the reserved-until time of the table, and it refuses a one-slot
machine (`CAPACITY_NOT_ADMITTED`) and a parent profile of one (`GADGET_PROFILE_NOT_ADMITTED`).
`GadgetServices.machine_check_of_reservations` concludes the existing canonical
machine checker, with exact operation accounting. `CallServiceContract` binds service bounds to
an actual named call, argument binding, expansion, and span. This is a service-resource theorem,
not a complete call-ownership or quantum-correctness theorem. Actual qubit peaks still use the
expanded lifetime proof; private-memory reservations and exclusive borrowed ownership need their
own canonical composition bridge. Missing legacy profiles are not treated as zero demand.

The table distinguishes primitive completion from call return. The latter must bound any claim
about completion of the encapsulated program. Declared service maxima and runtime upper budgets
are not unavoidable-work lower bounds. These examples do not claim optimal runtime.

Mandatory source service admission now runs inside both resource certificate commands.
`ServiceAdmissionControls.lean` checks the primitive-versus-reservation counterexample,
missing/understated profiles, nested child demand, adjacent intervals, empty callees, all six
factory service axes, and repeated call instances of sizes 0, 1, 2, 17, and 129. The repeated
instances are finite regression proofs, not a theorem for every loop count. The generic
`ReservationAdmission.fits_sound` theorem bounds every time, including gaps between instructions.
The Python VM and the concrete scheduler reject calls with missing profiles instead of supplying
defaults. The resource VM refuses a partial profile (`GADGET_PROFILE`); it infers a missing one and
validates that listing, one of the rules listed in `docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`.

## Check this example

The local [Proofs.lean](Proofs.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.GadgetServices.Proofs
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
