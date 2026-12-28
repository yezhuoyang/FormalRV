# The contract of a retained rotation

[Compiler proofs](README.md) · [Injection proofs](Injection/README.md) ·
[Checks of the R1 output](PASS_ARCHITECTURE.md)

A `.qppm` file may keep a rotation about a Pauli product as one instruction, `ppmrot`, and the lowering to
`.qec` keeps it too. This page states what the instruction means, how a source rotation is matched with the
emitted one, and which theorems connect the two. The instruction is a specification of a service. How the
service is built from magic states is a separate question.

## Meaning

```
ppmrot(pi/2^5) Z q[0] with 5 magic states anc[0,2) c[0,4)
```

For an ordered Pauli product $`P`$, a sign and a natural exponent $`e`$, the angle and the operation are

```math
\theta = \pm\,\pi/2^{e}, \qquad U = \cos\theta\, I - i \sin\theta\, P, \qquad \rho \mapsto U \rho\, U^\dagger .
```

There is one output branch, and the classical records do not change. The product keeps its order and its
repeated factors. The number of magic states, the workspace band `anc[..)` and the record band `c[..)` are
resource data of the service. They do not enter $`U`$.

## Matching source and target

`RotationMatching.accepted_iff` says exactly when the checker accepts an emitted rotation for a source
rotation. After evaluation at the parameter environment:

- the axis is the source axis, factor by factor, and it is not empty;
- the factors commute one by one: two factors on the same logical qubit have the same Pauli kind. Different
  logical qubits of one code block count as different;
- the sign, the exponent and the number of magic states are the source's;
- both bands are the source's bands, shifted to the allocated base, with ordered endpoints;
- the number of rounds is the code distance, and it is positive.

The emitted text also says `commuting=proved` or `commuting=required`. The checker ignores that word and
tests the factors itself (`flag_independent`, `noncommuting_refused`).

## Theorems

| Theorem | Statement |
|---|---|
| `RotationPrimitive.intertwines`, `unitary`, `trace`, `preserves` | For every real angle, $`U`$ commutes with an encoder that maps the logical product to the physical one. It is unitary, keeps the trace and keeps the code space |
| `CanonicalRotation.correct` | The source semantics of the instruction is $`\rho \mapsto U\rho U^\dagger`$, in every context |
| `CertifiedRotationInstrument.correct` | For a certified `.qec` file with one rotation, the execution on the encoded state, seen on the source registers, is that map |
| `SelectedRotationInstrument.correct` | The same on any selected data qubits, which may be entangled with the others |
| `RotationMatching.resource_manifest` | An accepted rotation has as many rounds as the code distance, ordered bands, and the syndrome demand magic · d · (number of checks) of the source |

## How it is checked

The controls in [Examples/CompilerExport](../Examples/CompilerExport/README.md) use rotations that the
compiler emitted:

- `RotationCertificate.generated`: the outputs for ±XYZ and for an axis with a cancelling YY pair have a
  certificate for every natural exponent. `RotationInstrumentControls.qec_instrument` applies it to arbitrary
  three-qubit inputs.
- `RotationPortControls`: two symbolic qubits of one axis are accepted when they are different and refused
  when they coincide, also with a forged `commuting=proved`. Two logical qubits of one block are accepted.
- `RotationMutationControls.no_quantum_receipt`: nine changed outputs (sign, exponent, magic count, either
  band, rounds, axis, logical index, lost instruction) have no certificate.

The OCaml tests are `rotation_admission` (a wrong number of rounds or a reversed band is refused) and
`rotation_resources` (the bands count in the declared widths and move with a call).

## Limits

- The contract says nothing about how many magic states an angle needs. `prepare_qec --opt synth-rotations`
  replaces retained rotations by certified Clifford+T words.
- An implementation has to prepare, use and return its workspace so that the map above holds on the data. An
  approximate one has to state its error.
- The resource VM refuses a listing with `ppm_rotate`, because the instruction has no physical implementation.
- Fidelity of the magic states, geometry and noise are outside the contract.
