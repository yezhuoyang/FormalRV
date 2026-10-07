# Code-directed encoder certificates

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

Push each requested signed Pauli observable backwards through the encoder word. If $`U^\dagger P U`$ is a positive I/Z word, then $`P(U|0\rangle)=U|0\rangle`$. [Certificates](Certificates.lean) derives the exported codes’ stabilizers and logical observables without evaluating a statevector. This is a local gate-word claim, not a scheduled system certificate.

## Current evidence boundary

The earlier checkpoint below names proof files that are no longer present: `PhysicalCertificates.lean`. Those claims do not provide a current certificate.

Current local source: [Certificates.lean](Certificates.lean), [Steane.lean](Steane.lean), [Surface3.lean](Surface3.lean), [Surface5.lean](Surface5.lean), [TwoLogical.lean](TwoLogical.lean). File presence is an inventory check, not a fresh proof build.

## Check a current certificate

From the repository root:

```sh
lake build FormalRV.Examples.EncoderWords.Certificates
```

This checks the selected component; it is not a whole-paper theorem.

<details>
<summary>Earlier design notes and hand calculations</summary>

These checkpoint notes include retired modules and superseded status claims.
Use the current source inventory and checks above for present evidence.

These files are generated from the actual `Css_prep.y_plus` words and their code
declarations. Each `accepted` theorem runs the Lean backwards checker in the kernel.
`Certificates.lean` applies the general soundness theorem to obtain a normalized
output state satisfying every declared stabilizer, logical Y0 and spectator logical Z.
The requested row lists are proved nonempty by the framework.

| Code | Physical qubits | Logical qubits | Gates | Checked observables |
|---|---:|---:|---:|---:|
| Steane | 7 | 1 | 16 | 7 |
| Surface distance 3 | 9 | 1 | 16 | 9 |
| Surface distance 5 | 25 | 1 | 46 | 25 |
| LP2 | 6 | 2 | 11 | 6 |

The proof does not evaluate a quantum matrix or statevector. Signed Pauli rows are
propagated backwards through the gate word, then checked to be positive I/Z rows.
The following reusable proofs justify that computation:

- `SignedEncoderTensor`: the local signed rules inside arbitrary Pauli spectators.
- `EncoderWirePlacement`: two swaps place distinct operands at any addresses.
- `SignedEncoderTableau`: all finite addressed words preserve the exact tensor interpretation.
- `EncoderZeroState`: positive I/Z acceptance implies stabilization of the normalized zero state.
- `EncoderBackwards`: backwards acceptance implies the requested output eigenstate.
- `EncoderCodeContract`: reads all obligations from the code declaration and assembles the result.

The addressed word representation currently covers widths at least two. A single-qubit
instruction uses an arbitrary distinct spectator address; its local matrix acts as identity
on that spectator. The wire-placement proof covers reversed and distant operands, including
a 625-wire coordinate check. One-qubit local matrices are separately proved in
`SignedEncoderPrimitives`; this is not a unified arbitrary-width parser theorem yet.

`QUANTUM_AUDIT.json` records an independent numerical audit. The Python audit evolves
basis amplitudes directly, without using the compiler's symplectic update or the Lean
checker. It tests the exact signed operators, including logical Y as i X Z. The 25-qubit
example occupies 8192 basis states; the sparse audit avoids allocating all 2^25 entries.
All positive observable errors were zero and all wrong-phase Y errors were approximately
2. The exact conclusions come from Lean, not the numerical tolerance.

Both Lean and the independent audit reject replacing S with S-dagger. The audit hashes
the eight generated Lean/JSON artifacts. The resource VM remains a separate audit;
the actual machine-sensitive preparation and maintenance listings are in `EncoderPhase`.
No resource conclusion is asserted for these bare local gate words.

Reproduce from `compiler`, with the existing OCaml environment configured:

```text
dune exec --build-dir _build_allocation_extents test/css_prep_validation.exe -- --export-proof ../FormalRV/Examples/EncoderWords
```

From the repository root, set `LEAN_NUM_THREADS=2`, then run:

```text
lake build  FormalRV.Examples.EncoderPhase.Strict
python scripts/vm_audits/audit_encoder_words.py FormalRV/Examples/EncoderWords/QUANTUM_AUDIT.json
python -m unittest discover -s ftq_vm -p "test_*.py"
```

## Remaining correspondence obligations

The general theorem interprets addressed gates by the established local matrices, tensor
padding and basis permutations. It is a sound local certificate system. The OCaml array
updates and Gaussian-elimination synthesizer are not universally refined to it; these
four exported outputs are individually checked. `EncoderPrimitiveRefinement` and
`EncoderSingleRefinement` now prove exact equality with the existing addressed CNOT and
padded H/S/S-dagger/X operators, for every distinct in-range address pair.
`EncoderExecution` transports the whole code contract; `PhysicalCertificates.lean` applies
it to all four words. No global phase is quotiented away.

`SystemEncoder` now strictly recognizes every operation of a supplied physical encoder
segment, rejecting unknown operations, side effects, invalid ranges and address mismatches.
The real `EncoderPhase` segments pass it under all four machine profiles. Exporter/parser
correspondence for arbitrary source programs, automatic source-segment identification,
maintenance-channel composition and universal compiler SSA generation remain separate
obligations. These local certificates do not discharge those universal obligations.

</details>
