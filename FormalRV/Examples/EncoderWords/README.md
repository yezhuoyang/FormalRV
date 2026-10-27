# Code-directed encoder certificates

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

Push each requested signed Pauli observable backwards through the encoder word. If $`U^\dagger P U`$ is a positive I/Z word, then $`P(U|0\rangle)=U|0\rangle`$. This is a local gate-word claim, not a scheduled system certificate.

No Lean module checks the files of this folder.

<details>
<summary>Earlier design notes and hand calculations</summary>

These checkpoint notes include retired modules and superseded status claims.

These files are generated from the actual `Css_prep.y_plus` words and their code
declarations.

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

The resource VM remains a separate audit;
the actual machine-sensitive preparation and maintenance listings are in `EncoderPhase`.
No resource conclusion is asserted for these bare local gate words.

Reproduce from `compiler`, with the existing OCaml environment configured:

```text
dune exec --build-dir _build_allocation_extents test/css_prep_validation.exe -- --export-proof ../FormalRV/Examples/EncoderWords
```

From the repository root, run:

```text
python3 -m unittest discover -s ftq_vm -p "test_*.py"
```

## Remaining correspondence obligations

The general theorem interprets addressed gates by the established local matrices, tensor
padding and basis permutations. It is a sound local certificate system. The OCaml array
updates and Gaussian-elimination synthesizer are not universally refined to it.

Exporter/parser correspondence for arbitrary source programs, automatic source-segment identification,
maintenance-channel composition and universal compiler SSA generation remain separate
obligations. These local certificates do not discharge those universal obligations.

</details>
