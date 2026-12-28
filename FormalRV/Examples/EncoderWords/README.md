# EncoderWords: checking an encoder without a state vector

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

The compiler prepares an encoded `|Y+⟩` state with a circuit of `CNOT`, `H`, `S`, `S†` and `X` gates that it
derives from the code. This folder holds the circuits of four codes. `Steane.json`, for example, lists the
checks and the logical operators of the code and then its 16 gates:

```
"gates":[["H",3],["CNOT",3,4],["CNOT",3,5],["CNOT",3,6],["H",2],["S",2],["CNOT",2,4], ... ]
```

| File | Code | Physical qubits | Logical qubits |
|---|---|---:|---:|
| `Steane.json` | Steane | 7 | 1 |
| `Surface3.json` | Rotated surface code, distance 3 | 9 | 1 |
| `Surface5.json` | Rotated surface code, distance 5 | 25 | 1 |
| `TwoLogical.json` | A code with two logical qubits | 6 | 2 |

## The method

The output $`U|0\cdots0\rangle`$ must be stabilized by every check of the code, by the logical Y of its first
logical qubit and by the logical Z of any other. Take each of these Pauli operators $`P`$ and move it backwards
through the circuit: $`U^\dagger P U`$ is again a Pauli operator with a sign. If it consists of `I` and `Z` only
and its sign is positive, it stabilizes $`|0\cdots0\rangle`$, and therefore

```math
P\,U|0\cdots0\rangle = U\,(U^\dagger P U)|0\cdots0\rangle = U|0\cdots0\rangle.
```

This needs no state vector, so the test also covers a surface code block of 625 qubits.

## Check

From the repository root:

```sh
cd compiler
mkdir -p _scratch/encoder_words
dune exec test/css_prep_validation.exe -- --export-proof _scratch/encoder_words
```

[`css_prep_validation.ml`](../../../compiler/test/css_prep_validation.ml) checks the circuits, refuses circuits
with a missing or changed gate, and writes the four `.json` files. It also writes one Lean file for each code,
which states that the general checker accepts the circuit. These Lean files are not kept here, so no Lean module
checks the files of this folder.

The general proofs are in [`Compile/System/Physical`](../../Compile/System/Physical):

| Module | Content |
|---|---|
| `SignedEncoderPrimitives` | The signed rules for one-qubit gates |
| `SignedEncoderTensor` | The same rules next to other qubits |
| `EncoderWirePlacement` | Two swaps bring the operands to any addresses |
| `SignedEncoderTableau` | A whole circuit keeps the meaning of each row |
| `EncoderZeroState` | A positive `I`/`Z` row stabilizes the zero state |
| `EncoderBackwards` | An accepted circuit prepares the required state |
| `EncoderCodeContract` | The complete check for a code declaration |

The proofs cover blocks of at least two qubits. They are about a given circuit, not about the OCaml function
that finds it. [EncoderPhase](../EncoderPhase/README.md) schedules such a preparation on a machine.
