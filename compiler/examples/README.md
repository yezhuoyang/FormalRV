# Compiler examples: see what lowering adds

These are regression inputs and small demonstrations, not substitutes for the
three papers' workloads. Start with [multiple codes](multicode/README.md) for a
complete compile-and-audit command sequence.

## A joint measurement

[jointZZ.qppm](jointZZ.qppm) contains this gadget (DSL shown with Python highlighting):

```python
gadget jointZZ(a, b):
  measure Z data[a] Z data[b] -> c[0]
```

It measures **parity**, preserving coherence inside the even/odd subspaces.
The lowerer makes the encoded operands, prepared helper, repeated checks,
decoding and returned record explicit. Calls retain their own fresh helper and
record bands. Separate measurements of both data bits would have different
quantum semantics.

For product P, the intended branch map is
$`\rho\mapsto M_b\rho M_b^\dagger`$, with $`M_b=(I+(-1)^bP)/2`$.
The local circuit oracle compares that instrument with the generated circuit.

## What to inspect

| Input | Question illustrated |
|---|---|
| [jointZZ.qppm](jointZZ.qppm) | How do calls and nondestructive parity measurements lower? |
| [checked_measurement.qppm](checked_measurement.qppm) | How is a particular generated measurement checked? |
| [checked_loop.qppm](checked_loop.qppm) | How does a symbolic loop retain its structure at a witness? |
| [checked_general_code.qppm](checked_general_code.qppm) | How are mixed, signed stabilizer rows represented? |
| [checked_descending_return.qppm](checked_descending_return.qppm) | Which measurement record is returned after a descending loop? |
| [checked_descending_nested.qppm](checked_descending_nested.qppm) | How do nested unequal trips keep fresh allocation bands? |
| [multicode](multicode/README.md) | How do fixed layouts, logical transfer and correlated streaming work? |

## Reproduce component checks

From `compiler/`, with OCaml, Dune and Zarith available:

```powershell
dune runtest
dune exec test/qppm_to_qec/surgery_semantics.exe
```

The oracle includes independent ideal-channel calculations and deliberate
corruptions such as missing corrections. It checks small concrete cases; it is
not a proof of arbitrary code distance or fault tolerance.

To export the actual parsed source/target and a certificate obligation:

```powershell
New-Item -ItemType Directory -Force _scratch/readme-demo | Out-Null
dune exec bin/export_lean.exe -- examples/checked_measurement.qppm _scratch/readme-demo/CheckedMeasurement.lean --certificate
```

From the repository root, build the required validation dependency and check the
exported file:

```powershell
lake build FormalRV.Compile.Validation.ValidationTraversal
lake env lean compiler/_scratch/readme-demo/CheckedMeasurement.lean
```

An emitted obligation becomes a certificate only if Lean accepts it. Read the
[compiler proof boundary](../../FormalRV/Compile/README.md): source/target
association, code conditions, noise assumptions and physical admission remain
separate. Saved generated snapshots can predate the current compiler; regenerate
to a scratch directory rather than silently replacing proof inputs.
