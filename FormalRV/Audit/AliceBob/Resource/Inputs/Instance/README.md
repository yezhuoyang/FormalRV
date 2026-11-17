# The RSA-2048 instance of `AliceBob.prog`

[Machine inputs](../README.md) · [Resource findings](../../README.md) · [Paper guide](../../../README.md)

`rsa2048.inputs` (md5 `5d486b7013b77087e4b4fcb1acb79d3b`) binds the program's parameters at the paper's
point (arXiv:2610.37839v1, Table `tab:algo_parameter_value`): 22,658 primes of 20 bits, `n_e = 1280`,
`w1 = 6`, `w3 = 3`, `w4 = 5`, `κ = 33`. It is the staged compiler's `--point` and the resource VM's
`--inputs`. `spec.args` holds the registers and widths the stages are specialised at.

## The point

| Parameter | Value | From |
|---|---:|---|
| `P` | 22,658 | the paper's `|P|` |
| `m` | 1,280 | `n_e` |
| `w1`, `W1` | 6, 214 | `w1`, `⌈n_e / w1⌉` |
| `ell`, `cl` | 20, 20 | `ℓ`: the reduced exponent has `ℓ` qubits |
| `D` | 31 | `ℓ + ⌈log2 n_e⌉` |
| `w3`, `W3a`, `W3b` | 3, 7, 7 | `w3`, `⌈ℓ / w3⌉` |
| `w4`, `W4` | 5, 4 | `w4`, `⌈ℓ / w4⌉` |
| `f` | 33 | `κ` |
| `maskBits` | 28 | the masking of the accumulator, as in the Gidney2025 audit |
| `top` | 1,686 | the wires of the registers below |

The registers, in the names of `Gidney2025.prog`'s header: the exponent at 0, the exponent sum at 1,280
(three wires a qubit for `D + 2` positions), the accumulator at 1,379, the residue at 1,484, its helper at
1,550, the address at 1,616 and the power products at 1,622 (64 wires). The Fourier readout reads the two
parts of the exponent, `mx = 1152` and `my = 128` qubits, against a phase gradient of `gradBits = 25` qubits
(the paper's `n_φ`) prepared on the exponent sum's wires (`gradBase = dlogBase`).

## The residue system

The paper states the number of primes and their size, and no list: Table `tab:instances` gives 22,658 primes
of 20 bits for an integer of 438,272 bits, and its caption says "we start from a given bit-size, and take all
possible smallest primes". The instance takes the 22,658 smallest primes above `2^19` that pass the conditions the Gidney2025 audit states
for a residue system, with `N`, `g`, `h = g^-d` and `d` of
[`../../../../Gidney2025/Resource/Inputs/Instance/rsa2048.inputs`](../../../../Gidney2025/Resource/Inputs/Instance/README.md):

- each prime has a Lucas certificate (every prime factor of `p − 1` below `823²`): 38,635 primes in
  `(2^19, 2^20]`;
- none divides a window product (701 do and are left out);
- `L ≥ N^214`: the 22,658 smallest, 524,309 to 834,599, give 577 bits above it;
- `2^33 · |L bmod N| < N`: one double swap, −623,269 −715,259 +900,671 +971,357, found by the search of
  `Residue_instance.search_swap` in 309 s.

`Tanf` and `Tbar` are bounds, not tables: the resource VM runs with `FORMALRV_VM_ABSTRACT_TABLE_ARGS=1`, so
every figure is an upper bound over all table values in the stated ranges. No table of discrete logarithms or
of residues is computed here.

The Lean witness of this prime set is `FormalRV/Shor/Witness/RSA2048ResidueAB/` (generated: 46 chunks of
Lucas certificates, the primes and their bounds, the window condition, the discrete logarithms of the window
products). With it the parsed `requires` of the program holds at this point
([`Semantic/Validation`](../../../Semantic/README.md): `point_satisfies_parsed_requires`).

## The record scalars

`recBase = top + cb + R` and `recTop = recBase + P·((W3a − 2)·W3b + 2)`, with `cb` the record bands of the
oracle and of the accumulator's readout (those of `Gidney2025.prog` at this point: an exponent reduction keeps
that program's band of `(D − cl)(D + cl − 2)` records and writes the first `(D − cl)(2 cl − 1)` of them) and
`R = 31,952` the records of the two Fourier readouts: `w + (w − 1)(gradBits − 1)` for `w = mx` and `w = my`. The file also carries
`tSynth`, `synthAnc` and `synthBits`, the tables of the certified Clifford+T words of a rotation, as
Gidney2025's instance states them: the preparation of the phase gradient reads them.

## Reproduce

From the repository root (2 s with the swap given, about 5 min with the search):

```sh
cd compiler && dune build ./analysis/system_sensitivity/export_alicebob_instance.exe && cd ..
compiler/_build/default/analysis/system_sensitivity/export_alicebob_instance.exe \
  FormalRV/Audit/Gidney2025/Resource/Inputs/Instance/rsa2048.inputs OUT \
  --apply-swap 623269 715259 900671 971357
cmp OUT/instance.inputs FormalRV/Audit/AliceBob/Resource/Inputs/Instance/rsa2048.inputs
cmp OUT/spec.args FormalRV/Audit/AliceBob/Resource/Inputs/Instance/spec.args
```

The tool also writes `OUT/certs.txt`, one Lucas certificate a prime, and `OUT/point.txt`, the point as the
witness emitter reads it. The witness is their output (221 s to build, 4.5 GB):

```sh
cd compiler && dune build ./analysis/residue_instance/emit_residue_lean.exe && cd ..
compiler/_build/default/analysis/residue_instance/emit_residue_lean.exe OUT/certs.txt OUT/point.txt \
  FormalRV/Audit/Gidney2025/Resource/Inputs/Instance/rsa2048.inputs . RSA2048ResidueAB --chunk 500 \
  --source export_alicebob_instance
```

`compiler/analysis/system_sensitivity/alicebob_instance_cases.ml` checks that the installed inputs, the point
file and the installed witness are these tools' outputs.
