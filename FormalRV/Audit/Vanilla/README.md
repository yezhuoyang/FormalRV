# Vanilla Shor on the Gidney–Ekerå machine

**The same machine, the same code, the same compiler; only the algorithm is the textbook one.** The three
paper audits ask whether a published optimization holds up as a program. This study asks the opposite
question: what do those optimizations buy? It runs textbook Shor through the pipeline that audits
[Gidney–Ekerå 2021](../GidneyEkera2021/README.md) and compares the two.

[Resource findings and every gap](Resource/README.md) · [Inputs](Resource/Inputs/README.md) · [Semantic proofs](Semantic/README.md) · [The paper audits](../README.md)

## The difference in one picture

```text
Gidney–Ekerå:   for each window of 10 bits:   look up a table entry, add it once
                506,616 additions of about 5,360 Toffolis

Vanilla Shor:   for each of 4,096 exponent bits:
                  controlled modular multiplication
                    = 4,098 controlled modular additions
                    = each: add, compare, subtract, uncompute; every gate under one control qubit
                16,785,408 additions of up to 94,257 Toffolis
```

## What the study establishes

| Question | Finding | Evidence |
|---|---|---|
| How many Toffolis? | at most 1.582 × 10¹², 583 times Gidney–Ekerå's 2.715 × 10⁹ | Lean theorem on the parsed source |
| Does it fit the paper's 20-million-qubit machine? | No. Its register alone needs more decoders, classical bandwidth and fresh ancillas than the machine has | the compiler refuses it: 16,391 decoders needed, 12,276 present |
| What does the compiled schedule take? | **10.68 years** per run and 26.1 million qubits on a machine of 30 million, against 13.37 days and 15.7 million for Gidney–Ekerå: 292 times longer, on 583 times the Toffolis | the same compiler and options for both, plus one loop-form option for Vanilla; the independent VM validates the listing at exactly these figures, and each of its 38 standalone gadgets alone |
| How long must one run take? | at least 77 days for the magic states on 28 factories; at least 370 days in our surgery model, because every gate of a multiplication waits for one control qubit. Gidney–Ekerå: 3.6 hours by the first calculation | calculations that hold for any schedule |
| Can it succeed at distance 27? | No. The paper's error law expects at least 75 logical failures in the shortest possible run and 5,153 in the compiled one (5,139 on the register alone) | calculation; the idle count is the VM's |
| How many shots does factoring take? | No number is proved. One run succeeds with probability at least the ideal circuit's success, minus the approximation error of its rotations, minus the logical error. The ideal bound proved for textbook Shor is 3.1 × 10⁻¹⁵ and the approximation error is 2.4 × 10⁻⁴, so the bound is negative at every distance. With the sharpest textbook bound on the ideal circuit (not proved here) and distance 39: about 43 shots of 15 years on about 54 million qubits | [error budget](Resource/README.md#the-error-budget-of-one-run-and-the-number-of-shots): the row of the logical-measurement stage evaluated at the point; calculation |
| What did the audit pipeline miss until now? | The VM could not evaluate a modular power (two rules, landed in `d777bfea` and `0a4dda0a`), took a loop index named `s` inside a time for the unit seconds (fixed in `bb3be521`), could not keep a computed constant abstract through a `case` (fixed in `b4ad3f2b`), and walked the inverse Fourier transform's 8.4 million rotation pairs one by one (fixed by the staged option `distance-loops`, `2cc8093b`); a lowering pass accepted a chain it cannot overlap; the point installer does not read the compiler's report | [findings U1 to U10](Resource/README.md#what-our-own-system-had-to-learn-from-this-program) |

The [resource findings](Resource/README.md) list what the textbook circuit assumes without saying: a
control qubit that can act everywhere at once, controlled gates as primitives, free classical constants,
free idle qubits, and a code distance chosen without regard to the program's length.

## Explore or reproduce

The [source](Vanilla.prog) is one line of algorithm: a `use` of the textbook program that the
[Vanilla proofs](Semantic/README.md) bind, under the distance-27 surface code. Read the
[logical-measurement stage](Vanilla.qppm) and the [code-level stage](Vanilla.qec) through their `sources`
lists. From the repository root, with the compiler built:

```
main.exe progc FormalRV/Audit/Vanilla/Vanilla.prog --check
lake build FormalRV.Targets.Vanilla
```

The first command checks that the stored stage is the compile of the source. The second builds the Lean
proofs, the Toffoli bound among them. The commands of the timed compile are in the
[resource findings](Resource/README.md#reproduce).
