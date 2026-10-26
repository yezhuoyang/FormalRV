# Textbook Shor on the Gidney–Ekerå machine

**The same machine, the same code, the same compiler; only the algorithm is the textbook one.** The three
paper audits ask whether a published optimization holds up as a program. This study asks the opposite
question: what do those optimizations buy? It runs textbook Shor through the pipeline that audits
[Gidney–Ekerå 2021](../GidneyEkera2021/README.md) and compares the two.

[Resource findings and every gap](Resource/README.md) · [Inputs](Resource/Inputs/README.md) · [Semantic proofs](Semantic/README.md) · [The paper audits](../README.md)

## The difference in one picture

```text
Gidney–Ekerå:   for each window of 10 bits:   look up a table entry, add it once
                506,616 additions of about 5,360 Toffolis

Textbook Shor:   for each of 4,096 exponent bits:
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
| What does the compiled schedule take? | **10.68 years** per run and 26.1 million qubits on a machine of 30 million, against 13.37 days and 15.7 million for Gidney–Ekerå: 292 times longer, on 583 times the Toffolis | the same compiler and options for both, plus one loop-form option for Textbook; the independent VM validates the listing at exactly these figures, and each of its 38 standalone gadgets alone |
| How long must one run take? | at least 76.8 days for the magic states on 28 factories; at least 369.7 days in our surgery model, because every gate of a multiplication waits for one control qubit (Lean: [TimeFloors](Resource/Logical/SystemBounds/TimeFloors.lean)). Gidney–Ekerå: 3.6 hours by the first calculation | calculations that hold for any schedule |
| Can it succeed at distance 27? | No. The paper's error law expects at least 75 logical failures in the shortest possible run and 5,153 in the compiled one (5,139 on the register alone) | calculation; the idle count is the VM's |
| How many shots does factoring take? | On a machine without logical errors, at most 904: one run succeeds with probability at least 4/(300 π²) = 1.35 × 10⁻³ (the ideal circuit; proved, and written out in the row of the logical-measurement stage) minus at most 2.44 × 10⁻⁴ (the approximation error of its rotations; proved). At distance 27 no number is proved: the logical error of one run, 5,153 expected idle failures, exceeds the whole bound | [error budget](Resource/README.md#the-error-budget-of-one-run-and-the-number-of-shots): Lean theorems for the ideal bound, the approximation error and repeated runs; the VM's count for the idle term |
| What is open in our own tools on this program? | The transform is compiled in a loop form that two of the compiler's own checks prove less of; a lowering pass accepts a chain it cannot overlap; the compile needs 8.4 GB; unreachable gadgets are compiled; the controlled twins carry no printed contract; the point installer does not read the compiler's report | [points U1 to U6](Resource/README.md#open-points-in-our-own-tools-seen-on-this-program) |

The [resource findings](Resource/README.md) list what the textbook circuit assumes without saying: a
control qubit that can act everywhere at once, controlled gates as primitives, free classical constants,
free idle qubits, and a code distance chosen without regard to the program's length.

## Explore or reproduce

The [source](Textbook.prog) is one line of algorithm: a `use` of the textbook program that the
[Textbook proofs](Semantic/README.md) bind, under the distance-27 surface code. Read the
[logical-measurement stage](Textbook.qppm) and the [code-level stage](Textbook.qec) through their `sources`
lists. From the repository root, with the compiler built:

```
main.exe progc FormalRV/Audit/Textbook/Textbook.prog --check
lake build FormalRV.Targets.Textbook
```

The first command checks that the stored stage is the compile of the source. The second builds the Lean
proofs, the Toffoli bound among them. The commands of the timed compile are in the
[resource findings](Resource/README.md#reproduce).
