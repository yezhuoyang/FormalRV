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

## What the study establishes so far

| Question | Finding | Evidence |
|---|---|---|
| How many Toffolis? | at most 1.582 × 10¹², 583 times Gidney–Ekerå's 2.715 × 10⁹ | Lean theorem on the parsed source |
| Does it fit the paper's 20-million-qubit machine? | No. Its register alone needs more decoders, classical bandwidth and fresh ancillas than the machine has | machine file and the compiler's maintenance rule; the compiler's refusal is not run yet |
| How long must one run take? | at least 77 days for the magic states on 28 factories; at least 370 days in our surgery model, because every gate of a multiplication waits for one control qubit. Gidney–Ekerå: 3.6 hours by the first calculation | calculations that hold for any schedule |
| Can it succeed at distance 27? | No. The paper's error law expects at least 75 logical failures in the shortest possible run | calculation |
| What does the compiled schedule take? | not measured yet: the timed compile needs the shared machine to itself | [status](Resource/README.md#status-of-each-stage) |
| What did the audit pipeline miss until now? | The VM could not bound a modular power; a lowering pass accepted a chain it cannot overlap | [findings U1 to U6](Resource/README.md#what-our-own-system-had-to-learn-from-this-program) |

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
