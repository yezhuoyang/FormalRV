# Textbook: textbook Shor on the Gidney–Ekerå machine, what the optimizations buy

[FormalRV](../../../README.md) · [Paper audits](../README.md) · [Resource](Resource/README.md) · [Semantic](Semantic/README.md)

**Study.** Not a paper audit: a control. The machine, the distance-27 surface code, the lattice surgery, the
AutoCCZ factories and the compiler recipe are those of the [Gidney–Ekerå 2021 audit](../GidneyEkera2021/README.md);
only the algorithm is textbook Shor (one controlled modular multiplication per exponent bit, schoolbook modular
addition by ripple carry, no windows, lookups or runways) at the RSA-2048 point.

**Result.** One run takes **10.68 years (3,900.8 days) on 26,061,827 qubits**, validated by the resource VM
(`RESOURCE_VALIDATED`, at exactly the compiler's figures) on a machine of 30,064,832 qubits; on the paper's title
machine the compiler refuses the program. It performs at most 1.582 × 10¹² Toffolis, 583 times Gidney–Ekerå's 2.715 × 10⁹
(a Lean theorem on the parsed source). With the same compiler and options, Gidney–Ekerå's code-level stage
compiles to 13.37 days on 15.7 million qubits (a compile, not walked by the VM): textbook Shor is 292 times
longer, each Toffoli compiled at half the cost. On a machine without logical errors at most 904 shots are
expected; at distance 27 no number of shots is proved, because the idle blocks alone are expected to fail 5,153
times in one run.

**State.** Proved in Lean: the source's semantics ([Semantic](Semantic/README.md)), the Toffoli bound, the time
floors and the error budget of one run. Validated: the listing by the VM, and 38 of its 40 reachable gadgets
each validated alone. The stored verdict was taken with an earlier build of the VM (`b4ad3f2b`) and is
not yet rerun with the tree's.

## The difference in one picture

```
Gidney–Ekerå:   for each window of 10 bits:   look up a table entry, add it once
                506,616 additions of about 5,360 Toffolis

Textbook Shor:   for each of 4,096 exponent bits:
                  controlled modular multiplication
                    = 4,098 controlled modular additions
                    = each: add, compare, subtract, uncompute; every gate under one control qubit
                16,785,408 additions of up to 94,257 Toffolis
```

## Findings

| Question | Finding | Evidence |
|---|---|---|
| How many Toffolis? | At most 1.582 × 10¹², 583 times Gidney–Ekerå's | `shCEfree_ceil_rsa` ([Papers.lean](Resource/Logical/SystemBounds/Papers.lean)) |
| Does it fit the paper's 20-million-qubit machine? | No: the idle register alone needs more decoders, classical bandwidth and fresh ancillas than the machine has | the compiler refuses it: 16,391 decoders needed, 12,276 present |
| What does the compiled schedule take? | 10.68 years and 26.1 million qubits, 292 times Gidney–Ekerå's 13.37 days under the same compiler | the VM's verdict ([status](Resource/README.md#status-of-each-stage)) |
| How long must one run take, whatever the schedule? | At least 76.8 days for the magic states on 28 factories; at least 369.7 days in our surgery model, because every gate of a multiplication waits on one control qubit (Gidney–Ekerå: 3.6 hours by the first calculation) | [TimeFloors.lean](Resource/Logical/SystemBounds/TimeFloors.lean) |
| Can it succeed at distance 27? | No: the paper's error law expects at least 75 logical failures in the shortest possible run and 5,153 in the compiled one (5,139 on the register alone) | calculation; the idle count is the VM's |
| How many shots does factoring take? | Without logical errors, at most 904: one run succeeds with probability at least 4/(300 π²) = 1.35 × 10⁻³ less at most 2.44 × 10⁻⁴ of rotation approximation error. At distance 27, none is proved | `expected_shots_le_rsa2048` ([error budget](Resource/README.md#the-error-budget-of-one-run-and-the-number-of-shots)) |
| What does the textbook circuit assume without saying? | A control qubit that acts everywhere at once, controlled gates as primitives, free classical constants, free idle qubits, and a code distance chosen without regard to the program's length | [assumptions T1–T8, Q1–Q4, E1–E5](Resource/README.md#what-the-textbook-circuit-assumes-without-saying) |
| What is open in our own tools on this program? | The transform is compiled in a loop form that two of the compiler's checks prove less of; a lowering pass accepts a chain it cannot overlap; the compile needs 8.4 GB; unreachable gadgets are compiled; the controlled twins carry no printed contract | [U1–U6](Resource/README.md#open-points-in-our-own-tools-seen-on-this-program) |

## Layout

| Path | What it is |
|---|---|
| [`Textbook.prog/`](Textbook.prog) | The source: the distance-27 surface code and a `use` of [`Examples/Shor/Shor.prog`](../../Examples/Shor/Shor.prog), the program the [Semantic](Semantic/README.md) proofs bind |
| [`Textbook.qppm/`](Textbook.qppm) | Its compilation to logical measurements, with the printed success row |
| [`Textbook.qec/`](Textbook.qec) | The code-level stage: every Toffoli one AutoCCZ state |
| [`Textbook.sysprog/`](Textbook.sysprog) | The listing on [`register_tiles.machine`](Resource/Inputs/README.md) at the RSA-2048 point |
| [`Resource/`](Resource/README.md) | Findings, inputs, the Lean counts, floors and error budget, the [layer runtimes](Resource/Runtime/README.md), the compile reports and the VM verdict |
| [`Semantic/`](Semantic/README.md) | The proof chain from addition to modular exponentiation and readout |

## Reproduce

From the repository root, with the compiler built ([compiler guide](../../../compiler/README.md)):

```
main.exe progc FormalRV/Audit/Textbook/Textbook.prog --check
lake build FormalRV.Targets.Textbook
```

The first checks that the stored stage is the compile of the source; the second builds the Lean proofs, the
Toffoli bound among them. The code-level compile, the timed compile (about 10 minutes and 8.4 GB) and the VM's
walk are in the [resource findings](Resource/README.md#reproduce).
