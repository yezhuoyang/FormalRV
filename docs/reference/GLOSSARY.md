# Glossary

[Documentation guide](../README.md) · [Conventions](CONVENTIONS.md) · [Architecture](ARCHITECTURE.md)

Names and short forms that the code, the reports and the program files use without explaining them. How to
form a new name is in [Conventions](CONVENTIONS.md).

## The four languages

| Extension | Language | A program states |
|---|---|---|
| `.prog` | [QParam](../../FormalRV/QParam/README.md) | Gates, loops and gadget calls on logical qubits |
| `.qppm` | [QParamPPM](../../FormalRV/QParamPPM/README.md) | Pauli-product measurements and corrections on logical qubits |
| `.qec` | [QParamQEC](../../FormalRV/QParamQEC/README.md) | Merges, extraction rounds and decodes on encoded blocks |
| `.sysprog` | [QParamSys](../../FormalRV/QParamSys/README.md) | Physical operations and system calls with times on a machine |

`QParamSpec`, `QParamSpecPPM`, `QParamSpecQEC` and `QParamSpecSys` are the specification layers of the four:
Hoare triples, cost columns and their proofs. A *stage* is one of a program's four texts, stored as a folder
([layout](../design/PROGRAM_STAGE_FOLDERS.md)). *System* is the `.sysprog` layer.

## Papers and studies

Folders of [`FormalRV/Audit`](../../FormalRV/Audit/README.md).

| Folder | Short | Paper |
|---|---|---|
| `AliceBob` | | Pappalardo et al., Shor's algorithm compiled on cat qubits, arXiv:2610.37839; two chips, LDPC-cat and repetition-cat |
| `Beverland2022` | B22 | Beverland et al., arXiv:2211.07629 |
| `CainXu2026` | CX | Cain, Xu et al. (Oratomic), arXiv:2603.28627 |
| `Gidney2025` | G25 | Gidney, arXiv:2505.15917 |
| `GidneyEkera2021` | GE2021, GE | Gidney and Ekerå, arXiv:1905.09749 |
| `IonQ` | | Häner, Tripier, Young et al., arXiv:2609.05625 |
| `Jacinto2026` | J26 | Jacinto, Gouzien and Sangouard, arXiv:2504.08891 |
| `Pinnacle` | | Webster et al., arXiv:2602.11457 |
| `Zhou2025` | Z25 | Zhou et al., arXiv:2505.15907 |

The others are studies made here, not papers. `Textbook` is textbook Shor on the GE2021 machine, a control.
`GidneyEkera2021Fixed`, `Gidney2025Fixed` and `IonQFixed` run the paper's program at other parameter points.
`CainXuFixedSmallerCode` and `CainXuFixedFixCode` change the code or its logical basis.

Two algorithms are cited by initials: *EH*, Ekerå and Håstad's reduction of factoring to a short discrete
logarithm, and *CFS*, the residue arithmetic of Chevignard, Fouque and Schrottenloher that G25 and Pinnacle use.

## Words in specifications and proofs

| Word | Meaning |
|---|---|
| row | One gadget's specification block as a theorem: its `requires`, `ensures` and cost lines |
| column | One quantity of a row, such as the Toffoli count or the approximation error, with its own proof |
| gadget | A named, parametric piece of a program with its own specification |
| leaf | A statement or gadget whose proof calls no other row |
| capsule | A gate's replacement by measurements, with the theorem that the two agree on the data ([`Descent/Passes`](../../FormalRV/Descent/README.md)) |
| junk | The state a measurement leaves on ancillas and records; the data cannot see it |
| record | A measured bit, addressed by an index expression |
| band | A contiguous range of wires or records, reserved for one register or one gadget |
| frame | In a proof, what a gadget leaves unchanged. In the compiler, the Pauli or Clifford correction carried along instead of applied, and the range of records a gadget body owns |
| port | The wire on which a prepared state enters a gadget, such as the qubits of a `|CCZ⟩` |
| rail | A family of lemmas for one kind of judgment: the basis rail proves values, the cost rail prices |
| weld | The equality between a parsed program and the circuit a hand-written theorem is about |
| word | A basis state of the whole machine, or of one register, read as a number |
| pair action | What a program does to every pair of words `|x⟩⟨y|`; it determines the program's action on every state |
| full-state row | A row whose `ensures` names every wire, so that it holds inside a superposition |
| coherent | Of a gadget: it keeps the superposition of its inputs, including the phase |
| coset | GE2021's encoding of a residue `r` mod `N` as a superposition of `r + jN` |

## Names in Lean

| Name | Meaning |
|---|---|
| `Gate` | Reversible circuits of X, CX and CCX, with Boolean and counting semantics |
| `EGate` | `Gate` with a measurement that resets a qubit |
| `UCom`, `Com` | SQIR's unitary programs, and its programs with measurement |
| `Circ` | The body of a `.prog` gadget, as parsed |
| `SQIRPort` | The namespace of statements ported from the Coq development SQIR |
| `…Measured` | Uses measurement-based uncomputation |
| `…Phys` | A count on physical qubits |
| `#verify_clean name` | An error unless `name` depends only on Lean's three standard axioms; `#verify_rejects` is its opposite, for tests |

## Compiler passes

Diagnostics name a pass by what it does and give its code in brackets. The design pages define the codes;
the same letter and number means different passes in different stages.

- `.prog` → `.qppm`, [`P0`–`P8`](../design/PROG_TO_QPPM_PASSES.md): load, check, elaborate (`P2a` record
  bases, `P2b` controls, `P2c` reversed calls), translate gates to Pauli rotations, merge Cliffords, select a
  template, allocate ancillas, count, emit.
- `.qppm` → `.qec`, [passes by name](../design/QPPM_TO_QEC_PASSES.md); each optional one is an `--opt` option.
- `.qec` → `.sysprog`, [`P0`–`P7`](../design/QEC_TO_SYS_PASSES.md): read, admit, expand, maintain idle blocks,
  insert system calls, allocate addresses, schedule, write the listing. Its checks are `C2` (templates against
  the code), `C4`, `C4b`, `C4c` (system calls, group bounds, record frames), `C5` (allocations never overlap),
  `C6` (capacity, order, loop trips, spans), `K4`–`K6` (a pass kept the operations of the one before) and
  `L1`–`L3` (the final listing against the code and the `.qec`).

The *VM* is the [resource VM](../../ftq_vm/README.md), a separate program that replays a `.sysprog` listing
on a machine description and accepts or refuses it. Its rules, `resource_vm.ml`, use no code of the compiler.
