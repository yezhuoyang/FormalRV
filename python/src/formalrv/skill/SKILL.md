---
name: formalrv
description: Write fault-tolerant quantum programs in Python, prove in Lean what they do, compile them to a timed schedule on a machine, and check its qubits and time. Use for quantum circuits with a correctness proof, for resource estimates that a compiler and a checker stand behind, and for the audited papers on factoring and discrete logarithms.
---

# FormalRV

A program is written once, at the top, and compiled through four languages:

| Class | Language | What one sees there |
|---|---|---|
| `Prog` | `.prog` | gates, measurements and classical control on wires |
| `Qppm` | `.qppm` | Pauli-product measurements and prepared states |
| `Qec` | `.qec` | code blocks, lattice surgery, rounds of checks, decoding |
| `Sys` | `.sysprog` | timed operations on a machine of finite capacity |

Three programs judge, and nothing else does: **Lean** says what is proved, the **compiler** says what is a program, the **resource VM** says what fits on the machine. Python records and shows. An agent explains.

| Topic | For |
|---|---|
| `notebook` | the usual way in a notebook: program, proof, compile, on one page |
| `programs` | everything `Prog` can write, with specifications and sizes |
| `proofs` | `lean.prove`: a claim in kets, checked by Lean; what to do if it is refused |
| `explain` | comments and an overview inside a proof |
| `library` | the long proofs: Shor's algorithm, and a program through all layers of a compile |
| `compile` | machines, verdicts, the compile step by step, the proof that it kept the program, refusals |
| `noise` | where a compiled program can fail, what a fault does, the bounds |
| `results` | the audited papers and the designs, as numbers |
| `layers` | writing `.qppm`, `.qec` and `.sysprog` directly |
| `lean` | the Hoare logic in Lean itself: `%%lean` |

`formalrv.guide("proofs")` prints a topic. The website is https://formalrv.org.
