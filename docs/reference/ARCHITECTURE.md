# Architecture

[FormalRV](../../README.md) · [Conventions](CONVENTIONS.md) · [Glossary](GLOSSARY.md) · [Code map](../codemap/README.md)

FormalRV has three parts that meet only in text files:

| Part | Written in | Task | Where |
|---|---|---|---|
| Compiler | OCaml | turns a `.prog` into `.qppm`, `.qec` and `.sysprog` | [`compiler/`](../../compiler/README.md) |
| Resource VM | OCaml | decides whether a `.sysprog` fits its machine | [`ftq_vm/ocaml/`](../../ftq_vm/README.md) |
| Library | Lean | states what each language means, proves programs, passes and rules, and reads the compiler's output back | [`FormalRV/`](../../README.md#repository-map) |

The VM shares no code with the compiler, so an error in the compiler's schedule or in its counting is not
repeated in the check. Lean reads the same program files as the compiler: a theorem about a program is a
theorem about the parsed text, not about a copy of the program written in Lean.

## Layers of the Lean library

Each row builds on the rows above it.

| Layer | Folders |
|---|---|
| Gates, states and channels | `Core`, `Verifier` (the proof gate `#verify_clean`), `Qualtran`, `Framework` |
| Algorithms and arithmetic | `QFT`, `QPE`, `Arithmetic`, `Shor` |
| Proof obligations as data | `Contract` |
| `.prog`: programs and their specifications | `QParam`, `QParamSpec` |
| `.qppm`: Pauli-product measurements | `PPM`, `PauliRotation`, `QParamPPM`, `QParamSpecPPM` |
| `.prog` → `.qppm` | `Descent` |
| `.qec`: codes and surgery | `QEC`, `QParamQEC`, `QParamSpecQEC` |
| `.sysprog`: system calls in time | `System`, `QParamSys`, `QParamSpecSys` |
| Counters over the languages | `Resource` |
| `.qppm` → `.qec` → `.sysprog` | `Compile` |
| Uses of all of it | `Examples`, `Audit`, `Targets` |

The order of the rows is the intended direction of imports. A few imports still go the other way, most of
them for a single lemma module: `Arithmetic` uses the basis-state lemmas of `QParamSpec/Basis`, and parts of
`Shor` are written in the circuit language of `QParam`. New code follows the order.

## Import rules

`ocaml compiler/tools/import_rules.ml` checks them in a few seconds and runs in CI. It needs OCaml 4.14 or later
and no build.

| Rule | Statement |
|---|---|
| R1 | `QEC` does not import `System`: the demand of a program is independent of the hardware that serves it |
| R2 | `QEC` does not import `Shor` or `Audit` |
| R3 | `Resource` imports only `Core` and the syntax of the languages it counts, never a gadget or a proof |
| R10 | in `Contract` and `Shor/ProgramAdapters` no module imports a module of a higher tier (obligation, transfer, syntax, semantics, translation, certificate, composition) |
| R11 | the three lowest tiers import nothing outside their subject: an obligation imports no FormalRV module at all |
| R4 | a paper's audit is imported only by an audit that builds on it, by `Audit/Semantic/CrossPaper` and by `Targets` |
| R5 | `Arithmetic` does not import `Audit`, and `Core` imports only `Core` and the proof gate |
| R6 | no module imports all of Mathlib |

An audit builds on another when its program or machine contains the other paper's: Alice&Bob and Pinnacle on
Gidney2025; Beverland2022, CainXu2026, Jacinto2026, Zhou2025 and the textbook study on GidneyEkera2021; and each
study `X…Fixed` on `X`. The table is `builds_on` in the guard.
Statements that compare papers live in `Audit/Semantic/CrossPaper`, and gadgets that several papers use in
`Audit/SharedGadgets`.

## Obligations and proofs

[`Contract/Obligation.lean`](../../FormalRV/Contract/Obligation.lean) states what must be proved about a gadget:
its action, its layout, its workspace and its cost. The file contains no proof and imports no FormalRV
module. Every obligation takes the circuit language, the state space and the cost as parameters, so the same
statement applies to a gadget written in another language, and `SameAction` relates two implementations
across languages. The instances in `Contract/Instances` connect the obligations to the concrete languages.
[Contract](../../FormalRV/Contract/README.md) describes the tiers.

A specification can be satisfied by accident: a theorem whose premise no input meets is true and says
nothing. An audit therefore also proves that the `requires` clause of its program holds at the paper's
parameters.

## What is proved, checked and assumed

| | Subject |
|---|---|
| Proved in Lean | the meaning of the languages, the Hoare specifications of the gadgets, the passes from `.prog` to `.qppm`, the lowering rules named in [Compile](../../FormalRV/Compile/README.md), the success bound of each audit from its stated premises |
| Checked by a program | the `.qec` and `.sysprog` of a whole paper: certificates of the compiler, and the verdict of the resource VM, which is stored with the hash of the VM's sources |
| Assumed | the machine, the factory contracts, the physical error rates and the premises a paper states without proof; every audit lists its own |

Each audited theorem rests on the three standard axioms of Lean (`propext`, `Classical.choice`, `Quot.sound`).
[`scripts/lean_checks/CheckAxioms.lean`](../../scripts/lean_checks/CheckAxioms.lean) checks this for every
theorem of the library. [`FormalRVChallenge`](../../FormalRVChallenge/README.md) restates the headline theorems
over definitions that can be read in one sitting, and a comparator checks that the library proves exactly
these statements.

## Building

| After a change to | Build |
|---|---|
| one proof | the module: `lake build FormalRV.Arithmetic.Adder` |
| a definition or a statement | the modules that depend on it: `python3 scripts/build/affected_build.py --affected MODULE` lists them |
| a program file | the modules that read it: `python3 scripts/build/build_hoare.py` ([why](../../FormalRV/Targets/README.md#check)) |
| several folders | `lake build FormalRV.Targets.All` |

Some modules at the bottom carry most of the library: a change to `Core/QuantumGate.lean` or `Core/Gate.lean`
rebuilds nearly nine modules in ten, and one to `Arithmetic/Adder.lean` three in four. A new lemma about their
definitions goes into a new module beside them.
