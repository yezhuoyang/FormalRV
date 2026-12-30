# Architecture

[FormalRV](../../README.md) · [Conventions](CONVENTIONS.md) · [Glossary](GLOSSARY.md) · [Code map](../codemap/README.md)

FormalRV has three parts that meet only in text files:

| Part | Written in | Task | Where |
|---|---|---|---|
| Compiler | OCaml | turns a `.prog` into `.qppm`, `.qec` and `.sysprog` | [`compiler/`](../../compiler/README.md) |
| Resource VM | OCaml | decides whether a `.sysprog` fits its machine | [`ftq_vm/ocaml/`](../../ftq_vm/README.md) |
| Library | Lean | states what each language means, proves programs, passes and rules, and reads the compiler's output back | [`FormalRV/`](#repository-map) |

The VM shares no code with the compiler, so an error in the compiler's schedule or in its counting is not
repeated in the check. Lean reads the same program files as the compiler: a theorem about a program is a
theorem about the parsed text, not about a copy of the program written in Lean.

## The four languages

Each layer exposes one more decision of the estimate and has its own specification language, so a claim is
checked at the layer where it is made.

| Layer | Makes explicit | Language and its logic | Compiled by | Checked by |
|---|---|---|---|---|
| `.prog` | The algorithm and its contract: `requires`, `assumes`, `ensures`, `outcomes`, `resource` | [QParam](../../FormalRV/QParam/README.md), [QParamSpec](../../FormalRV/QParamSpec/README.md) | (authored) | Hoare proofs in Lean |
| `.qppm` | Pauli-product measurements, magic states, Pauli frames, approximation and located noise | [QParamPPM](../../FormalRV/QParamPPM/README.md), [QParamSpecPPM](../../FormalRV/QParamSpecPPM/README.md) | `prepare_qppm`, proved in [Descent](../../FormalRV/Descent/README.md) | Lean: verified passes, transported specifications |
| `.qec` | Codes, lattice surgery, syndrome extraction and decoding | [QParamQEC](../../FormalRV/QParamQEC/README.md), [QParamSpecQEC](../../FormalRV/QParamSpecQEC/README.md), [QEC](../../FormalRV/QEC/README.md) | `prepare_qec`, rules in [Compile](../../FormalRV/Compile/README.md) | Lean surgery theorems; OCaml certificates |
| `.sysprog` | Timed system calls on an explicit machine | [QParamSys](../../FormalRV/QParamSys/README.md), [QParamSpecSys](../../FormalRV/QParamSpecSys/README.md) | `qec_sys_staged` ([compiler](../../compiler/README.md)) | The [resource VM](../../ftq_vm/README.md) |

**The syntax at a glance.** Each language's statements and assertions:

| Layer | Statements | Assertions |
|---|---|---|
| `.prog` | gates (`H`, `CX`, `CCX`, `Rz`, …), `measure q ↦ c[i]`, `when c[i]:`, `for`, `ctrl`, gadget calls, `uncompute` | `requires`, `assumes {{ ket }}`, `ensures {{ ket }}`, `outcomes Pr[…]`, `resource { toffoli, t, clifford, … }` |
| `.qppm` | `measure P -> c[i]`, `prepare`, `ppmrot(θ) P with … magic states`, `frame P`, `when` | the same clauses, with `within ‖Tr_anc(·)‖₁ ≤ E + 2L` and a `noise` header |
| `.qec` | `codes:` (`stab`, `logX`, `logZ`), `alloc`, `prepare`, `merge`, `mergeBatch`, `extract`, `decode`, `split`, `frame on` | `resource { merges, ppms, extracts, decodes, … }` |
| `.sysprog` | `@t ns` `request_ancilla`, `route`, `CNOT`, `measure`, `decode_syndrome`, `pauli_frame_update`, `request_magic`, `call`, `for … every`, `machine { … }` | `spec … resource { qubits, runtime, … }` per gadget and program |

The full specification grammar is [GRAMMAR.md](../../FormalRV/QParamSpec/QParam/GRAMMAR.md); the `.qec`
language is described in [QParamQEC](../../FormalRV/QParamQEC/README.md), the instructions of a `.sysprog` in the
[VM guide](../../ftq_vm/README.md#instruction-reference) and its machine in [MachineSpectable](../../MachineSpectable.md).

## Repository map

| Path | What it holds |
|---|---|
| [`FormalRV/Core`](../../FormalRV/Core/README.md), [`QFT`](../../FormalRV/QFT/README.md), [`QPE`](../../FormalRV/QPE/README.md) | Gates with unitary and density semantics; the SQIR-ported QFT and phase estimation |
| [`FormalRV/Arithmetic`](../../FormalRV/Arithmetic/README.md), [`Shor`](../../FormalRV/Shor/README.md), [`Qualtran`](../../FormalRV/Qualtran/README.md) | Adders, multipliers and lookups with their proofs; Shor's algorithm and its success bounds |
| [`FormalRV/QParam`](../../FormalRV/QParam/README.md), [`QParamSpec`](../../FormalRV/QParamSpec/README.md) | `.prog`: syntax, elaboration, the specification language and its Hoare logic |
| [`FormalRV/Descent`](../../FormalRV/Descent/README.md) | `.prog` → `.qppm`: the compiler passes and their soundness |
| [`FormalRV/PPM`](../../FormalRV/PPM/README.md), [`PauliRotation`](../../FormalRV/PauliRotation/README.md), [`QParamPPM`](../../FormalRV/QParamPPM/README.md), [`QParamSpecPPM`](../../FormalRV/QParamSpecPPM/README.md) | `.qppm`: Pauli-product measurements, rotations, the language, its specifications and certificates |
| [`FormalRV/QEC`](../../FormalRV/QEC/README.md), [`QParamQEC`](../../FormalRV/QParamQEC/README.md), [`QParamSpecQEC`](../../FormalRV/QParamSpecQEC/README.md) | Codes, GF(2) algebra and lattice surgery; the `.qec` language and its resource line |
| [`FormalRV/Compile`](../../FormalRV/Compile/README.md) | `.qppm` → `.qec` and `.qec` → `.sysprog`: rule soundness and translation-validation certificates |
| [`FormalRV/System`](../../FormalRV/System/README.md), [`QParamSys`](../../FormalRV/QParamSys/README.md), [`QParamSpecSys`](../../FormalRV/QParamSpecSys/README.md) | `.sysprog`: the timed language, its reader, machine model and resource certificates |
| [`FormalRV/Resource`](../../FormalRV/Resource/README.md), [`Contract`](../../FormalRV/Contract/README.md), [`Framework`](../../FormalRV/Framework/README.md), [`Verifier`](../../FormalRV/Verifier/README.md) | Resource counters and stage runtimes, the obligation framework, paper claims, the `#verify_clean` gate |
| [`FormalRV/Audit`](../../FormalRV/Audit/README.md) | One folder per paper audit, and the rules, gadgets and inputs they share |
| [`FormalRV/Examples`](../../FormalRV/Examples/README.md) | Worked examples and regression fixtures |
| [`FormalRV/Targets`](../../FormalRV/Targets/README.md) | Build targets: one per paper, `Examples`, and `All` |
| [`compiler/`](../../compiler/README.md) | The OCaml compiler `.prog` → `.qppm` → `.qec` → `.sysprog`, its tests and tools |
| [`ftq_vm/`](../../ftq_vm/README.md) | The independent resource VM (OCaml) and machine points |
| [`python/`](../../python/README.md) | The `formalrv` package: programs, compilation, drawings and Lean checks from Python |
| [`scripts/`](../../scripts/README.md) | Repository guards run by CI, generators and the code map |
| [`docs/`](../README.md) | Design documents, reference, maintenance records, the code map and the [README figures](../readme-figures/README.md) |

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
