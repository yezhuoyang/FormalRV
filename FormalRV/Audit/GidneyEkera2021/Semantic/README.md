# Gidney–Ekerå: what the program means

[Paper guide](../README.md) · [Resource findings](../Resource/README.md)

The semantic audit proves contracts of the **parsed source** and transports them to its logical-measurement artifact. The physical schedule and its resource verdict have a separate evidence chain.

## Read the proof as Hoare logic

A caller uses a callee's contract and preserves the surrounding state:

```math
\frac{\{P\}\ \mathrm{lookup}\ \{R\}
\quad \{R\}\ \mathrm{add}\ \{S\}
\quad \{S\}\ \mathrm{unlookup}\ \{Q\}}
{\{P\}\ \mathrm{lookup;add;unlookup}\ \{Q\}}.
```

For example, the lookup provides a table word, addition uses that word, and measured unlookup removes it while correcting the address phase. Register separation, clean workspace and table identities are explicit hypotheses.

[Full-state composition](FullState/Top/README.md) connects these local rows to the actual program. Its
paper-independent parts (the word contracts, the runway encoding and register words, the prepared amplitudes)
are in [Audit/Semantic/Shared/FullState](../../Semantic/Shared/FullState), which the rows here import, and the
program-independent facts about the gadgets of the shared library (models, commands and their coherent
actions) are in [SharedGadgets/Semantic](../../SharedGadgets/Semantic/README.md).
[Compilation](Compilation/README.md) then connects the source to its QPPM artifact and propagates synthesis and located-noise error.

The current logical success statement has the form

```math
P(\mathrm{recoverable})\ge1-\mathrm{ehTail}-2^{-B}-E
 -(p_LN_L+p_TN_T+p_IN_I).
```

A certified [parameter witness](Validation/README.md) makes the exact reference part at least 0.99. Physical error rates, synthesis budgets and the identity of the resource-execution point must still be supplied; this is not an unconditional 99% hardware result.

## Find a proof by subject

- [Arithmetic/Adders](Arithmetic/Adders/README.md)
- [Arithmetic/Contracts](Arithmetic/Contracts/README.md)
- [Arithmetic/Multiplication](Arithmetic/Multiplication/README.md)
- [Arithmetic/PhaseProducts](Arithmetic/PhaseProducts/README.md)
- [Arithmetic/Runway](Arithmetic/Runway/README.md)
- [Bindings](Bindings/README.md)
- [Compilation](Compilation/README.md)
- [Composition](Composition/README.md)
- [Contracts](Contracts/README.md)
- [FullState/Core](FullState/Core/README.md)
- [FullState/Arithmetic](FullState/Arithmetic/README.md)
- [FullState/Preparation](FullState/Preparation/README.md)
- [FullState/Lookup](FullState/Lookup/README.md)
- [FullState/ModExp](FullState/ModExp/README.md)
- [FullState/Readout](FullState/Readout/README.md)
- [FullState/Top](FullState/Top/README.md)
- [Lookup](Lookup/README.md)
- [ModExp](ModExp/README.md)
- [Preparation](Preparation/README.md)
- [Readout/Fourier](Readout/Fourier/README.md)
- [Readout/Outcomes](Readout/Outcomes/README.md)
- [Readout/Semiclassical](Readout/Semiclassical/README.md)
- [Validation](Validation/README.md)
- [Validation/ZeroTable](Validation/ZeroTable/README.md)
- [FullState/Runway](FullState/Runway/README.md)

Use `python3 scripts/build/build_hoare.py --list --target FormalRV.Targets.GidneyEkera2021` from the repository root to list the source-binding modules selected for refresh. Run `lake build FormalRV.Targets.GidneyEkera2021` to build that paper's proof target. A README index lists proof locations, not a claim that every theorem was rebuilt during this documentation revision. The [reports](../Resource/Reports) preserve older gap maps; current theorem statements and source bindings govern their scope.
