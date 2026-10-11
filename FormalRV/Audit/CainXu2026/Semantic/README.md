# Cain–Xu: what the program means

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

[Full-state composition](FullState/README.md) connects these local rows to the actual program.
[Compilation](Compilation/README.md) then connects the source to its QPPM artifact and propagates synthesis and located-noise error.

The current logical success statement has the form

```math
P(\mathrm{recoverable})\ge1-\mathrm{ehTail}-2^{-B}-E
 -(p_LN_L+p_TN_T+p_IN_I).
```

Since 2026-10-11 the statement is conditional on one unproved source row: the lookup-add step over
the decoded lookup, carried as the explicit hypothesis `CxLA.LaRunwayRow` up to the top theorems
([full-state rows](FullState/README.md)).

A certified [parameter witness](Validation/README.md) makes the exact reference part at least 0.99. Physical error rates, synthesis budgets and the identity of the resource-execution point must still be supplied; this is not an unconditional 99% hardware result.

## Find a proof by subject

- [Arithmetic/Adders](Arithmetic/Adders/README.md)
- [Arithmetic/Contracts](Arithmetic/Contracts/README.md)
- [Arithmetic/Multiplication](Arithmetic/Multiplication/README.md)
- [Arithmetic/QCLA](Arithmetic/QCLA/README.md)
- [Arithmetic/Runway](Arithmetic/Runway/README.md)
- [Bindings](Bindings/README.md)
- [Cleanup](Cleanup/README.md)
- [Compilation](Compilation/README.md)
- [Composition](Composition/README.md)
- [Contracts](Contracts/README.md)
- [FullState](FullState/README.md)
- [Lookup](Lookup/README.md)
- [ModExp](ModExp/README.md)
- [Preparation](Preparation/README.md)
- [Readout/Fourier](Readout/Fourier/README.md)
- [Readout/Outcomes](Readout/Outcomes/README.md)
- [Validation](Validation/README.md)

Use `python scripts/build/build_hoare.py --list --target FormalRV.Targets.CainXu2026` from the repository root to list the source-binding modules selected for refresh. Run `lake build FormalRV.Targets.CainXu2026` to build that paper's proof target. A README index lists proof locations, not a claim that every theorem was rebuilt during this documentation revision. The [reports](Reports) preserve older gap maps; current theorem statements and source bindings govern their scope.
