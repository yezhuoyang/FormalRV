# Audit/Semantic: proof rules shared by the paper audits

[FormalRV](../../../README.md) · [Paper audits](../README.md) · [Shared resource inputs](../Resource/README.md) · [Cross-paper statements](CrossPaper/README.md)

Lean lemmas that several paper audits use for composition, arithmetic, lookup, preparation and readout, stated
without reading any paper's program, and the statements that compare several papers' programs. Each paper's own
semantic proofs are in its `Semantic/` folder, reached from the [audit index](../README.md).

## Shared lemmas

No module under [Shared](Shared) imports a paper folder or reads a paper's program. A lemma that reads one paper's
program, or is stated about one paper's parsed rows, belongs to that paper.

| Subject | What it holds | Used by |
|---|---|---|
| [Composition](Shared/Composition) | Hoare composition, specification binding and its checks (that a composition rule's hypothesis is not vacuous, that placement fixes records) | Gidney2025, Jacinto2026, Textbook |
| [Arithmetic/MeasuredAdder](Shared/Arithmetic/MeasuredAdder) | Gidney's measured adder as a command on every pair of labels, its records a uniform mixture; [its stage labels on any three wire maps](Shared/Arithmetic/MeasuredAdder/WireLabels.lean) and [registers on consecutive wires in closed form](Shared/Arithmetic/MeasuredAdder/Segments.lean) | Jacinto2026, IonQ |
| [Arithmetic/ConstCarry](Shared/Arithmetic/ConstCarry) | A carry chain against a constant addend: the forward sweep, a controlled constant adder and a comparator's phase with measured carry release | Gidney2025 |
| [Lookup](Shared/Lookup) | Unary and flat lookups, lookup-addition, the measured unlookup that clears a looked-up register coherently, and their phase actions | GidneyEkera2021, Gidney2025, Jacinto2026, SharedGadgets |
| [Preparation](Shared/Preparation) | The semiclassical coset preparation, step by step | Jacinto2026 |
| [Readout/Outcomes](Shared/Readout/Outcomes) | Measurement records, events and outcome probabilities | GidneyEkera2021, Gidney2025, SharedGadgets |
| [Readout/Fourier](Shared/Readout/Fourier) | The coherent inverse QFT's `assumes` family | GidneyEkera2021, CainXu2026, SharedGadgets |
| [Readout/Semiclassical](Shared/Readout/Semiclassical) | The semiclassical inverse QFT's stage amplitudes and ladder kernel; the recycled-window phase estimation (`Recycled/`) and its measuring windows (`Blocks/`) | GidneyEkera2021, Zhou2025, Beverland2022, Jacinto2026, IonQ |
| [FullState](Shared/FullState) | Word contracts (pair actions, register words, forgetting records), the runway encoding and its register words, prepared amplitudes and composition tools for a top-level program | GidneyEkera2021, Gidney2025, Jacinto2026, IonQ, SharedGadgets |

An example of why the rules are stated on full states: if a command changes register `a` and its proof
establishes `P → Q`, a disjoint spectator register must keep its state and its correlations; proving the updated
integer value alone is not enough for a quantum program.

Existing declaration namespaces are kept, so the full-state contracts that GidneyEkera2021 introduced keep their
`GEWordContract`, `GERunway` and `GEFullStatePilot` names here.

## Cross-paper statements

[CrossPaper](CrossPaper/README.md) holds the statements that read the parsed programs of several papers and
compare or collect their rows: every Shor version's top `outcomes` row is a Born bound, each paper's declared
success bound with its factoring conclusion, and the conventions the papers' rows share. No paper module imports
them.

## Check

```
lake build FormalRV.Targets.AuditShared
```

builds the cross-paper statements and the shared composition and outcome modules they import; the other shared
lemmas are built by the targets of the audits that use them (`lake build FormalRV.Targets.<Paper>`).
