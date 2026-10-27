# Cross-paper statements

[Shared semantic rules](../README.md)

Statements about several papers at once: each module here reads the parsed programs of more than one
paper and compares or collects their rows. A lemma that one paper's proof uses belongs in that paper's
`Semantic` folder; a lemma several papers use, stated without any paper's program, belongs in
[Shared](../Shared). No paper module imports these modules; they are built by `FormalRV.Targets.AuditShared`.

| Module | What it states |
|---|---|
| [Composition/AllShorVersionsBornBound](Composition/AllShorVersionsBornBound.lean) | The top `outcomes` row of each Shor version (Gidney2025, GidneyEkera2021, CainXu2026, Textbook's `Shor.prog`) is a bound on the Born probability of its own predicate over its own lowered program |
| [Composition/ShorSucceedsWithBoundedProbability](Composition/ShorSucceedsWithBoundedProbability.lean) | Each paper's declared success bound read from its parsed row, its event excluding the all-zero record, and the factoring conclusion with classical recovery |
| [Composition/SemanticEnforcement](Composition/SemanticEnforcement.lean) | The three papers' top `outcomes` rows are conjunctions with a nonzero-first-word conjunct |
| [Composition/TableLayout](Composition/TableLayout.lean) | GidneyEkera2021's and CainXu2026's parsed `requires` fix the address-window stride and bound the table words |
| [Preparation/CosetBoundary](Preparation/CosetBoundary.lean) | Both papers' parsed coset-preparation gadgets collide at full padding |

Check them with `lake build FormalRV.Targets.AuditShared`.
