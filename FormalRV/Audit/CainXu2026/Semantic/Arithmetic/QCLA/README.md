# CainXu2026: Arithmetic/QCLA

[Back to semantic index](../../README.md)

The carry-lookahead proof follows propagate, generate and carry levels, then uncomputes work bits. Combining neighboring carry summaries gives a tree of logical dependencies.

**Example:** an eight-bit carry tree has three grouping levels. This logical depth alone does not show that a physical machine can execute each level in parallel.

- [ChainQcla](ChainQcla.lean)
- [QclaBands](QclaBands.lean)
- [QclaCLevelRow](QclaCLevelRow.lean)
- [QclaCarry](QclaCarry.lean)
- [QclaCarryRows](QclaCarryRows.lean)
- [QclaCcx](QclaCcx.lean)
- [QclaGCRoundsRow](QclaGCRoundsRow.lean)
- [QclaGLevelRow](QclaGLevelRow.lean)
- [QclaLocality](QclaLocality.lean)
- [QclaPLevelRow](QclaPLevelRow.lean)
- [QclaPRoundsRow](QclaPRoundsRow.lean)
- [QclaPiece](QclaPiece.lean)
- [QclaRunway](QclaRunway.lean)
- [QclaTreeWords](QclaTreeWords.lean)
- [QclaTreeWordsGC](QclaTreeWordsGC.lean)
