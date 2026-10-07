# CainXu2026: full-state rows

[Semantic review](../README.md) · [Program source](../../CainXu2026.prog)

Every authored spec of `CainXu2026.prog` is proved as a full-state row in GE2021's framework
(see [GE2021 full-state rows](../../../GidneyEkera2021/Semantic/FullState)). A call enters its
caller's proof through the callee's parsed pre/postcondition only. The top-level theorem
`CxTop.cx_top_semantic` in [Top/Semantic.lean](Top/Semantic.lean) chains the seven top-level
calls and the readout sweep into the program's `SemanticAt`, and its outcome clause is the
production success bound: `Pr[ ehRecoverable(…) ] ≥ 1 - ehTail(…) - 1/2^ehB`.

**How to read a row:** `lookup; add; unlookup` composes only when each postcondition supplies the next precondition. Full-state rows also preserve spectators and clear the advertised workspace. The theorem's parameter, table and encoding requirements remain hypotheses; its meaning guarantee is separate from the physical resource result.

| Folder | Module | Content |
|---|---|---|
| Qcla | [Leaves](Qcla/Leaves.lean) | the gate-loop leaves (`X`, `CX`, `CCX` words) |
| Qcla | [Rounds](Qcla/Rounds.lean) | one P/G/C level trip, read through the parsed level row |
| Qcla | [Carry](Qcla/Carry.lean) | P/G/C rounds and inverses, `qclaInitP`/`InitG`, carry and its inverse |
| Qcla | [InPlace](Qcla/InPlace.lean) | `qclaInPlace` and its remaining callees |
| Qcla | [Runway](Qcla/Runway.lean) | `qclaPieceAddC` and `qclaRunwayAddC` |
| Shared | [Transport](Shared/Transport.lean) | the sixteen gadgets shared with GE2021, transported by `parsedCall_transport` |
| Preparation | [Coset](Preparation/Coset.lean) | `cosetPrepFromZero`, generic in the offset name and define table |
| Lookup | [UnaryQrom](Lookup/UnaryQrom.lean) | `unaryQROMSegCoh` |
| Lookup | [LookupAdd](Lookup/LookupAdd.lean) | `cxLaRunwayAt` |
| Lookup | [LookupAddLoaded](Lookup/LookupAddLoaded.lean) | `cxLaAt` |
| Lookup | [PhaseFixup](Lookup/PhaseFixup.lean) | `cxPhaseFixup`'s read sweep |
| Lookup | [Unlookup](Lookup/Unlookup.lean) | `cxPhaseFixup`'s requires and row action |
| ModExp | [MultiplyAdd](ModExp/MultiplyAdd.lean) | `cxMultiplyAdd` |
| ModExp | [Multiplication](ModExp/Multiplication.lean) | `cxMultiplication` |
| ModExp | [ModExp](ModExp/ModExp.lean) | `cxModExp` |
| Readout | [IQFT](Readout/IQFT.lean) | `cxIQFTRead`, and `cxIQFT` from one read per exponent bit |
| Readout | [ExpMeasure](Readout/ExpMeasure.lean) | `cxExpMeasure` |
| Top | [Names](Top/Names.lean) | the top spec and define table, read through the production decoders |
| Top | [RequiresExact](Top/RequiresExact.lean) | the decoders read backwards: every parsed conjunct of the top `requires` from its numbers (`cx_requires_of_req`), including the table, phase, factor and period clauses for all indices at once |
| Top | [Rows](Top/Rows.lean) | the top-level statements' rows as actions |
| Top | [Straddled](Top/Straddled.lean) | the eight statements with `nA + ehL` exponent wires in the mod-exp's `numMults·wExp` band (`top_chainS`) |
| Top | [Program](Top/Program.lean) | the parsed program's statements and readout loop |
| Top | [Semantic](Top/Semantic.lean) | `cx_top_semantic` |

Generic define-table congruence used here lives in `FormalRV/QParamSpec/GenvCongr.lean`.
