# CainXu2026: full-state rows

[Semantic review](../README.md) · [Program source](../../CainXu2026.prog)

The authored specs of `CainXu2026.prog` are proved as full-state rows in GE2021's framework
(see [GE2021 full-state rows](../../../GidneyEkera2021/Semantic/FullState)), with one exception
stated below. A call enters its caller's proof through the callee's parsed pre/postcondition only.
The top-level theorem `CxTop.cx_top_semantic` in [Top/Semantic.lean](Top/Semantic.lean) chains the
seven top-level calls and the readout sweep into the program's `SemanticAt`, and its outcome clause
is the production success bound: `Pr[ ehRecoverable(…) ] ≥ 1 - ehTail(…) - 1/2^ehB`.

**The lookup is the decoded one.** `decodedQROMSegCoh` copies the address bits by a tree of
CNOTs (`decQROMCopies`), turns them into one flag per table row by `d` levels of Toffolis
(`decQROMLevel`), XORs each row into the position wires under its flag (`decQROMWrite`), undoes
the levels by measurement (`decQROMUnlevel`) and clears the copies (`decQROMCopiesInv`). Its row
is `CxDQ.dq_parsedCall` in [Lookup/DecodedQromRow.lean](Lookup/DecodedQromRow.lean): the lowered
command is followed stage by stage on every superposition of its admitted words, the un-levels'
records forgotten (`dq_state`). The rows of `cxLaRunwayAt`, `cxLaAt`, `cxMultiplyAdd`,
`cxMultiplication`, `cxModExp` and `cx_top_semantic` rest on it, and none takes a hypothesis
about a source row. Of the five parts, `decQROMLevel` has its own parsed row proved as well
(`lv_parsedCall`); the other four are proved as stages of the lookup, on the lookup's states,
and their own parsed rows are not stated in Lean.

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
| Lookup | [DecodedQrom](Lookup/DecodedQrom.lean) | `decodedQROMSegCoh`: its `requires` decoded and encoded, the words of its row and the row's action |
| Lookup | [DecWords](Lookup/DecWords.lean) | the lookup's states (flags, copies and entry over the cleared input) bit by bit; the copy band's blocks |
| Lookup | [DecLevel](Lookup/DecLevel.lean) | `decQROMLevel`: its gates, its lowering and its own parsed row |
| Lookup | [DecGates](Lookup/DecGates.lean) | the unitary stages as gate trees (control's CNOT, copy tree both ways, levels, un-level CNOTs) and what each does to the states |
| Lookup | [DecWrite](Lookup/DecWrite.lean) | `decQROMWrite`: lowering, word map, the address's entry under the control |
| Lookup | [DecUnlevel](Lookup/DecUnlevel.lean) | `decQROMUnlevel`: lowering and its measured cells; one un-level and all of them after forgotten records |
| Lookup | [DecLower](Lookup/DecLower.lean) | the copy trees' lowering and the lookup's lowered command `dqCom` |
| Lookup | [DecodedQromRow](Lookup/DecodedQromRow.lean) | `decodedQROMSegCoh`'s row: `dq_state`, `dq_parsedCall` |
| Lookup | [LookupAdd](Lookup/LookupAdd.lean) | `cxLaRunwayAt`, from the rows of the lookup, the runway adder and the unlookup |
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
