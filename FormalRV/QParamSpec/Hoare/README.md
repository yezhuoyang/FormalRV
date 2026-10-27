# Hoare logic for the parsed source

[QParamSpec](../README.md) · [Conventions](../../../docs/reference/CONVENTIONS.md)

A triple `Triple P C Q` ([Hoare.lean](../Hoare.lean)) states that every input state satisfying `P` is
sent by the command's density semantics `c_eval C` to a state satisfying `Q`; preparation,
normalization, ancilla initialization and record ownership are predicates the contract supplies.
This folder connects that judgment to the parsed `.prog` specifications: parsed assertions as
predicates, basis and coherent rows, frames, measurements, readouts and record-conditioned rows. The
paper audits' `Semantic` folders, the shared audit statements (`FormalRV/Audit/Semantic/Shared`) and
the pass chain's spec transport ([Descent/Passes](../../Descent/Passes/README.md)) consume these rules.

The sequence rule composes $`\{P\}C\{R\}`$ and $`\{R\}D\{Q\}`$. For a swap, the three CNOTs transform
$`(u,v)\to(u,u\oplus v)\to(v,u\oplus v)\to(v,u)`$; a coherent row also tracks off-diagonal basis
pairs. A proof about a measuring command keeps branch weights and phase corrections: equal classical
outputs are not enough for a coherent caller.

| Folder | Subject | Main modules |
|---|---|---|
| [Basis/](Basis/) | Basis rows and what they give a caller: a covering cell list pins the state, support from admitted basis rows, spectators as padded `X` products, deterministic measurement rows to a coherent caller's Born marginal, and a coherent row from a gate's classical action. | [BasisCover](Basis/BasisCover.lean), [BasisSupport](Basis/BasisSupport.lean), [BasisOutcome](Basis/BasisOutcome.lean), [BasisToCoherent](Basis/BasisToCoherent.lean) |
| [Coherent/](Coherent/) | Using a coherent source row: at one basis amplitude (support only), with spectator correlations kept, polarized to keep cross terms between amplitude tables, and instantiated for an arbitrary finite input family. | [CoherentCells](Coherent/CoherentCells.lean), [CoherentFrame](Coherent/CoherentFrame.lean), [CoherentPairs](Coherent/CoherentPairs.lean), [CoherentReindex](Coherent/CoherentReindex.lean) |
| [Frame/](Frame/) | Frame rules: a command that never touches a wire commutes with forgetting it (`forgetRest`), cell support survives such commands, unitary frames from matrix freshness, and prepared coherent rows through the reset frame. | [ResetFrame](Frame/ResetFrame.lean), [ResetFrameCells](Frame/ResetFrameCells.lean), [UnitaryFrame](Frame/UnitaryFrame.lean), [PreparedFrame](Frame/PreparedFrame.lean) |
| [Measure/](Measure/) | Measuring commands: coherent transfer through record writing and exponent measurement, its support contracts, reordering around records, coherent release with a distinct record, and a measuring gadget's basis rows fixing its record marginal on any clean input. | [ExpMeasure](Measure/ExpMeasure.lean), [MeasuredUncompute](Measure/MeasuredUncompute.lean), [MeasuredOrder](Measure/MeasuredOrder.lean), [MeasuringRow](Measure/MeasuringRow.lean) |
| [Readout/](Readout/) | Born consequences of physical program states, and the coherent record-only readout with its fixed-word contract. | [Outcomes](Readout/Outcomes.lean), [Readout](Readout/Readout.lean), [ReadoutContract](Readout/ReadoutContract.lean) |
| [Record/](Record/) | Record-conditioned rows: the branch assertion, record partitions with their reconstruction equation, callee rows consumed on every branch, frames past disjoint records, normalization, record-band placement, and ordered and packed record bands. | [RecordAssertion](Record/RecordAssertion.lean), [RecordPartition](Record/RecordPartition.lean), [RecordConsume](Record/RecordConsume.lean), [RecordFrame](Record/RecordFrame.lean) |

Files here: [Parsed](Parsed.lean) (parsed assertions as predicates), [SourceRows](SourceRows.lean)
(source-owned row judgments), [Cells](Cells.lean) (basis writers as cell predicates),
[ActionOfCellStep](ActionOfCellStep.lean) (a basis row's cell step fixes the gate's classical action),
[KrausForm](KrausForm.lean) (Kraus form of `c_eval`, its dual, complete positivity),
[Physical](Physical.lean) (physical-state preservation), [Semantic](Semantic.lean) (probability
contracts on physical states), [PairSupport](PairSupport.lean) and [PairRange](PairRange.lean)
(basis-pair support and loop composition), [RangeBasisContract](RangeBasisContract.lean) (interval
basis rows), [MarginalComposition](MarginalComposition.lean) (composition keeping discarded records),
[MixAction](MixAction.lean) (measuring commands that relabel basis pairs and mix their records),
[FiniteFamilyWriter](FiniteFamilyWriter.lean) (finite coherent writer envelopes),
[PlacedRow](PlacedRow.lean) (rows bound to a placement), [DefinitionTransport](DefinitionTransport.lean)
(contracts across agreeing definitions), [GateAvoids](GateAvoids.lean) (a gate's footprint in the frame
rule), [GroundArrays](GroundArrays.lean) and [LoweringEnv](LoweringEnv.lean) (ground lowering reads no
tables or variables), [PreparedComposition](PreparedComposition.lean) (frame, cell-loop and
measurement-ledger helpers).

Check: `lake build FormalRV.Targets.All` (`lake build FormalRV.Targets.AuditShared` builds all but three modules here).
