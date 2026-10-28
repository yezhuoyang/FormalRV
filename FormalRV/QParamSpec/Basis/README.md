# Basis rows: the proof path from a parsed row to the density semantics

[QParamSpec](../README.md) · [Conventions](../../../docs/reference/CONVENTIONS.md)

A basis-writer row is proved on one path, `Circ → elabAt → toBaseCom → c_eval`, written once in
[Rail](Rail.lean): a command with a known action on computational basis states relabels a pure basis
outer product (`c_eval_pure_of_basis_action`), so a row about a gadget reduces to that action. This
folder holds the path and the calculi around it (wire freshness, band projectors, measuring cells and
record mixtures, spec-expression evaluation), and the basis facts more than one paper uses about
arithmetic, cosets, phase tables, probabilities and readouts. The paper audits' `Semantic` folders,
the shared audit statements (`FormalRV/Audit/Semantic/Shared`) and the examples consume them.

| Folder | Subject | Main modules |
|---|---|---|
| [Arithmetic/](Arithmetic/) | Basis actions of shared arithmetic gadgets: carry-lookahead (propagate, generate) blocks and the ripple-carry bridge, `CX` cascades and `CCX` loops at arbitrary strides, the separated-band adder, constant-mask preparation, multiply-by-a-constant, the runway layout and the n-fold mixture ledger of a measuring loop. | [CarryTreeBasis](Arithmetic/CarryTreeBasis.lean), [RelocAdderBasis](Arithmetic/RelocAdderBasis.lean), [MulConstBasis](Arithmetic/MulConstBasis.lean), [MxLCFold](Arithmetic/MxLCFold.lean) |
| [Coset/](Coset/) | Finite coset registers: the shared coset preparation, addition preserving the residue away from the last representative, support counts, the Born marginal of an exponent word entangled with two cosets, and the full-padding boundary where every residue prepares the same state. | [CosetPrepBasis](Coset/CosetPrepBasis.lean), [CosetAdditionValidity](Coset/CosetAdditionValidity.lean), [CosetBornProbability](Coset/CosetBornProbability.lean), [CosetBoundary](Coset/CosetBoundary.lean) |
| [Phase/](Phase/) | A diagonal `Rz` layer over a wire family, and the phase correction table built from a lookup table's algebraic-normal-form coefficients. | [PhaseBandBasis](Phase/PhaseBandBasis.lean), [PhaseTable](Phase/PhaseTable.lean), [PhaseTablePacking](Phase/PhaseTablePacking.lean) |
| [Probability/](Probability/) | Born sums grouped by a physical label, equal-amplitude supports and permutation overlaps, and perturbation bounds for pure and mixed event probabilities, including square-root forms. | [BandFibreProbability](Probability/BandFibreProbability.lean), [UniformSupport](Probability/UniformSupport.lean), [PureEventDistance](Probability/PureEventDistance.lean), [MixedEventDistance](Probability/MixedEventDistance.lean) |
| [Readout/](Readout/) | Readouts: the generic record-writing sweep, the parsed record-event probability as a diagonal sum and its frames, the exponent-measurement Born readout, the inverse-QFT phases and bit reversal, the inverse-QFT ladder's lowering, matrices and basis action and its uniform suffix, and adaptive semiclassical Fourier readouts. | [Readout](Readout/Readout.lean), [ReadoutEvent](Readout/ReadoutEvent.lean), [QftPhases](Readout/QftPhases.lean), [IQFTLadder](Readout/IQFTLadder.lean), [FourierReadout](Readout/FourierReadout.lean), [AdaptiveReadout](Readout/AdaptiveReadout.lean) |

Files here: [Rail](Rail.lean) (the proof path and its basis-writer rules, in the parts in [Rail/](Rail/)), [BasisAct](BasisAct.lean)
(the transport algebra of a basis action), [AncillaFreshness](AncillaFreshness.lean) and
[ZeroAtCalculus](ZeroAtCalculus.lean) (whether a wire is still `|0>`, and what keeps it so),
[BandProjBasis](BandProjBasis.lean) (a band projector keeps or kills a basis state),
[StridedBand](StridedBand.lean) (writer cells over a strided band), [CZBasis](CZBasis.lean) (masked
`CZ` cells), [AscProductBasis](AscProductBasis.lean) and [AscGateFrame](AscGateFrame.lean) (an
ascending loop as a product, and `H` repeated on one wire; a loop of gate cells read wire by wire), [MeasBasis](MeasBasis.lean) (a
measuring cell is a basis map), [MeasChainBasis](MeasChainBasis.lean) (the record band `bandMix` and
measuring-callee composition), [ForgetBasis](ForgetBasis.lean) and [ForgetMix](ForgetMix.lean)
(forgetting wires on a basis state and on a measurement mixture),
[RecordMixture](RecordMixture.lean) (record-wire flips, branch sums, the uniform record mixture
`mix` and the `satisfiesKetStab` list driver), [FlipCovariance](FlipCovariance.lean) (channels that
commute with a flip on a record wire, `XCov`, and the mixture they preserve),
[MinusKickback](MinusKickback.lean) (the `|−⟩` state on one wire and CNOT phase kickback into it),
[RecordStateValidity](RecordStateValidity.lean) and [EncodingValidity](EncodingValidity.lean)
(normalization of record mixtures; finite coset encoding validity), [CostAlgebra](CostAlgebra.lean)
(`Cost` arithmetic and loop folds), [SExprNat](SExprNat.lean) and [SExprNatPins](SExprNatPins.lean)
(the `sexpr_nat` tactic for the value of a spec expression, and its uses).

Check: `lake build FormalRV.Targets.All` (`lake build FormalRV.Targets.AuditShared` builds all but four modules here).
