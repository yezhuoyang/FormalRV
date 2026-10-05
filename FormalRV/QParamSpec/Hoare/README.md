# Proof interface

Start with `FormalRV.QParamSpec.Hoare`. Its `Triple P C Q` means that **every** matrix
satisfying `P` is sent by the existing `c_eval C` to a matrix satisfying `Q`.
It does not change `BaseCom`, the language, lowering, or the density interpreter.

| Module | Responsibility |
|---|---|
| `Hoare.lean` | Sequence, consequence, bounded loop invariant, and preservation rules |
| `Hoare/Parsed.lean` | Interpret parsed assertions at an instantiated context; distinguish universal and prepared assertions |
| `Hoare/PlacedRow.lean` | Rows bound to a placement (`∀ base < dim .` first): `PlacedRow` states `Block`'s clause one placement at a time, for the command placed there |
| `Hoare/Cells.lean` | Convert parsed basis assertions to and from cell triples; combine cell assertions for caller handoffs |
| `Hoare/Physical.lean` | Preserve positive semidefiniteness and trace one using existing `ComOK` proofs |
| `Hoare/Outcomes.lean` | Derive Born-read positivity and transfer proved accepted-event mass bounds |
| `Hoare/PairSupport.lean` | Lift support proofs on all basis pairs to universal density-state assertions |
| `Hoare/BasisSupport.lean` | Use the existing Kraus representation to derive fixed cell support from all admitted basis rows, including arbitrary spectators |
| `Hoare/PairRange.lean` | Reuse `Triple.range` to carry both basis indices through a coherent circuit loop |
| `Hoare/ExpMeasure.lean` | Coherent pair action and loop invariants for record-writing exponent measurement |
| `Hoare/ExpMeasureSupport.lean` | Universal exponent reset and scratch support preservation |
| `Basis/Readout.lean`, `Hoare/Readout.lean` | Existing readout definition, coherent action, and record-write framing |
| `Hoare/MeasuredUncompute.lean` | Exact phase-release channel and its coherence cancellation criterion |
| `Hoare/UnitaryFrame.lean` | Preserve cell assertions on wires untouched by a unitary gate |
| `Hoare/PreparedComposition.lean` | Retained prepared-frame and measurement helpers; no duplicate state-rule aliases |
| `Hoare/MarginalComposition.lean` | Consume exact ket rows while discarding old records; derive the loop invariant through `Triple.range` |
| `Hoare/CoherentReindex.lean` | Instantiate coherent source amplitude binders with finite caller families, including colliding indices |
| `Hoare/Semantic.lean` | Exact quantum/classical assertions and outcome bounds on normalized physical states |
| `Hoare/ResetFrame.lean` | `ComAvoids`: a command that never touches a wire commutes with resetting it; `forgetRest` frames for Born reads, traces and cell support |
| `Hoare/ResetFrameCells.lean` | Cell support is preserved by any wire-avoiding command, in particular by the reset chain of `forgetRest` |
| `Hoare/KrausForm.lean` | Every `BaseCom` has an explicit Kraus list; two-sided pad commutation for wire-avoiding commands; the Heisenberg dual `dualOf` and its positivity |
| `Hoare/MeasuringRow.lean` | A measuring gadget's basis rows (`Pr[record = e] = 1`, `|0⟩` on the measured band) plus locality determine its record marginal and cleanup on every positive clean input |
| `Audit/Semantic/Shared/Composition/Hoare.lean` | Build entry point for the source-specific migration and axiom checks |

## Writing a proof

1. Bind the actual `.prog` spec and gadget environment. Validate the expanded source with
   the existing checked parser. A spec extracted from an invalid file is not an admitted target.
2. State the intermediate predicates. Include workspace initialization, record ownership,
   and coherence that the next call needs. A fixed prepared state must be named as such.
3. Reuse a leaf's existing cell, pair, vector, or measurement action to prove a `Triple`.
4. Use `Triple.seq` at matching predicates. If they differ, prove the implication with
   `Triple.conseq`; do not add an unused reference to a callee theorem.
5. Use `Triple.range` or `Triple.forRange` for a loop. The invariant at iteration `k + 1`
   must be the postcondition of iteration `k`, including its newly written records.
6. Prove lowering connects that command to the parsed call. Prove the endpoint predicate
   implies the actual parsed `ensures`, classical record assertion, or `outcomes` claim.
7. For a physical result, establish `ComOK` and a positive semidefinite, trace-one initial
   state. Support assertions alone admit the zero matrix.

`CellStep` is now definitionally a `Triple`; its existing names and signatures remain
compatible. Do not add a second collection of sequence/loop rules for cell predicates.
The pair and measurement machinery still supplies the mathematical leaf actions.
`block_of_basis_specTriple` can lift an existing prepared basis row only after pair action,
locality, consistency, dimension bounds, and output coverage are proved for each binder
assignment. `blockAt_of_basis_meets` takes the corresponding concrete output-cell fact.
A basis assertion alone does not establish coherent action across different bound values.
`triple_of_basis_support` can establish a fixed cell postcondition from every admitted
basis input, including all spectator assignments. It proves each Kraus branch lies in
the required output subspace before extending to off-diagonal entries. Its conclusion
is support, not an exact coherent state transformation across different source binders.

Prove every authored source assertion about its actual parsed gadget or program.
The user's September 24 instruction supersedes the September 19 policy: callers
must consume their callees' parsed pre/postconditions at the actual arguments and
placement. Prove primitive assertions from their own lowered bodies and reuse the
existing Hoare rules for composition. Caller proofs may not bypass an assertion
by unfolding the callee's channel or deriving locality from its body.

Conditional proofs remain useful intermediate results. A completed specification
proof must discharge any additional semantic assumptions; the program's own outcome,
state matching, or loop invariant cannot remain an assumed correctness result.
Source binding, complete parameter/input scope, all logical postconditions and
outcome bounds, and the prohibition on unproved axioms remain mandatory.

`python scripts/surveys/survey_chain_graph.py` inventories source assertions using the checked
Lean parsers and expanded `use` files. Its graph describes source dependencies.
The implementation census distinguishes theorem conclusions from hypotheses;
it does not certify that callers consumed their callees' assertions. That requires
a separate review.

`Triple.of_marginal_row` allows accumulated measurement records to remain in the
physical state. Its frame premise compares retained outputs after `forgetRest`;
it does not demand equality of the entire output before and after clearing old
records. In paper callers, derive that frame from the parsed assertion, not by
inspecting the callee's footprint. The
`PreparedAt.marginal_step` adapter applies to exact ket postconditions, not writer
support or approximate rows. `specTriple_of_guarded_prepared` keeps each row's
numeric `requires` inside its actual binder scope.

A retained-state chain across a measuring gadget whose `ensures` leaves a record band
unnamed carries `forgetRest rs ρ = forgetRest rs σ` as its invariant. Later commands that
never touch `rs` commute with the forgetting (`c_eval_forgetRest_comm`, or
`forgetRest_conj_comm` for a unitary), Born reads of disjoint bands and traces are blind to it
(`bandReadsProb_forgetRest_eq`, `trace_mul_forgetRest_eq`), and cell support transfers both ways
(`satCells_forgetRest`, `satCells_of_forgetRest`). `Audit/GidneyEkera2021/Semantic/Contracts/HoareContractChain`
is the worked instance.

## Distinctions reviewers should check

`BlockAt` is the quantum `assumes`/`ensures` assertion at one context. `Block` quantifies
over the parsed binders and consumes `requires` at each assignment. Neither asserts a
resource inequality, classical record equation, approximation-error bound, or probability bound.

`PreparedAt` makes the input restriction of the older `specTriple` explicit. Its unnamed
wires have the old zero initialization. `preparedAt_of_specTriple` is a compatibility
adapter, **not** evidence that a prepared row works on an arbitrary caller state.
It does not consume the source's `requires`; its endpoint must state the numerical pins and
bounds it needs. In particular, a `Ctx.regs` value does not initialize physical record wires.

`SemanticAt` additionally requires the classical record assertion and `specOutcomes` on
the same output. Its input includes a positive semidefinite, trace-one state and the current
classical precondition; its output preserves physical validity. Probability projections keep
these restrictions. It requires present, exact `assumes` and `ensures` assertions (`err = none`),
because the old assertion interpreter ignores error fields. Approximation bounds need their own
evidence. Outcome-only source rows need a physical invariant triple with `specOutcomes` as its
postcondition; do not invent an `ensures`, or present an impossible state row as their proof.

An exact-state invariant is legitimate when its input equation is explicit. A classical
mixture invariant does not establish an action on an entangled superposition. Use a
coherent invariant or pair action when the caller retains quantum correlations.

## Existing proof owners

Before adding a gadget proof, search its source name and `_correct`, `_block`, `_parsedCall`,
or `_call_contract` declarations. Reuse a mathematical action proof below the shared interface;
replace its obsolete wrapper instead of creating another public path.

| Gadgets | Source-specific owner |
| --- | --- |
| Cain QCLA initialization/carry leaves | `Audit/CainXu2026/Semantic/Composition/HoareLeaves.lean` |
| Cain compute/inverse, NotB, IQFT frame | `Audit/CainXu2026/Semantic/Arithmetic/QCLA/HoareQcla.lean`, `HoareNotB.lean`, `HoareIQFT.lean` |
| GE control, copying, Hadamards | `Audit/GidneyEkera2021/Semantic/Composition/HoareLeaves.lean` |
| GE requested IQFT read | `Audit/GidneyEkera2021/Semantic/Readout/Fourier/HoareIQFTRead.lean` |
| Gidney scatter/gradient/vent | Existing `Semantic/ScatterBand.lean`, `GradientPrep.lean`, `VentCorrect.lean` |
| Gidney preparation loop adapters | `Audit/Gidney2025/Semantic/Preparation/HoarePrepLoops.lean` |
| Gidney measured reduction loop | `Audit/Gidney2025/Semantic/Loops/Loop2/Composition/HoareLoop2.lean` |
| Gidney measurement, including its parsed Born column | `Audit/Gidney2025/Semantic/Readout/Outcomes/HoareOutcomes.lean` |
| Actual Cain and GE measurement suffixes | Each paper's `HoareProgram.lean` |
| Universal general CainXu lookup | `Audit/CainXu2026/HoareLookupContract.parsed_block` |
| Standalone CainXu modular exponentiation | `Audit/CainXu2026/HoareModExpDischarge.parsed_block` |
| Gidney power-product parsed call | `Audit/Semantic/Shared/Arithmetic/PhaseProducts/HoarePowerProductContracts.lean` |
| Full-state masked-phase rows | GE2021 `Audit/GidneyEkera2021/Semantic/FullState/Lookup/MaskedPhase.lean` (`mpf_blockOf`, `mpf_rowActionOf`, for any phase row whose phase is the grid's sign); Gidney2025 `Audit/Gidney2025/Semantic/Arithmetic/PhaseProducts/HoareMaskedPhaseConsume.lean` |

Cain's `HoareSemanticDischarge.parsed_program_semantic` proves the canonical source
semantic row, including cleanup and the named success bound, under its documented source
requirements. GE2021's `HoareContractChain.canonical_program_semantic_row_from_proved_contracts`
also supplies all top-level callee implementations. These endpoints do not establish
every standalone gadget assertion at its full admitted scope. CainXu's
`HoareModExpDischarge.parsed_block` separately proves the full standalone `cxModExp`
source row under its own guard. Its scalar and table decoders supply the existing
implementation proof, and full input coverage justifies the universal assertion
rule. The canonical endpoint reuses `parsed_blockAt`.
The redundant `HoareModExpAdmission.lean` has been removed.

Use each paper's `HoareMaskedPhaseFlips.parsed_block` for the masked-phase gadget.
The source row quantifies over arbitrary amplitudes; the former basis-indexed row did
not determine relative phases. Unused prepared-call wrappers have been removed.
`MaskedPhaseContractRegression.identity_fails_block` checks that doing nothing violates
the actual source assertion. A coherent entangled caller must still justify its extension
and handoff; do not insert an unused reference to this theorem as evidence of composition.

`HoareChain.lean` has been removed. Do not restore its aliases. The three old
`Semantic/OutcomesChain.lean` modules retain conditional or boundary results; they do not
supply completed Shor outcome proofs.

Use `rowOutput_eventReads_nonneg` for positivity of a parsed prepared program's output.
Do not ask a caller to supply an independent `hnn` hypothesis for that output. The
`preparedOutcomes_of_goodMass` rule still requires a proved accepted-event mass bound;
it is a consequence rule, not an analytic success theorem.

Measured unlookup needs pair strength. `phaseRelease_pair` computes both record branches
of the actual distinct-record release idiom, and `phaseRelease_pair_cancel` identifies
the phase relation that preserves coherence. A source table must satisfy that relation
for every input pair. Equality on diagonal basis states does not imply it.

## Build and proof status

From the project root (`C:\Users\yezhu\Documents\FormalRV`):

```powershell
python scripts/build/build_hoare.py
```

This refreshes the generated build traces of reachable `.prog` binding modules before
building `FormalRV.Audit.Hoare`, because Lake does not track the elaborators' external IO.
Run it without another Lake build against the same cache. `--list` previews the modules
whose traces will be refreshed. Ordinary `lake build FormalRV.Audit.Hoare` suffices when
only Lean source has changed.

The current proof status is
`FormalRV/Audit/DesignReview_2026_09_04/FullChainValidation.json`, with the standalone
modexp proof in `StandaloneModExp_2026_09_09.md` and the coherent phase repair
in `CoherentMaskedPhase_2026_09_09.md`. Current build evidence is recorded in
`FullChainValidation.json`; dated job totals describe their own source snapshots.
`Implementation.md`, `HoareExpansion.md`, and
`SemanticClosure.md` record earlier migration checkpoints. A successful build alone is not
a complete end-to-end theorem: read the named endpoint, its source requirements, and its
remaining implementation assumptions. Gidney2025's outcome implementation and the
exhaustive review of all standalone source assertions remain open.
