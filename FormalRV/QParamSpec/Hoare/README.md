# Proof interface

Start with `FormalRV.QParamSpec.Hoare`. Its `Triple P C Q` means that **every** matrix
satisfying `P` is sent by the existing `c_eval C` to a matrix satisfying `Q`.
It does not change `BaseCom`, the language, lowering, or the density interpreter.

| Module | Responsibility |
|---|---|
| `Hoare.lean` | Sequence, consequence, bounded loop invariant, and preservation rules |
| `Hoare/Parsed.lean` | Interpret parsed assertions at an instantiated context; distinguish universal and prepared contracts |
| `Hoare/Cells.lean` | Reuse existing support/cell proofs to establish parsed universal contracts |
| `Hoare/Physical.lean` | Preserve positive semidefiniteness and trace one using existing `ComOK` proofs |
| `Hoare/Outcomes.lean` | Derive Born-read positivity and transfer proved accepted-event mass bounds |
| `Hoare/PairSupport.lean` | Lift support proofs on all basis pairs to universal density-state contracts |
| `Hoare/ExpMeasure.lean` | Coherent pair action and loop invariants for record-writing exponent measurement |
| `Hoare/ExpMeasureSupport.lean` | Universal exponent reset and scratch support preservation |
| `Basis/Readout.lean`, `Hoare/Readout.lean` | Existing readout definition, coherent action, and record-write framing |
| `Hoare/MeasuredUncompute.lean` | Exact phase-release channel and its coherence cancellation criterion |
| `Hoare/UnitaryFrame.lean` | Preserve cell assertions on wires untouched by a unitary gate |
| `Hoare/PreparedComposition.lean` | Retained prepared-frame and measurement helpers; no duplicate state-rule aliases |
| `Hoare/Semantic.lean` | Exact quantum/classical assertions and outcome bounds on normalized physical states |
| `Audit/Hoare.lean` | Build entry point for the source-specific migration and axiom checks |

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
A basis contract alone does not establish coherent action across different bound values.

## Distinctions reviewers should check

`BlockAt` is the quantum `assumes`/`ensures` contract at one context. `Block` quantifies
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
| Cain QCLA initialization/carry leaves | `Audit/CainXu2026/HoareLeaves.lean` |
| Cain compute/inverse, NotB, IQFT frame | `Audit/CainXu2026/HoareQcla.lean`, `HoareNotB.lean`, `HoareIQFT.lean` |
| GE control, copying, Hadamards | `Audit/GidneyEkera2021/HoareLeaves.lean` |
| GE requested IQFT read | `Audit/GidneyEkera2021/HoareIQFTRead.lean` |
| Gidney scatter/gradient/vent | Existing `Semantic/ScatterBand.lean`, `GradientPrep.lean`, `VentCorrect.lean` |
| Gidney preparation loop adapters | `Audit/Gidney2025/HoarePrepLoops.lean` |
| Gidney measured reduction loop | `Audit/Gidney2025/HoareLoop2.lean` |
| Gidney measurement, including its parsed Born column | `Audit/Gidney2025/HoareOutcomes.lean` |
| Actual Cain and GE measurement suffixes | Each paper's `HoareProgram.lean` |

Cain's `parsed_program_hoare` ties all eight commands to the checked source and consumes
all intermediate triples. It does not supply the missing arithmetic and IQFT input-state
contracts. Its final outcome predicate is not yet instantiated with a proved Shor bound.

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
python scripts/build_hoare.py
```

This refreshes the generated build traces of reachable `.prog` binding modules before
building `FormalRV.Audit.Hoare`, because Lake does not track the elaborators' external IO.
Run it without another Lake build against the same cache. `--list` previews the modules
whose traces will be refreshed. Ordinary `lake build FormalRV.Audit.Hoare` suffices when
only Lean source has changed.

The detailed migration record is
`FormalRV/Audit/DesignReview_2026_09_04/Implementation.md`, with further contracts and deletions
in `HoareExpansion.md`. These distinguish compiled local
chains from the still-open final Shor probability and resource obligations. A successful
build of this interface is not a complete end-to-end theorem.
`SemanticClosure.md` records the later coherence, measurement and source-geometry repairs.
