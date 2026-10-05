# Readout consumption and runway substitution — 2026-09-08

Scope: the canonical Audit `.prog` files. No `.qppm`, `.sysprog`, compiler or language
semantics change belongs to this continuation. The complete three-paper objective is still open.

## GE2021: the final readout contract is consumed

`HoareContractChainMeasured.parsed_program_from_contracts_measured` now requires and
consumes five contract groups: preparation, modular exponentiation, IQFT, exponent measurement,
and residue readout. They account for all seven actual gadget call sites. The strongest
`canonical_program_semantic_row_from_proved_contracts` supplies all five from proved
implementations. It retains no callee-correctness premise.

The readout call's record base, data base, extent, complete guard and lowering are derived
at the actual caller context in `HoareReadoutAdmission`. `HoareReadoutRow` consumes the
universal parsed readout rows to derive its complete output record marginal on the coherent
caller state. Summing that marginal establishes final trace one. The independent exponent
success event and scratch assertions still use the valid frame/locality rule through the
readout. Locality has a legitimate role here; it no longer substitutes for consuming the
readout contract.

The conditional core has a `#contract_uses` check for all five contract arguments and a
dependency gate forbidding the implementation proof shortcuts. Its direct check passed in
`ge-all-calls-check-2.log`; removal of unused table pins from the conditional core is included
in the aggregate recheck. The strongest implementation endpoint still takes the tables
needed by its proved modexp implementation. Standalone GE modexp correctness under every
possible gadget-guard assignment and complete recursive source-row closure are not claimed.

## Shared interface: supported coherent states from deterministic basis rows

`QParamSpec/Hoare/BasisOutcome.lean` lifts full deterministic basis rows, including arbitrary
spectators, to a Born record marginal on any matrix supported on the input cells. The proof
uses the existing dual channel, positivity and complement positivity to identify the
projector action. It does not assume that diagonal input tests determine off-diagonal
amplitudes. The finite complete-word sum then gives the trace. These are adapters over the
existing semantics, not a new semantics or a new assumption.

The GE consumer has its own contract-use check and avoids the readout implementation proof.
The shared adapter and GE admission/consumer modules passed
`readout-admission-build-2.log` (4,061 jobs, exit 0).

## CainXu: canonical universal runway row

The existing `Semantic/ChainRunway.lean` proof already established a universal `CellStep`
inside its prepared-row proof. It now exposes that result as `qclaRunwayAddC_cell_rows`.
The old public prepared-row theorem and the new universal `Block` both project from that
one proof. The multi-piece loop still consumes the existing piece-adder contracts.
This avoids a duplicate semantic proof.

`HoareRunwayCoh.parsed_block` binds the complete universal runway state row to the actual
parsed `qclaRunwayAddC` call and decodes its source guard. This covers multiple pieces,
arbitrary supported matrices and spectators. `parsed_single_piece_channel` proves the
exact coherent action in the single-piece layout admitted by the current modexp guard,
using the existing coherent piece-adder proof and deriving its child guard. It preserves
the addend, carry and scratch while writing the modular sum to the accumulator.

The refactored owner passed `cx-runway-block-build-1.log` (3,740 jobs). Both new parsed
theorems passed `cx-runway-coh-check-3.log`, including clean-proof and dependency checks.

`HoareRunwayReplacement.parsed_replacement` now proves exact agreement of the actual
parsed QCLA call with the maintained GE2021 ripple channel on coherent inputs with
clean scratch and carry. `parsed_replacement_with_records` extends the same equality
through prior measurement-record mixtures, using the existing `family_channel_mix`
transport and explicitly checking that record flips preserve scratch and carry.
Both pass `cx-runway-replacement-check-6.log`, including clean/dependency gates.

The next integration boundary is the actual `cxLaRunwayAt` lookup/add/unlookup call:
reuse `HoareLookupAddCoh.single_piece_channel` with this substitution and derive its
intermediate scratch invariant from the source layout. Then bind `cxLaAt`, the
multiply-add/multiplication loops, and the top `cxModExp` row. The full `cxModExp`
source contract is still assumed by the top endpoint; this substitution is not the
complete modexp proof. No additional basic semantics is needed for the substitution.

## Gidney2025: real readout spec repair and two universal semantic rows

Both `mxDescending` and `mzDescending` formerly specified only the data word in `assumes`.
Their implementations toggle physical record bits. For `mzDescending`, a one-bit input
with data zero and record one leaves data one after the two conditional writes. Thus the
former universal reset row was false. The `.prog` now explicitly includes
`|0⟩_q[cb, cb + W)` in both input assertions. The existing record bounds and all-pairs
data/record separation already provide the required geometry. Circuit bodies, output
rows, probability columns and resource formulas are unchanged by this repair.

`SemanticProof.measureInput` is the shared parsed input writer. Its vector equals the
former data-only writer on the old prepared zero background, so the prepared proofs
remain valid through `measureInput_toVec` rather than being duplicated or weakened.

`HoareReadoutContracts.mz_parsed_contract` proves the full guarded parsed semantic row:
validity, data reset, and probability one for the recorded input word, on every admitted
supported state with arbitrary spectators. The off-diagonal support argument reuses
`mzDescending_pair` and the existing loop-label invariant.
`mx_parsed_contract` proves its full row, whose outcomes column is `none`, using the
existing `ez_recordBandAtWiresH` release theorem on arbitrary input matrices. Both
contracts derive geometry from the actual source guard and bind their command to the
real source call. Dependency gates exclude the old prepared-only proof as a substitute.
Both passed `g25-readout-contract-check-5.log`. The updated prepared source readers passed
`g25-readout-source-refresh-1.log` (3,752 jobs).

These contracts do not repair the deferred phase/table translation or establish the
coherent prime-step implementation, coherent tail or final approximation-to-success
estimate. Those remain the central obstacles to Gidney2025's full outcome chain. The
identified defects belong to this translation; no bug in the author's algorithm is proved.

`ReadoutContractRegression.dirty_record_defeats_old_row` now certifies the one-bit
counterexample and its actual parsed-call lowering (`g25-readout-regression-check-2.log`,
exit 0). The existing `mz_repaired_requires_is_satisfiable` remains applicable because
this repair changes only the input assertion, not the guard. The redundant unused
`HoareOutcomes.mzDescending_local_assertions` adapter was deleted: it supplied record
cleanliness outside the source contract and omitted the Born column. The new decoder
also reuses the existing `mz_requires_is_the_parse` pin instead of duplicating it.

The `Descending` names are misleading: both source bodies iterate `k` upwards with
positive stride. The proofs bind to that actual ascending loop. A future coordinated
source/API rename can clarify these names; this continuation preserves their identities.

## Validation and remaining coverage

The `.prog` reader cache is explicitly invalidated by `scripts/build/build_hoare.py`, because
ordinary Lake import tracking cannot observe source-reader IO dependencies. The explicit
refresh in `readout-runway-aggregate-1.log` rebuilt the planned source readers, then failed
at the aggregate import because a newly added module was absent from its initial build
graph. The subsequent complete build in `readout-runway-final-aggregate-1.log` includes
all final modules and cleanup edits: **4,437 jobs, exit 0**. Source hashes were rechecked
against `FullChainValidation.json`; no source changed between the refresh and final build.

`RecursiveContractCoverage.json` remains a checked-parser inventory of source contracts,
not a count of proved implementations. Recursive coverage remains incomplete. In
particular, a proved parent implementation does not certify every descendant's authored
row or prove that all recursive calls compose through those rows.

Failed direct attempts in this continuation concerned command-fold shape, explicit casts,
context reductions and guard arithmetic. They were fixed without `sorry`, custom axioms,
native decision or weakened outcome claims. A replacement-module check attempted during
the source refresh found an unavailable dependency object; this is not a successful check
and was superseded by the successful direct check and final aggregate after dependencies rebuilt.

Import-design finding: a runway-only consumer of `HoareLookupAddCoh` also imports
`HoareUnlookupCoh → Semantic.ChainUnlookup → Gidney2025.Semantic.LookupPPRow`.
Consequently a G25 source refresh temporarily invalidates dependencies of a CX runway
check. The four established runway-only helpers should eventually move to a focused
owner module, with existing consumers importing it; duplicating their proofs in CX
would make this worse. This dependency cleanup is not completed here.


The refreshed checked-parser inventory reports 33 reachable gadgets and 0 missing source
specs for GE2021, 50 and 29 for CainXu2026, and 50 and 23 for Gidney2025. These counts do
not establish recursive implementation correctness. **The full CainXu modexp contract,
Gidney2025 outcome chain and complete recursive gadget coverage remain open.**
