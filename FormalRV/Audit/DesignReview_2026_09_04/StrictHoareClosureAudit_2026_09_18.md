# Logical specification completion audit

**Coherent third-loop implementation validated, 2026-09-21:** the actual
parsed body now composes initialization, all iterations, cleanup and final
readout on coherent input families, retaining the saved measurement phases.
Existing proofs were recovered and reused in additive subject modules; no
existing proof body or source specification changed. The final Gidney outcome
remains open and the reviewed minimum remains **64/152**, including Gidney
**46/52**. See the [proof reuse and remaining work](GidneyThirdLoopCoherentReuse_2026_09_21.md).

**Declaration-scope correction, 2026-09-21:** the prior reviews of
`mxDescending` and `mzDescending` missed their declaration-derived record
origins. A checked normalized counterexample refutes the Z-readout outcome;
the X-readout proof still needs its origin premise discharged from source.
Both specifications are reopened while their existing channel proofs are
preserved. The current reviewed minimum is **64/152**: GE2021 13/36,
CainXu2026 5/64, Gidney2025 46/52. Six Gidney specifications remain open.
The final `1/8` outcome remains open. This supersedes earlier larger counts.
See the [checked diagnosis and reuse plan](GidneyReadoutDeclarationScope_2026_09_21.md).

**Fourier assertion repair validated, 2026-09-21:** the parsed stage and
full measurement assertions now name the physical record positions at their
declared origin. Their complete logical proofs reuse the existing channel
proofs. No circuit body or success bound changed, and no proof framework was
added. The aggregate passed 4,942 jobs and 6,707 clean checks; fresh
bindings, census and frozen-input hashes matched. Its intermediate count of
63/152 (Gidney2025 48/52) is superseded by the scope correction above. The final Gidney outcome remains open.
See the [repair and proof reuse](GidneyReadoutRecordOrigin_2026_09_21.md).

The user removed mandatory use of every callee's authored assertion on 2026-09-19.
Proofs from the actual lowered bodies and proofs composed with the existing Hoare
rules are both accepted. No existing proof must be rewritten just to change which
intermediate assertion the proof cites.

Completion still requires the current parsed assertion and definitions to describe
the actual command, the complete admitted input scope, every logical postcondition
and outcome, and discharge of additional semantic correctness assumptions. Fresh
source loading and the no-unproved-axiom check remain mandatory.

The top-level GE2021 and CainXu2026 program specifications already have proved
source-bound semantic theorems. Gidney2025's final outcome implementation is open.
The exhaustive standalone-specification review is unfinished. At least 64 authored
specifications have completed individual review (GE2021 13, CainXu2026 5,
Gidney2025 46), reconciled on 2026-09-21 against the successful aggregate and fresh
census. This is a lower bound, not a work-completion percentage. The 46 additional
reviews recognize existing proofs; no mathematics or infrastructure was duplicated.

The fresh cleanup census found conclusions for 150 of 152 authored specs:
GE2021 36/36, CainXu2026 64/64, Gidney2025 50/52. This includes conditional and
restricted-scope results. `gOnePrime` appeared only in hypotheses; `gApproxModexp`
also had no recognized conclusion. The cleanup build and fresh census passed;
evidence is recorded in `tmp/assertion-use-policy-removal/census-validation.json`.

The subsequent Gidney outcome continuation passed its aggregate, fresh top source
binding and census checks. It proves the parsed event's interpretation and actual
output-density probability expression, while the circuit's success bound remains
open. The reviewed count and positive-conclusion coverage above are unchanged.
See [the outcome note](GidneyOutcomeEvent_2026_09_20.md).

**Ideal outcome margin, validated 2026-09-20:** the existing EH reference
distribution now has a proved nonzero good-event bound of `1/6`, under the same
assumptions. The parsed Gidney guard supplies them. This leaves `1/24` for
circuit error while preserving the authored `1/8` target. The actual circuit
error bound and final outcome remain open; no whole specification was newly
closed. Validation passed 4,942 jobs, 6,665 clean checks and a fresh census
of 32,390 declarations with 332 source bindings. Frozen inputs and fresh
top bindings matched. Existing public statements are preserved; no Hoare
infrastructure was added. See the [margin proof and remaining gaps](GidneyOutcomeMargin_2026_09_20.md).

**Parsed-table obstruction, validated 2026-09-20:** Lean now proves that
the finite Gidney tables fail the required base-two power correspondence at
index 16: the parsed table gives residue `1`, while the required residue is
`2626`. The verified factoring logarithm `1773490`, when related to `ehLogD`,
requires `mx >= 22` under the authored guard. Restricting the tables to their
16 entries or appending the false correspondence cannot repair this instance.
This diagnoses a source arithmetic obstruction; the final program probability
has neither been proved nor refuted. No source assertion or success bound
changed. Validation passed 4,942 jobs, 6,675 clean checks, a fresh census,
source rebinding and frozen-input rehash. The reviewed minimum remains 58.
See the [certified diagnosis and source provenance](GidneyInstanceTableObstruction_2026_09_20.md).

**Table-range repair validated, 2026-09-20:** the actual parsed source now
computes its discrete-log tables for every admitted exponent bit. The top
QParamSpec explicitly states the two arithmetic existence requirements; Lean
derives the table power laws from them and proves their arithmetic admission
at the needed widths 22/1. A source-bound lemma also connects `resAt` to the
selected multiplier product. The bit-16 regression returns multiplier 2626.
Validation passed 4,942 jobs, 6,690 clean checks, fresh source bindings,
a fresh census and frozen-input rehash. The authored `1/8` target is unchanged.
The final Gidney outcome remains open. The existing mask and gradient
preparation proofs now cover their full authored input assertions, raising the
reviewed minimum to 60 (Gidney 45). This supersedes the old
zero-tail diagnosis for current source bytes. See the [repair and remaining work](GidneyTableRangeRepair_2026_09_20.md).

**Add-back input repair validated, 2026-09-21:** the repaired parsed
assertion now states its required scratch initialization and record separation.
The existing add-back Hoare composition proves its complete admitted input
scope. No quantum gate or success bound changed, and no new proof framework
was added. Validation passed 4,942 jobs, 6,700 clean checks, fresh source
bindings, census and frozen-input rehash. The reviewed minimum is 61/152
(Gidney2025 46/52); its final outcome remains open. See the
[repair and proof reuse](GidneyAddBackInputScope_2026_09_21.md).

The table records reviewed correctness, not a mandatory proof-organization style.
An entry awaiting review is not classified as an unproved specification.

## GE2021

36 authored rows; 13 reviewed complete.

| Source spec | Implementation presence | Reachable | Complete specification review |
|---|---|---|---|
| `ge2021Ideal` | Yes | Yes | **Reviewed complete** |
| `cosetPrepFromZero` | Yes | Yes | Awaiting review |
| `hadamards` | Yes | Yes | **Reviewed complete** |
| `gModExpIdealLoaded` | Yes | Yes | Awaiting review |
| `gIdealIQFT` | Yes | Yes | Awaiting review |
| `gExpAllMeasure` | Yes | Yes | **Reviewed complete** |
| `readout` | Yes | Yes | Awaiting review |
| `mulFromLowConst` | Yes | Yes | Awaiting review |
| `addConstInto` | Yes | Yes | **Reviewed complete** |
| `gMultiplicationRwLoaded` | Yes | Yes | Awaiting review |
| `gIdealIQFTRead` | Yes | Yes | Awaiting review |
| `mulAccConstLow` | Yes | Yes | Awaiting review |
| `accYSwapG` | Yes | Yes | Awaiting review |
| `mulAccConst` | Yes | Yes | Awaiting review |
| `cPrepConst` | Yes | Yes | **Reviewed complete** |
| `relocAdder` | Yes | Yes | **Reviewed complete** |
| `gMultiplyAddRwLoaded` | Yes | Yes | Awaiting review |
| `ctrlAddConst` | Yes | Yes | **Reviewed complete** |
| `cxCascade` | Yes | Yes | **Reviewed complete** |
| `relocMajChain` | Yes | Yes | **Reviewed complete** |
| `relocUmaChainRev` | Yes | Yes | **Reviewed complete** |
| `gLaRwAtLoaded` | Yes | Yes | Awaiting review |
| `cPrepMasked` | Yes | Yes | **Reviewed complete** |
| `cuccaroMAJ` | Yes | Yes | **Reviewed complete** |
| `cuccaroUMA` | Yes | Yes | **Reviewed complete** |
| `copyWindowTo` | Yes | Yes | Awaiting review |
| `gLaRunwayAt` | Yes | Yes | Awaiting review |
| `unaryQROMSegCoh` | Yes | Yes | Awaiting review |
| `gRunwayAdd` | Yes | Yes | Awaiting review |
| `ge2021Unlookup` | Yes | Yes | Awaiting review |
| `powerProduct` | Yes | Yes | Awaiting review |
| `ge2021UnlookPhaseup` | Yes | Yes | Awaiting review |
| `powerProductRelease` | Yes | Yes | Awaiting review |
| `maskedPhaseFlips` | Yes | Yes | Awaiting review |
| `mulInPlaceConst` | Yes | No | Awaiting review |
| `holdCtrl` | Yes | No | Awaiting review |

## CainXu2026

64 authored rows; 5 reviewed complete.

| Source spec | Implementation presence | Reachable | Complete specification review |
|---|---|---|---|
| `cainxu2026` | Yes | Yes | **Reviewed complete** |
| `cosetPrepFromZero` | Yes | Yes | Awaiting review |
| `hadamards` | Yes | Yes | **Reviewed complete** |
| `cxModExp` | Yes | Yes | Awaiting review |
| `cxIQFT` | Yes | Yes | Awaiting review |
| `cxExpMeasure` | Yes | Yes | **Reviewed complete** |
| `mulFromLowConst` | Yes | Yes | Awaiting review |
| `addConstInto` | Yes | Yes | Awaiting review |
| `cxMultiplication` | Yes | Yes | Awaiting review |
| `cxIQFTRead` | Yes | Yes | Awaiting review |
| `mulAccConstLow` | Yes | Yes | Awaiting review |
| `accYSwapG` | Yes | Yes | Awaiting review |
| `mulAccConst` | Yes | Yes | Awaiting review |
| `cPrepConst` | Yes | Yes | Awaiting review |
| `relocAdder` | Yes | Yes | Awaiting review |
| `cxMultiplyAdd` | Yes | Yes | Awaiting review |
| `ctrlAddConst` | Yes | Yes | Awaiting review |
| `cxCascade` | Yes | Yes | Awaiting review |
| `relocMajChain` | Yes | Yes | Awaiting review |
| `relocUmaChainRev` | Yes | Yes | Awaiting review |
| `cxLaAt` | Yes | Yes | Awaiting review |
| `cPrepMasked` | Yes | Yes | Awaiting review |
| `cuccaroMAJ` | Yes | Yes | Awaiting review |
| `cuccaroUMA` | Yes | Yes | Awaiting review |
| `copyWindowTo` | Yes | Yes | Awaiting review |
| `cxLaRunwayAt` | Yes | Yes | Awaiting review |
| `unaryQROMSegCoh` | Yes | Yes | Awaiting review |
| `qclaRunwayAddC` | Yes | Yes | Awaiting review |
| `cxUnlookup` | Yes | Yes | Awaiting review |
| `qclaPieceAddC` | Yes | Yes | Awaiting review |
| `cxPhaseFixup` | Yes | Yes | Awaiting review |
| `powerProductRelease` | Yes | Yes | Awaiting review |
| `qclaInPlace` | Yes | Yes | Awaiting review |
| `powerProduct` | Yes | Yes | Awaiting review |
| `maskedPhaseFlips` | Yes | Yes | Awaiting review |
| `qclaInitG` | Yes | Yes | **Reviewed complete** |
| `qclaInitP` | Yes | Yes | **Reviewed complete** |
| `qclaCarry` | Yes | Yes | Awaiting review |
| `qclaSumIn` | Yes | Yes | Awaiting review |
| `qclaNotB` | Yes | Yes | Awaiting review |
| `qclaComputeInv` | Yes | Yes | Awaiting review |
| `qclaPRounds` | Yes | Yes | Awaiting review |
| `qclaGRounds` | Yes | Yes | Awaiting review |
| `qclaCRounds` | Yes | Yes | Awaiting review |
| `qclaPRoundsInv` | Yes | Yes | Awaiting review |
| `qclaCarryInv` | Yes | Yes | Awaiting review |
| `qclaPLevel` | Yes | Yes | Awaiting review |
| `qclaGLevel` | Yes | Yes | Awaiting review |
| `qclaCLevel` | Yes | Yes | Awaiting review |
| `qclaCRoundsInv` | Yes | Yes | Awaiting review |
| `qclaGRoundsInv` | Yes | Yes | Awaiting review |
| `qclaSumOut` | Yes | No | Awaiting review |
| `qclaCompute` | Yes | No | Awaiting review |
| `qclaOutOfPlace` | Yes | No | Awaiting review |
| `qclaFanout` | Yes | No | Awaiting review |
| `qclaFanoutInv` | Yes | No | Awaiting review |
| `qclaMask` | Yes | No | Awaiting review |
| `qclaCtrlInPlace` | Yes | No | Awaiting review |
| `qclaInPlaceStd` | Yes | No | Awaiting review |
| `qclaOutOfPlaceStd` | Yes | No | Awaiting review |
| `qclaCtrlInPlaceStd` | Yes | No | Awaiting review |
| `qclaPieceAdd` | Yes | No | Awaiting review |
| `qclaRunwayAdd` | Yes | No | Awaiting review |
| `mulInPlaceConst` | Yes | No | Awaiting review |

## Gidney2025

52 authored rows; 46 reviewed complete.

| Source spec | Implementation presence | Reachable | Complete specification review |
|---|---|---|---|
| `gidney2025` | Yes | Yes | Unresolved; see gap details below |
| `gApproxModexp` | No | Yes | Unresolved; see gap details below |
| `mzDescending` | Yes | Yes | **Reopened: declaration record origin** |
| `gGradientPrep` | Yes | Yes | **Reviewed complete** |
| `gQftMeasure` | Yes | Yes | **Reviewed complete** |
| `scatterBand` | Yes | Yes | **Reviewed complete** |
| `gPrimes` | Yes | Yes | Unresolved; see gap details below |
| `tailAfterPrimes` | Yes | Yes | **Reviewed complete** |
| `gQftStage` | Yes | Yes | **Reviewed complete** |
| `gidneyAddNoCarry` | Yes | Yes | **Reviewed complete** |
| `gOnePrime` | No | Yes | Unresolved; see gap details below |
| `gLoop1` | Yes | Yes | **Reviewed complete** |
| `cxCascade` | Yes | Yes | **Reviewed complete** |
| `powerProduct` | Yes | Yes | **Reviewed complete** |
| `maskedPhaseFlips` | Yes | Yes | **Reviewed complete** |
| `powerProductRelease` | Yes | Yes | **Reviewed complete** |
| `gidneyForwardProp` | Yes | Yes | **Reviewed complete** |
| `finalCxCascade` | Yes | Yes | **Reviewed complete** |
| `gidneyMeasInteriorRev` | Yes | Yes | **Reviewed complete** |
| `gidneyMeasFirstRev` | Yes | Yes | **Reviewed complete** |
| `gLoop2` | Yes | Yes | **Reviewed complete** |
| `gLoop3` | Yes | Yes | **Reviewed complete** |
| `gLoop4` | Yes | Yes | **Reviewed complete** |
| `gUnloop3` | Yes | Yes | **Reviewed complete** |
| `gUnloop2` | Yes | Yes | **Reviewed complete** |
| `mxDescending` | Yes | Yes | **Reopened: declaration record origin** |
| `gidneyInterior` | Yes | Yes | **Reviewed complete** |
| `gidneyFirst` | Yes | Yes | **Reviewed complete** |
| `gLoop2Step` | Yes | Yes | **Reviewed complete** |
| `lookupPP` | Yes | Yes | **Reviewed complete** |
| `gLoop3Step` | Yes | Yes | **Reviewed complete** |
| `accYSwapG` | Yes | Yes | **Reviewed complete** |
| `gLoop4Step` | Yes | Yes | **Reviewed complete** |
| `gUnloop3Rounds` | Yes | Yes | **Reviewed complete** |
| `gUnloop2Step` | Yes | Yes | **Reviewed complete** |
| `addConstNoCarry` | Yes | Yes | **Reviewed complete** |
| `conditionalAddPNC` | Yes | Yes | **Reviewed complete** |
| `gidneyModAddSub` | Yes | Yes | **Reviewed complete** |
| `gidneyModAddBackRec` | Yes | Yes | **Reviewed complete** |
| `gidneyCompare` | Yes | Yes | **Reviewed complete** |
| `gUnloop3Round` | Yes | Yes | **Reviewed complete** |
| `prepConst` | Yes | Yes | **Reviewed complete** |
| `prepMaskedP` | Yes | Yes | **Reviewed complete** |
| `gidneyForward` | Yes | Yes | **Reviewed complete** |
| `gUnloop3HalfA` | Yes | Yes | **Reviewed complete** |
| `ventCorrectAt` | Yes | Yes | **Reviewed complete** |
| `gUnloop3HalfB` | Yes | Yes | **Reviewed complete** |
| `gidneyLast` | Yes | Yes | **Reviewed complete** |
| `gUnloop3Step` | Yes | Yes | **Reviewed complete** |
| `gidneyMeasReverse` | Yes | No | **Reviewed complete** |
| `gidneyMeasLastRev` | Yes | No | **Reviewed complete** |
| `gidneyModAddBack` | Yes | Yes | **Reviewed complete** |

The following dated review notes preserve their original pending state. All 46
additional reviews were validated on 2026-09-20; the table above is current.

## Existing proof scope review during validation, 2026-09-19

Five further existing Gidney2025 proofs cover their authored logical assertions:
`HoareLoop3A2Semantic.parsed_rows` for `gLoop3Step` and
`HoareModAddBackSource.parsed_semantic` for `gidneyModAddBackRec`, plus the
`parsed_contract` theorems in `HoareLoop3A2ParentContract`,
`HoareLoop4StepContract` and `HoareLoop4LoopContract` for `gLoop3`, `gLoop4Step`
and `gLoop4` respectively.
Their review evidence and frozen source hashes are recorded in the companion JSON
under `existingProofReviewPendingValidation20260919`. They remain pending the
current aggregate and fresh census; the counts above have not been increased.
No mathematical proof, assertion or infrastructure was added for this review.

The third-step assertion, definitions and gadget environment all read the current
canonical `Gidney2025.prog`. Historical comments describing an uninstalled
candidate are stale. The theorem covers every authored measurement binder and
amplitude family, matches the declared record origin, and supplies the existing
arithmetic proofs internally. This establishes the step's conditional assertion.
The current third-loop parent also has its per-basis Hoare proof. A stronger
coherent phase result for the enclosing algorithm and its final outcome remain
separate work.

The add-back placement binder is already covered by `parsed_placements`: every
`off < dim` selects the actual call lowered at that offset. The remaining binders
are handled by `placed`, and the universal `semantic` theorem supplies physical
validity and all logical columns at each instance. Reading `binders.tail` alone
would incorrectly overlook this existing outer quantifier. Its conditional record
band subtracts the same declaration width used by the assertion context.

The other three proofs conclude the standard universal `Block` judgment and bind
it to the actual parsed command. `gLoop3` composes initialization, both loop ranges
and final readout; the fourth-loop proofs cover their authored amplitude families
and spectators. Their source assertions have empty classical columns, no `given`
clause or approximation error, and `outcomes none`. Thus `Block` covers all their
authored logical claims. Requiring a new `SemanticAt` wrapper for these rows would
add a proof packaging requirement that the user did not request. This review does
not claim their resource columns or a separate physical-validity theorem.

The record-context review also resolved why GE `readout` and Gidney `gQftStage` and
`gQftMeasure` have zero-origin local theorems. The executable parser removes the
reserved record base from gadget bodies and rebases record arguments at program
call sites. Lowering then uses those physical addresses directly. GE's existing
`HoareReadoutAdmission.callCtx_values` supplies this local context in the proved
whole program. These are proofs about the actual parsed gadgets.

The generic `blockCtx` separately uses the declaration's `q:` width as the
assertion-record origin. The local theorems do not themselves equate that context
with their zero-origin context. This remaining standalone-scope question must be
resolved explicitly before promoting those three rows. It does not invalidate
the local theorems or justify duplicating their channel proofs.

## Arithmetic and preparation review during validation, 2026-09-19

The later loop review below supersedes this section's pending-review total.

Fourteen more existing proofs were reviewed in the next pass. Together with the
five rows above, nineteen additional reviews await the current aggregate and
fresh census. The companion JSON records each proof, scope argument and frozen
source/module hashes. The reviewed minimum has not yet been increased.

| Paper | Existing source assertions reviewed in this pass | Proof module |
|---|---|---|
| GE2021 | `cuccaroMAJ`, `cuccaroUMA` | `SharedArithLeaves` |
| GE2021 | `ctrlAddConst`, `addConstInto` | `SharedCtrlAdd` |
| CainXu2026 | `qclaInitP`, `qclaInitG` | `HoareLeaves` |
| Gidney2025 | `gidneyFirst`, `gidneyInterior`, `gidneyLast`, `finalCxCascade`, `gidneyForwardProp`, `gidneyForward` | `HoareForwardSource` |
| Gidney2025 | `prepConst`, `prepMaskedP` | `HoarePrepContracts` |

These source assertions contain exact quantum pre/postconditions and `outcomes
none`, with no conditional or classical assertion clause. Each reviewed endpoint
pairs the actual parsed call with a universal `Block`. The existing locality and
cell rules supply the admitted state scope; none is counted from a prepared-state
lemma alone. Resource columns are outside this logical review.

The forward-adder endpoints expose numeric size hypotheses. They are precisely
the authored guards. Writing `i = j+1` for `gidneyLast` covers every admitted
`i >= 1`; writing `n = j+2` for `gidneyForward` covers every admitted `n >= 2`.
The transported arithmetic definitions are checked for agreement with the current
source definitions. This reuses the existing example proof and its lowering
equalities rather than proving the same arithmetic again.

The GE proofs cover arbitrary authored amplitude families. The constant adders
already compose preparation, relocated addition and unpreparation internally.
The Cain initialization proofs derive all stride, separation and fit conditions
from `requires` and cover every source input binder, including correlations with
exterior wires. No additional correctness assumption remains in these endpoints.


## Existing loop proofs reviewed during validation, 2026-09-19

Seven further Gidney2025 assertions already have complete logical proofs:
`gLoop1`, `gLoop2Step`, `gLoop2`, `gUnloop2Step`, `gUnloop2`, `gUnloop3`, and
`tailAfterPrimes`. The companion audit JSON records their actual parsed-call
endpoints, full source scope and hashes matched to the frozen build inputs.
There are now 26 additional existing-proof reviews pending validation, beyond
the two top-level reviews already scheduled in the running finalizer.

The first-loop proof covers all i<P+1, including the tail's i=P instance, and
arbitrary amplitudes. The second-loop proofs cover their full coherent input
families and all forward or reverse trips. The reverse step's n=m+2 form covers
every source-admitted n>=2; the reverse loop adds no positivity assumption on
modulus. Their existing locality rules establish the full Block assertions.

The third reverse loop and tail have complete proofs of their authored basis
assertions. Their remaining context hypotheses identify runtime parameters and
tables; they do not assume another gadget's correctness. These basis assertions
do not establish the stronger coherent phase cancellation or final Gidney outcome.
All seven have no classical or conditional clause, approximation error, or outcome
claim. No new semantic wrapper, mathematical proof or infrastructure was added.

Counts remain unchanged until the current aggregate and fresh census pass and
these reviews are reconciled with that evidence. This is review progress, not
seven newly proved assertions or an exact completion percentage.


## Remaining Gidney scope after existing-proof review, 2026-09-19

The review now records 46 additional existing proofs pending the current aggregate
and fresh census: 40 Gidney2025, four GE2021 and two CainXu2026. This supersedes the
26-review total above. The running finalizer still promotes only its previously
scheduled two top-level proofs; the additional reviews must be reconciled afterward.
No validated count has changed and no mathematical proof was added.

The latest twenty reviews cover five reverse-loop components, eleven arithmetic/
lookup/phase primitives and four measured reverse-adder rows. Existing full Hoare
proofs cover empty loops, zero-width release, arbitrary source strides, spectators,
and every authored placement. The shared constant-adder Values structure gives an
unused auxiliary variable the same value as the relevant parameter; the unused
variable is absent from that assertion and circuit, so this excludes no source input.
The exact comparator and masked-phase signs are preserved.

At the earlier review, 43 of 52 Gidney assertions were awaiting validation.
That validation passed. The September 20 checkpoint closed the two preparation
gaps, and the September 21 checkpoint closes the standard add-back input scope.
Now 46 are reviewed complete and six remain unresolved. The earlier gap list
below records these closures:

| Source assertion | Remaining work |
|---|---|
| `gidney2025` | Actual final program and authored success outcome. The positive census includes intentional skip controls, which do not prove this claim. |
| `gApproxModexp` | Full approximate modular-exponentiation result; no recognized implementation conclusion in the prior census. |
| `gOnePrime` | Full coherent one-prime result; no recognized implementation conclusion in the prior census. |
| `gPrimes` | Supply the one-prime proofs to the existing, valid conditional Hoare composition. |
| `scatterBand` | **Closed:** the existing H-band proof now covers the complete authored input scope and parsed call. |
| `gGradientPrep` | **Closed:** the existing H-band/rotation proof now covers the complete authored input scope and parsed call. |
| `gQftStage`, `gQftMeasure` | **Closed 2026-09-21:** repaired declaration-relative record assertions, proved through the original channel proofs and actual parsed calls. |
| `gidneyModAddBack` | **Closed 2026-09-21:** missing input preconditions repaired; existing Hoare composition proves every admitted input and the parsed call. |

Unresolved coverage does not establish a false assertion or paper bug. In
particular, the old add-back row needs investigation before any source repair.
The preparation gaps should reuse the maintained locality/frame rules and existing
mathematics; a new interpreter or proof framework is unnecessary.

## Existing adder proofs reviewed, 2026-09-21

The GE2021 `relocMajChain`,
`relocUmaChainRev`, and `relocAdder` proofs already cover all authored amplitude
families and admitted states, bind to the actual parsed calls, and derive their
layout bounds from the source preconditions. Their outcomes are `none`. The
existing well-typed finite gate proofs supply termination; no extra semantic
assumptions, source edits, or new proofs were added. Their signatures and sources
were matched to the fresh Fourier-checkpoint census and rehashed import closure.
The reviewed minimum is now 66/152: GE2021 13/36, CainXu2026 5/64, Gidney2025 48/52.
This recognizes existing work, not three newly implemented proofs. The inspected
GE swap endpoint only covers unit strides, so that review remains unresolved.
Evidence: `compiler/_scratch/existing-row-review-20260921/review.json`.
