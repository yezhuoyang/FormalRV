# Coherent power-product release continuation

The current target is the actual parsed GE2021 `powerProductRelease`, retaining arbitrary finite complex amplitudes and its explicit measurement records.

## Stale proof boundary found before reuse

`Shor/ProgramAdapters/GE2021/IdealQFT/UnlookupChannel.lean:557` contains the useful order-sensitive sweep theorem `shipped_release_sweep_clears`. Its source still uses `measStep ppReleaseWire ppReleaseFixup`, as does `LoopLeafSemantics.lean:191`. The maintained `Unlookup/MeasuredRelease.lean:139` now requires a distinct record argument: `measStep (q s : GExpr) (body : Circ)`.

The old two-argument call therefore does not describe the current lowered command. `MeasuredRelease.lean:157` explicitly records why the former channel equality with an unrecorded release was removed. The existing `UnlookupChannel.olean` timestamp was 2026-08-16 when inspected; it is not evidence that this old source currently builds or that it proves the explicit-record gadget.

The reusable mathematics is the release ordering and power-product invariant, not that stale syntax-to-channel identification.

## Maintained proof route

`QParamSpec/Hoare/MeasuredUncompute.lean:90` proves `phaseRelease_pair_cancel` for the actual H / distinct record write / conditional phase-and-X command. It acts on an arbitrary pair of basis vectors and produces two half-weight branches with the same data label. This is strong enough for arbitrary coherent finite sums; the older `MxLC` result alone is not.

`Audit/GidneyEkera2021/Semantic/PowerProductRelease.lean:253` pins the parsed body to the existing `ppReleaseCom`, including its measured sweep, CX copy-back, and X reset. `Resource/Chain.lean` pins `pprBody` to `powerProductRelease_defines`. The new proof must use these current source pins.

The intended input invariant is: each family member has an address value, every power-product slot holds `ppUpto` of that value and mask, and the new record band is clear. Other wires, including earlier records, are arbitrary. The intended output is the existing normalized record mixture of the same coherent family with `relAct` applied, retaining the original coefficients. Existing `relAct_clears_pp_at_every_k` and frame results identify the final data values.

## Completed coherent release theorem

`Audit/GidneyEkera2021/HoarePPReleaseCoh.lean` now proves this route. `parsed_call_superposition` starts from the maintained parsed `powerProductRelease` call, identifies its command through `powerProductRelease_defines` and `ppr_body_lower`, and transports every cross term of an arbitrary finite complex amplitude family. It states the unchanged address bits and the cleared full power-product workspace, including width zero. The result retains the exact fresh record mixture, weighted by `(1/2)^(2^k-k-1)`; it does not erase the record register or assume a diagonal input.

The proof uses the existing `phaseRelease_pair_cancel`, existing gate pair actions, existing `ppUpto` value invariant, and existing `relAct` cleanup theorem. The only sequence-helper change was generalizing the maintained `Unlookup/FoldAlgebra` index type and adding its variable-length flattening theorem. The obsolete unrecorded `UnlookupChannel` source remains unported and is not a dependency of the new theorem.

Direct Lean checking passed with exit zero (`pprelease-coh-family-direct2.log`), including all eight `#verify_clean` gates. Only the standard `propext`, `Quot.sound`, and `Classical.choice` axioms occur. The parent task owns the subsequent ordinary build and aggregate validation.

The release theorem was subsequently extended with `release_pair_mix` and `release_superposition_mix`. Earlier records may occupy any list above the power-product data band and below the fresh record band. The proof retains that mixture and appends exactly the new records. It reuses the existing data action, `mix_xConj`, and pair theorem; it does not mistake a previously measured state for a pure input. Direct checking passed with all ten clean gates (`pprelease-coh-record-family-direct.log`).

The common pair-to-record-mixture algebra now lives once in `QParamSpec/Hoare/MeasuredUncompute.lean` as `xConj_outerOf` and `fresh_record_pair_mix`. The PPR-local copy was removed. The shared owner passed direct checking and its subsequent ordinary build.

## Completed measured phaseup channel and table bridge

`Audit/GidneyEkera2021/HoareUnlookPhaseupCoh.lean` proves the masked-grid pair action using the maintained `BasisCZ.czGridMat_on_basis`, applies the recorded release rule to each actual `phCell`, and composes the loop with canonical `Triple.range`. Its invariant is the existing `phAct` on the data and the explicit first `n` fair records. It lifts this identity to arbitrary finite complex amplitude families and binds it to the maintained parsed `ge2021UnlookPhaseup` call with `upp_lower`.

The final `parsed_call_superposition_of_table` theorem uses the constructed `phaseWordN` relation and `HoarePhaseTablePacking.packed_grid_parity` to discharge the grid's parity condition. It is valid for arbitrary truth tables and addresses satisfying the stated lookup and power-product values. It assumes no output phase law and has no zero-table specialization. Direct checking passed with seven clean gates (`phaseup-coh-table-direct4.log`).

`Audit/GidneyEkera2021/HoarePhaseTableSource.lean` pins the actual `gePhaseCoeff` and `gePhaseWord` source definitions and proves that their `SExpr.evalF` values are the arithmetic coefficients and packed words. Application fuel grows only with the four fixed call levels, not with the table width. `word_eq_of_source_equality` consumes an actual `SProp'.holds` equality and both arrays' bindings to the same context, producing the packed-word equality needed by the channel proof. All six clean gates and the ordinary build passed.

The temporary phaseup proof copy was deleted after promotion; diagnostic logs remain. The source table bridge subsequently passed its ordinary build with the packing and coherent preparation owners (3728 jobs). The latest PPR mixture extension and table-driven phaseup passed the ordinary build together (3792 jobs).

## Whole coherent unlookup composition

`Audit/GidneyEkera2021/HoareUnlookupCoh.lean` composes the actual five commands: low power-product preparation, high preparation, measured phaseup, low release, and high release. It reuses the existing `unlCom`, `ppAct_off`, `relAct_off`, and release cleanup facts rather than defining another command semantics or frame induction.

`parsed_call_lower` identifies this command with the maintained parsed `ge2021Unlookup` call at fuel `fuel + 16`, with arbitrary caller arrays and evaluation environments. Each child command uses its existing source lowering. This source pin passed direct Lean checking; it is not inferred from the older basis-row chain.

`whole_superposition` proves that arbitrary finite complex amplitude families retain their original amplitudes, with only the looked-up positions cleared. The two initially zero power-product workspaces return to their original zero state. The proof derives the power-product values from preparation, derives the phase correction from the constructive `phaseWordN` table equality, and transports the measurement mixtures through both releases. Its output retains every measured record, weighted by `(1/2)^(W + rLow + rHigh)`, where `rHalf = 2^halfWidth - halfWidth - 1`. No table-zero specialization, diagonal-input assumption, output equality assumption, or freely supplied phase law appears in the theorem.

The initial complete composition passed both clean gates with exit zero (`unlookup-coh-composition-direct2.log`). The final source-call capstone and contiguous-record normalization are checked separately in `unlookup-coh-parsed-direct2.log`; the parent task owns the subsequent ordinary build.

The final unlookup capstone passed its ordinary build (3798 jobs), including all three clean gates. Its record-band concatenation now reuses the maintained `SegCohSpecSide.bandOf_append` instead of a private copy. A direct retry during the next source refresh failed before elaboration because that refresh had temporarily removed `Semantic/Bindings.olean`; it is not a semantic proof diagnostic. The parent owns the fresh-source integration build.

## Coherent lookup, addition, and full unlookup

`Audit/GidneyEkera2021/HoareLookupAddCoh.lean` composes the maintained coherent segmented QROM, relocated runway adder, and full coherent unlookup. The source lowering theorem binds the three commands to the actual parsed `gLaRunwayAt` call. The channel proof preserves the earlier QROM record mixture through the adder and appends the phaseup and release records, reusing the existing measurement and gate semantics.

The arithmetic capstone is explicitly specialized to the admitted top geometry `gSep = pieceLen = bits`. It adds the selected table word to the accumulator modulo `2^bits` while restoring the address, ancilla, power-product, addend, carry, and control wires. The proof supports arbitrary finite complex amplitude families, including every cross term. It derives the lookup values, adder result, and phase cancellation from their maintained proofs; it assumes neither an output equality nor a free phase law.

The final `parsed_single_piece_channel` theorem passed direct Lean checking with all fifteen clean gates and no warnings (`lookup-add-coh-parsed-direct.log`). The ordinary integration build is still pending at this note update. The general authored gLa row must explicitly acquire the supported geometry before this specialized result can discharge that whole row.

Subsequent ordinary validation passed (3835 jobs): all fifteen lookup-add gates, the three zero-amplitude regression gates, and the three repaired unlookup gates were accepted. The canonical gLa row now explicitly requires `gSep = bits` and `pieceLen = bits`.

## Canonical contract integration

The emitter has now generated canonical `GE2021.qppm` and strictly validated all 33 reachable gadget rows plus the program (exit zero, `resource-emitter-GE-check.log`). A readability pass will rename generated resource functions without changing the semantic rows or gadget bodies. Its owner is also protecting strengthened authored rows from accidental future replacement.

The remaining semantic integration is to strengthen the standalone PP, release, phaseup, unlookup, and supported gLa rows in this canonical file, then extract their exact coherent input and table guards. The strict parser entry is `qppm_authored_gadget_contract_def ... from "FormalRV/Audit/GidneyEkera2021/GE2021.qppm" for "ge2021Unlookup"`, from `QParamSpecPPM.BoundContract`; a shared GE binding owner is being prepared to avoid repeated parsing. `HoarePhaseTableContract.lean` reuses `DefEnvCongr` to relate the canonical file's resource-extended definition environment to the existing source phase-table evaluator proof. It checks only the closed reachable set `gePhaseWord`, `gePhaseCoeff`, `halfLo`, `halfHi`, `ppSpec`, and `bit`.

These source channel theorems do not by themselves prove the current basis-only authored rows have been coherently strengthened, certify physical compilation, or prove full Shor success. Those remaining boundaries must stay explicit until their own canonical contract and compilation checks pass.

### Probability scaling when strengthening a basis row

The old phaseup and unlookup rows use normalized basis inputs and state a fixed one-half record probability. Copying that outcome unchanged into a new unrestricted `∀α` coherent row would introduce a false claim: at `α = 0`, the input density is zero, the channel maps it to zero, and its raw Born weight is zero. This is a necessary correction during the coherent migration, not a refutation of the original normalized basis-row probability.

The maintained semantics is explicit: `QParamMeaning.lean` defines `bandReadsProb` by a matrix trace and `outcomesHolds` compares its real value without normalizing the state. The grammar also explicitly permits arbitrary, unnormalized complex amplitude families. The coherent stage rows therefore use `outcomes none`, retaining full quantum assumes/ensures and fresh-record conditions. Their channel theorems retain the exact normalized record mixture; a numerical one-half probability follows when the input has unit trace. The final normalized Shor outcome remains a separate public probability obligation.

`CoherentOutcomeRegression.lean` checks the minimal zero-amplitude counterexample using the existing channel linearity and outcome evaluator. It introduces no normalization convention or alternate probability semantics.

### Explicit spectator coherence in canonical stage contracts

A local pure-marginal contract indexed only by address and accumulator does not itself admit an accumulator entangled with exponent, source, or other spectator registers. The maintained cell frame rule preserves projector support and assumes a separate pair-channel action; it is not a theorem that upgrades such a local pure-marginal row to an arbitrary entangled input. The full channel proofs already support arbitrary global basis-label families, but the earlier authored coherent rows did not expose that scope.

All seven relevant canonical rows now have a common environment index `z < 2^dim`. Their amplitudes depend jointly on `z` and the local indices, and explicit disjoint spectator slices `|z >> lo⟩_q[lo, hi)` occur on both sides. The slices cover every untouched wire, including the gap bands between workspaces and the suffix after the new records. The record band is zero only in `assumes` and omitted from `ensures`, so the output can retain its actual measurement mixture. For example, gLa uses `α(z + 2^dim*(a + 2^w*x))`, not a product of independent local and spectator amplitudes.

The seven rows are `powerProduct`, `powerProductRelease`, `maskedPhaseFlips`, `unaryQROMSegCoh`, `ge2021UnlookPhaseup`, `ge2021Unlookup`, and `gLaRunwayAt`. Phaseup and unlookup preserve both supported orders of the segmented position band, using `min`/`max` only to select the disjoint gap endpoints. Their guards explicitly put every actual position inside its declared segmented extent: with arbitrary strides, the final indexed position need not be the largest one, so the extent endpoint alone is insufficient. The canonical QROM row uses the actual gLa layout with the segmented target before the address. Its fixed `y` and control `u` remain basis parameters; gLa supplies `y = 0`, `u = 1`, while address and spectator coherence is unrestricted.

The shared `QppmBindings.lean` owner strictly parsed the spectator-bearing artifact and passed its ordinary refresh (3828 jobs), including five gates covering all 33 gadget selections, the explicit program, shared definitions, and correspondence of every body and parameter list to the actual declaration. Binding a row is not proving it. `HoareQppmStageContracts.lean` separately extracts the actual phase guards and supported geometry, and the remaining expression/quantum-assertion adapters must connect the full parsed assumptions and conclusions to the already-proved channel families before a stage row is reported discharged.

### Composing after earlier measurements

The spectator slices deliberately include earlier record wires. After one measured call those wires are mixed, so its output is not literally the next row's pure prepared input for one fixed amplitude assignment. `Triple.frame` only conjoins a preserved predicate; it does not turn a mixed record state into a pure input. Reporting a direct `Block` assumes/ensures match at this point would be incorrect.

The maintained route is an explicit record-mixture invariant `(1/2)^r • mix oldRecords (superOf ... F)`. The proved family channel extends through earlier record flips only after its input predicate is shown stable and its actual data action is shown to commute with those flips. `family_channel_mix` and `xConj_superOf` have been moved from the gLa owner into `QParamSpec/Hoare/MeasuredUncompute.lean`, with their local copies removed. The shared owner passed direct checking with seven clean gates. This is linear algebra over the existing channel and mixture definitions, not new measurement semantics.

Each such equation enters canonical composition through `Triple.exactState`, `Triple.seq`, and `Triple.range`. The derived call interface must retain the record ledger and connect the invariant's family endpoints to the parsed quantum writers. It is not a claim that the raw pure-row predicates directly match after a measured call. The complete parsed writer adapters remain a separate obligation.

### Scope correction: audited `.prog` semantic correctness

The user clarified that this task owns semantic correctness of the audited `.prog` files; another task owns `.qppm`. Canonical artifact edits and further `.qppm` adapters stopped at that clarification. The unfinished canonical writer adapter is preserved as `QppmLookupAddWriters_Incomplete.lean.txt`, outside the maintained module graph. Its last direct check accepted 13 helper gates (`lookup-add-writers-direct6.log`), including the exact tensor evaluation, but it did not discharge the complete canonical contract.

`HoareLookupAddWriters.lean` now targets `HoareLookupAddContract.lookupAdd`, which is parsed from `GE2021.prog`. Its initial source port passed all 12 helper gates (`source-lookup-add-writers-direct1.log`). These pin the actual two-sum quantum columns and turn them into the existing coherent density family. The full source channel already comes from `HoareLookupAddCoh.parsed_single_piece_channel`, bound to the parsed `.prog` gadget body. The remaining source writer normalization and quantum postcondition bridge will connect these two checked paths.

The source top precondition already admits only `gSep = pieceLen = bits`; the general gLa row is preserved. A single-piece theorem does not discharge its unsupported general geometry. Its current local amplitude family also does not itself admit arbitrary correlated spectators, although the stronger source-bound channel theorem does. Upper-loop composition must keep using that stronger family theorem and the explicit record invariant; it must not silently infer entangled scope from a local pure-state row.


### Loaded arithmetic source rows: confirmed interface defects

The current `.prog` `gLaRwAtLoaded` row preserves the exponent window and clears a lookup zone but states no target arithmetic. Its `gMultiplyAddRwLoaded` and `gMultiplicationRwLoaded` callers additionally prepare only the zero exponent window. The actual top program prepares a coherent, generally nonzero exponent register. These rows therefore do not describe the functional call chain being proved, even though the separate source-bound channel theorems already preserve arbitrary finite amplitude families.

The focused correction is to give these three rows coherent joint exponent/data/spectator families, explicit fresh record bands, and the actual finite-register addition formulas. Their supported semantic domain will say `gSep = pieceLen = bits`, as the top precondition already does. Truth-word bounds and the constructive `gePhaseWord` condition must be caller guards, not free assumptions about an unlookup output. Algorithm bodies and general resource formulas remain unchanged. A shallow `gePassSum` names the existing bounded sum of table words; two nonrecursive expressions describe the two consecutive pass updates modulo `2^bits`.

This does not justify exact ideal modular exponentiation on finite coset states. The remaining full-modexp interface must expose the actual recurrence or a proved approximation bound. In particular a recursive source function cannot be justified by assuming that the historical expression fuel 64 is sufficient for all loop lengths.

### Resource-only examples and dependency placement

`Resource/Chain.lean` labels several concrete cost calculations as proofs that every source precondition holds. The loaded-cell, pass, and modexp examples use `cb = 0` while their control wires are respectively 29, 53, and 54; each violates the current `ctrl < cb` record-separation requirement. The general gLa cost example has the same defect (`ctrl = 18`, `cb = 0`). These remain valid witnesses of the resource column, because `SpecCost` checks the resource entries, not the quantum columns or `requires`. They are not semantic precondition witnesses. No theorem asserting the full requires of these loaded rows was found among their maintained clients; the existing proofs only select the resource column.

The old `Resource/Program.lean` cost point is likewise already rejected by the current table stride requirement (`tSize = 4` with `wExp = wMul = 2`, requiring 16), and uses `ehL = 0`, which the corrected success precondition excludes. Its historical count proofs must not be described as full top-precondition certificates.

The source writer temporarily depends on `Resource/Program.lean` only because the generic `regWidthN` and `regWidth_value_gen` are defined there; its remaining count-expression helpers live in `Resource/Chain.lean`. Moving that exact pair earlier, preserving names and proof, permits the writer to import the earlier owner. A separate cross-paper import through the maintained PP-release helpers currently causes a GE direct check to wait on Gidney2025 source bindings; that broader shared-helper ownership issue remains outside this proof pass.


### Completed source lookup-add assertion bridge

`HoareLookupAddWriters.lean` passed ordinary validation (3753 jobs), accepting all 17 gates. The new `HoareLookupAddSource.lean` passed its actual-file direct check (`source-lookup-add-channel-direct7.log`, exit zero), accepting all seven clean gates. `parsed_source_correct` obtains the actual parsed `gLaRunwayAt` lowering and proves its existing `specTriple`, including every amplitude family in the source `∀α` binder. `tables_of_requires` extracts both truth-word bounds and the constructive phase-table law from the actual source precondition; neither an output equation nor free phase-cancellation law is an assumption. The postcondition uses the existing record-forgetting theorem on exactly the fresh record band.

The theorem explicitly specializes to positive single-piece width, the source top program's admitted geometry. It leaves the general multi-piece gLa row open and does not claim local source amplitudes imply arbitrary entangled spectators. Stronger source-bound family channel theorems remain the derived interface used by measured upper loops. The temporary combined writer/source scratch was deleted after this actual-file pass; its logs are retained. Three style-only unnecessarySimpa warnings remain in the direct log.


### Installed source row repairs and shared-helper move

The three loaded arithmetic rows in `GE2021.shared.prog` have now been replaced: loaded cell, complete pass, and two-pass multiplication. They bind arbitrary coherent joint exponent/data/spectator amplitudes, require fresh record bands and constructive table guards, and explicitly admit only the top's supported one-piece geometry. The pass and two-pass outputs use the new nonrecursive `gePassSum`, `geMulP`, and `geMulW` expressions. Every intermediate pass reduces modulo `2^bits`; these rows make no exact ideal coset-arithmetic claim. The full modexp cleanup row remains an explicitly unfinished upper interface.

The edit checked all 35 resource columns and all 36 gadget/program bodies against their pre-edit text and found them identical. The canonical `.qppm` file was not modified. No existing Lean full-precondition witness for the three changed rows was found; the maintained cost witnesses retain their general multi-piece domain.

The exact `regWidthN`/`regWidth_value_gen` declaration pair was moved from `Resource/Program.lean` into `Resource/Chain.lean`, preserving its namespace, names, statement, and proof. `HoareLookupAddWriters.lean` now imports Chain directly. Historical resource-example prose in Chain and Program was corrected to state its actual resource-only scope, including explicit counterexamples to the old full-precondition labels. Source freshness and ordinary integration of these edits are the next validation step; the direct source capstone pass above preceded these source/interface edits.


The first fresh build rejected a source continuation beginning with a bare fourth quantifier.
The existing reader treats such a line as a new binder prefix. Joining the quantifier prefix
onto one line fixed this without a grammar change. A focused direct reader check then passed
both parseChecked and parseSpecFile, finding 36 expanded spec blocks and the intended amplitude
binder on all three strengthened rows (loaded-source-parse-direct2.log, exit zero).

The loaded-cell source row permits its lookup zone to end at eBase + eWin*wExp. The initial
parsed_cell_channel helper unnecessarily required the stronger endpoint eBase. Its local
geometry premise and pass caller were adjusted to use the actual exponent-window address;
the source row was not narrowed. The existing contiguous-writer helpers rangeValue_at and
rangeZero_at were made public with statements and proofs unchanged for the cell adapter.

### Loaded-cell source adapter and shared layout values (continuation)

The deliberate GE source refresh passed after flattening the loaded-row phase-guard quantifier prefix to the existing reader’s line format. The parent reported ordinary acceptance of the complete `HoareLookupAddSource` seven gates, the generalized `HoareLoadedPass`, `HoareLoadedComposition`, and `HoareLoadedPassError`. The three new loaded arithmetic rows therefore have a freshly parsed source environment; this does not by itself prove their quantum columns.

`HoareLoadedCellSource.lean` is the new adapter for the actual `gLaRwAtLoaded` row. Its completed initial direct check accepted the four-sum coherent density conversion, the exact loaded-table index, the runway-result evaluator, the source writer shapes, and the complete operational writer suffix. Its remaining full source capstone is drafted, including source requires decoding and fresh-record exclusion, but is still awaiting a complete direct check. Do not count this row as discharged until that check and its clean gate succeed.

The source’s cell geometry allows `zoneEnd ≤ eBase + eWin*wExp`; it does not require `zoneEnd ≤ eBase`. The maintained cell channel was generalized narrowly to that exact condition; pass callers continue to satisfy the stronger global placement. This preserves the actual row’s admitted scope.

The source preparation adapter also needed the cell’s pure workspace values. To avoid a dependency on the whole coherent arithmetic channel, those checked helpers were moved into `HoareSourceLayoutValue.lean`, importing only `Resource.Chain` and the shared expression rail. It contains the actual source lookup pins and constant-fuel evaluations of `zoneStride`, `zoneBase`, and the one-piece `regWidth`. Direct check `source-layout-value-direct2.log` exited 0 and accepted all four clean gates. There is no new quantum semantics or replacement source evaluator.

Import races during the subsequent parent-owned ordinary rebuild stopped cell checks before elaboration: first `QParamBinding.olean`, then `Semantic/RunwayAdd.olean`, then `Resource/Loops.olean` were temporarily absent. These are not successful cell proof checks and are not recorded as semantic failures. They illustrate why leaf verification needs stable dependency generations and why source-value helpers should have smaller import closures.

### Loaded-cell source capstone: actual-file direct PASS

`HoareLoadedCellSource.lean` now passes its actual-file direct check, exit 0, with all 26 clean gates and no warnings (`loaded-cell-source-direct9.log`). The capstone `parsed_source_correct` produces an actual parsed `gLaRwAtLoaded` call and proves `specTriple` for the strengthened source row. Every scalar geometry condition, table-word bound, and constructive packed phase law is derived from that row’s parsed `requires`; there is no caller-supplied lowering, arithmetic output law, or phase-cancellation premise. The source’s arbitrary complex amplitude family spans exponent, source word, target word, and spectators jointly. The proof preserves their off-diagonal coherence and uses the existing forgetting meaning only for the newly measured record interval.

The supported single-piece condition is in the actual source row. Its allowed `zoneEnd ≤ eBase + eWin*wExp` geometry is preserved exactly. The theorem does not prove full Shor success and does not claim exact ideal modular arithmetic for finite cosets: it proves the exact source-authored finite-register addition using the existing runway evaluator. The parent owns ordinary integration and the outer-loop approximation/success chain.

The temporary combined/prototype Lean files used to diagnose writer arithmetic and source guard projection have been removed. All check logs are retained. The focused `HoareSourceLayoutValue` owner has also passed the parent’s ordinary build (four gates, 3716 jobs) and is already being reused by the preparation source decoder.

## Actual top phase-table requirement decoder

`HoareTopPhaseRequires.lean` now projects the constructive packed-word clause
from the actual `ResourceProof.geTopReq.requires`, then applies the maintained
`HoarePhaseTableSource.word_eq_of_source_equality`. Its public theorem
`phase_table_of_requires` requires only the six scalar parameter bindings,
source/runtime array agreement, and the actual top precondition. Every block,
word bit, and low-mask index is bounded by that parsed clause. It supplies the
numeric `phaseWordN` equality used by coherent unlookup, with no free parity or
output hypothesis. The result uses the expanded arithmetic index equal by
definition to `tripOff + lo`, avoiding an import of a channel module solely for
that abbreviation.

The evaluator fuel is arbitrary `F + 5`; the proof invokes the existing
phase-word evaluator with residual fuel `F + 1`. There is no table-size bound
or fixed-fuel recursion assumption. Direct Lean validation accepted both clean
gates with exit 0 and no warnings (`top-phase-requires-direct1.log`). Ordinary
integration remains the parent build's responsibility.

## Arbitrary-vector terminal event transport

`HoareExponentEventTransport.lean` closes a proof-interface mismatch: the
arithmetic/IQFT error bridge returns an arbitrary vector and a retained normalized
record mixture, while the original `HoareExponentReadout` theorem required an
explicit finite `superOf` family. The new owner proves the stronger density-entry
support statement, then derives the arbitrary-vector specialization. It reuses
`expand_outerOf`, the existing off-diagonal `emLoop_bandReadsProb_pair`, the
existing record-flip action, and the existing disjoint-record Born-frame theorem.
It does not define another measurement semantics or assume an output distribution.

The public `parsed_body_density_event_transport` and
`parsed_body_pure_event_transport` bind the actual parsed `gExpAllMeasure` body.
`parsed_terminal_event_transport` composes it with the actual parsed `readout`
body and its already-proved event frame. Each theorem reads the source's exact
nonzero `EHGoodPair` event through `HoareReadoutEvent`, including the actual saved
record offset. Its right-hand side is the selected Born sum on the input exponent
band. All prior arithmetic records remain a normalized `mix` at the input and are
marginalized only because their wires are disjoint from the readout bands.

The hypotheses explicitly require clean terminal copy and measurement bands.
For a pure vector this means each nonzero computational-basis coefficient has
zero bits on those bands; the event-error bound alone does not imply that support
fact. The parent is deriving this concrete support from actual arithmetic and
IQFT preservation. The equalities require neither unit normalization nor a
nonzero input vector, so they do not introduce a false constant-probability claim
for arbitrary amplitudes. With no earlier records, the same theorem specializes
to the pure or supported density input directly.

Direct Lean validation passed all six clean gates with exit 0 and no warnings
(`exponent-event-transport-direct3.log`). The first two checks identified only
missing namespace imports; they are preserved in logs. Ordinary integration and
the complete top-level Shor success theorem remain separate pending work.

## Cleanup source interface and shared record support

`HoareFinalCleanupRequires` now pins the exact top `ensures` writer, evaluates its
four bands, and identifies its existing assertion meaning with cell support.
`geometry_of_requires` reads the actual top row to obtain the supported one-piece
register lengths, ordered scratch/exponent/copy/control regions, and capacity for
both terminal measurement destinations. `ensures_of_cleanup` combines the reset
and scratch-frame results supplied by the maintained suffix theorem. These eight
initial gates passed direct Lean (`final-cleanup-requires-direct3.log`); the
concrete input-support adapter is being added separately.

The generic `mix_preserves_cells` theorem was incorrectly owned by the GE
zero-table counterexample module even though it is independent of that example.
It and its two private helper proofs were moved verbatim to
`QParamSpec/Hoare/MeasuredUncompute.lean`, reusing `UnitaryFrame.frame_embedU`.
`ZeroTableProgram` now exports the shared theorem under the former namespace,
so existing callers retain their API without a duplicate proof. The shared
owner passed all eight direct clean gates after extraction
(`measured-uncompute-shared-mix-direct.log`). No success proof imports a
counterexample module to obtain this generic support fact.

The cleanup input adapter `suffix_input_pure_cells` also passed its direct clean
gate (`final-cleanup-requires-direct4.log`, nine gates total). It consumes the
parent's general physical-spectator coefficient support, proves the exact
terminal clean-cell list through the existing basis-pair expansion and
`satCells_outerOf`, and imposes no normalized-state premise. The final
`suffix_input_mixed_cells` wrapper is now written using the shared record support
theorem: every old record lies strictly after control and strictly before the
terminal measurement base. This explicitly keeps the prior record mixture
instead of claiming that a mixed state satisfies an unrelated pure precondition.
Its direct validation awaits the refreshed shared helper import.

The complete cleanup owner subsequently passed all ten direct clean gates with
no warnings (`final-cleanup-requires-direct5.log`), including both pure and mixed
input adapters. The old `ZeroTableProgram` compatibility export also passed its
full eighteen-gate direct check (`zero-table-shared-mix-direct.log`); its unrelated
pre-existing tactic warnings remain. The parent ordinary build accepted the
arbitrary-vector event transport and concrete arithmetic/IQFT support together
(3896 jobs), so that support boundary is now integrated rather than assumed.

## Outer source recurrence repair

The remaining `gModExpIdealLoaded` row incorrectly restricted the exponent to
zero and omitted the arithmetic output. Its actual body is already proved for
coherent exponents through the maintained two-pass action. The row now gives
every exponent and both input data words their own coherent family indices,
preserves all correlated spectator slices, requires fresh record storage, and
states the exact packed finite-register state recurrence. It explicitly retains
the supported one-piece geometry and constructive truth/phase table guards.
Only newly measured records are omitted from the output writer. No finite-coset
operation is claimed to equal ideal modular multiplication exactly.

`geModStep` reuses `geMulP` and `geMulW`; `geModState` supplies its prior state in
one recursive argument, avoiding exponential repeated evaluation. The new
definitions are appended so existing definition entries remain in order. The
checked parser accepted the source and selected the changed row. Every gadget
body and the entire outer resource block were checked unchanged.

`HoareLoadedStateValue` directly proved the actual `gePassSum` application at
fuel `F+1`, actual `geMulP/geMulW` at `F+3`, the step body at `F+3`, and the
packed-state bound (six clean gates, `loaded-state-value-direct4.log`). The
general recurrence proof targets `F+2*r+4`; this bound is not claimed checked
until the new source definitions are reflected and its induction passes. A
fixed expression fuel 64 must not be presented as a universal recurrence
evaluation theorem. The parsed outer-row writer adapter remains outstanding.

The recurrence induction subsequently passed against fresh source reflection:
all twelve gates, including exact parser predecessor substitution, `state_value`
at `F+2*r+4`, and both packed-word projections, with no warnings
(`loaded-state-value-fresh3.log`). Its import was reduced to Resource.Bindings;
the arithmetic owner does not depend on Resource.Chain or Resource.Program.

The first ordinary refresh caught a validation mistake: the QParamSpec reader
accepts definitions appended after gadget/spec declarations, while the actual
QParam reader requires the header section. The new definitions were moved after
geMulW and before `program ge2021Ideal`, preserving their definition-table order.
The final smoke check explicitly invoked all four maintained read macros,
`prog_env`, `prog_def`, `qparmspec_defs`, and `qparmspec_def`, and passed with exit 0
(`loaded-state-both-readers.log`). Checking only the spec reader was insufficient
to establish that a `.prog` file remained a valid program target.

The maintained value owner itself subsequently passed all twelve direct gates
against the refreshed Resource.Bindings (`loaded-state-value-direct5.log`), with
no warnings. `F+2*r+4` is a proved sufficient budget, not a minimality claim.
The temporary reflection/source-reader `.lean` files were removed; the logs and
maintained lookup/evaluator theorems retain the evidence. The scalar-to-actual-
action proof is drafted separately in `HoareLoadedStateAction` and awaits the
coordinated import rebuild before it can be claimed checked.

The parent ordinary build accepted the value owner (3939 jobs, twelve gates).
`HoareLoadedStateAction` then directly passed both public gates, with no warnings
(`loaded-state-action-direct4.log`). The complete `modexp_fold_words` theorem
identifies the actual maintained multiplication-action fold with both scalar
state projections. It reuses `loaded_fold_values` and `modexp_fold_off`, covering
the entire `numWinMul*wMul` span on both registers. This matters when the last
source window extends past the significant bits: those padding bits must remain
zero for the following pass. No ideal-modular arithmetic hypothesis is used.

`HoareLoadedStateSource` directly passed the actual coherent-binder and
post-expression pins plus their evaluator (`loaded-state-source-direct1.log`,
two gates, no warnings). Its syntax selectors merely locate the two data
expressions in the actual parsed row. The two source values match the projections
in the action theorem, but this arithmetic-column result is deliberately not
called a full specTriple: evaluating the complete four-sum quantum writer and
discharging its universal assertion/call interface remains outstanding.

The shared `Hoare/FiniteFamilyWriter` now provides the four-index sum/vector
envelope, and the existing loaded-cell proof specializes it with its original
API intact. The parent aggregate accepted both (4074 jobs), eliminating the
duplicated finite-family induction. The helper uses the existing `Ket.toVec`,
`basisOf`, and finite-sum rules, without another assertion evaluator.

`HoareLoadedModExpWriters` subsequently passed 21 direct clean gates, exit 0 and
no warnings (`loaded-modexp-writers-direct10.log`). The parent ordinary build
also passed (4079 jobs, exit 0, `hoare-source-caller-writers-build.log`), including
all 21 owner gates and the `Audit.Hoare` aggregate. It evaluates the complete
actual coherent input column and every tensor endpoint at sufficient fuel
`F + 2*numMults + 5`, then proves the complete actual source output basis writer
equals the maintained arithmetic fold of the input writer. The statement covers
both arithmetic registers, high padding, exponent bits, and correlated spectator
slices. It also proves the full output ket omits every newly allocated record,
and uses the existing normalized-mixture forgetting theorem to obtain the exact
source postcondition from a channel equality.

That last channel equality is still an explicit premise of `post_of_channel`.
The standalone outer-row `specTriple` remains unassembled: decode the actual
gadget requires into the named `Layout` and child table premises, derive initial
workspace/control/record readiness, and instantiate the existing actual parsed
outer channel on this coherent family. The current writer/action/forgetting
endpoints are checked ingredients for that assembly, not a replacement channel
or a claim that every standalone row has been registered.
