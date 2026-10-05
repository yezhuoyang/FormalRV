# General lookup and recursive contracts

Scope: the canonical Audit `.prog` files and their parsed, gadget-bound QParamSpec
rows. The outstanding request is Gidney2025's outcome implementation, the general
lookup source row, and complete recursive contracts. This continuation does not
claim those three goals complete.

## General lookup implementation

`CainXu2026.HoareRunwayFamily.parsed_coherent_channel` composes every actual QCLA
piece using `Triple.range` and the existing `HoarePieceAddCoh` implementation.
It supplies the existing parsed runway `Block` and an exact channel on arbitrary
finite coherent families. Its loop invariant retains all QCLA scratch; each
piece modifies only its own accumulator in the contiguous accumulator band.
The addends occupy the separate padded band. The helper `fold_piece_bits` states
each processed piece's independent modular sum, with unprocessed pieces retained.

`HoareRunwayRecords.parsed_channel_with_records` transports that same channel
through the preceding QROM records using the shared `family_channel_mix` theorem.
It proves commutation with each old record flip; it does not erase record/data
correlations by assumption.

`HoareLookupGeneralLowering.parsed_call_lowering` binds all 15 explicit source
arguments of `cxLaRunwayAt` to its actual QROM, QCLA and deferred-unlookup commands.
Its target bounds and injectivity reuse the GE segmented-layout lemmas.

`HoareLookupGeneral.parsed_channel` composes those three implementations. It
preserves every off-diagonal amplitude and retains the normalized mixture of all
QROM, lookup-release and power-product-release records. There is no assumed
callee-correctness argument. It covers multiple pieces and partial lookup words,
under the stated workspace, source QCLA guard and phase-table hypotheses.

**The complete general `spec cxLaRunwayAt` row remains open.** In particular,
the circuit's `outputAction` still needs identification with the authored packed
`runwayLookupAdd` expression, and the source input/output writer and guard
interpretations must be assembled with record forgetting. A checked coherent
channel is not counted as a discharged source row. The existing canonical CainXu
program endpoint uses the authored single-piece regime and remains separate.

## Three new recursive source rows

The only `.prog` changed by this continuation is `CainXu2026/CainXu2026.prog`.
The circuit bodies and language are unchanged. Three missing rows were placed
beside their corresponding gadgets:

| Gadget | Source contract | Implementation interface |
|---|---|---|
| `powerProduct` | Address and clean product input; every bounded output-bit binder | `HoareLeafContracts.powerProduct_parsed`: `PreparedAt` under every source binder |
| `maskedPhaseFlips` | Existing bounded product words and table-dependent phase sign | `HoareLeafContracts.maskedPhaseFlips_parsed`: `PreparedAt` under every source binder |
| `powerProductRelease` | Computed product tree and fresh physical records; clean released tree | `HoarePowerProductRelease.parsed_block`: universal guarded `Block` |

The first two reuse the existing GE/Gidney2025 state proofs via checked source
definition and assertion congruence. Their prepared-input limitation is explicit
in the public Hoare interface. They are not counted as universal contracts on
arbitrary density matrices or as a proof of an enclosing coherent caller.
The phase-correction endpoint elaborates all five literal source arguments;
it does not simulate a call with an empty actual-argument list.

There is a further specification limitation: a phase sign on one fixed basis
word is a global phase, invisible to the density-matrix assertion. This inherited
basis row therefore does not certify the relative phases of `maskedPhaseFlips`
on a superposition. A coherent amplitude-binder row and its writer bridge are
still needed for recursive contract composition. The existing coherent unlookup
proof supplies the real phase-sensitive channel; the new basis-row adapter must
not be substituted for it or reported as closing that coherent obligation.

The release row reuses the repaired Gidney2025 universal release proof, including
the zero-width case, arbitrary spectators, every address binder and physical
record initialization. Its `assumes` names the fresh record band and its guard
bounds that band by `dim`. The old GE release row is not used as the source model
for this repair.

`QParamSpec/Hoare/DefinitionTransport.lean` supplies the missing universal `Block`
transport. It uses the existing assertion interpreter and `DefAgreeOn`, checks
closure of reachable definition names and equality of source binder/assertion
fields, and requires guard equivalence in every binder context. It does not
upgrade a prepared-state proof to a universal theorem.

## Recursive inventory

`lake env lean --run scripts/surveys/SurveyPaperContracts.lean` passed, exit 0, and wrote
`RecursiveContractCoverage.json` using the checked program and spec parsers.
Included sources and recursive call reachability are handled by that script.

| Program | Reachable gadgets | Missing source specs |
|---|---:|---:|
| GE2021 | 33 | 0 |
| CainXu2026 | 50 | 25 |
| Gidney2025 | 50 | 23 |

CainXu previously had 28 missing source rows. The reduction by three measures
source coverage; it is not a count of universal implementation proofs. Complete
recursive coverage and discharge remain open for all three requested audits.

## Gidney2025 boundary

Gidney2025's full outcome implementation is still open and unchanged in this
continuation. The existing conditional prime chain does not supply `gOnePrime`,
the coherent tail, the Fourier measurement implementation, or the table-to-dlog
success argument. The actual source still reads Z-basis dlog-reset records in
the final vent instead of saved lookup-release masks, and uses the prime-zero
phase cube instead of the contributions from all passes. Its intermediate rows
also need to represent pending phases and correlated records faithfully.

These are findings about this repository's `.prog` translation. No theorem here
establishes a bug in the author's algorithm. The local reference implementation
accumulates `loop1_vent` across passes and later resolves those contributions.
Changing only the final record-read address would leave both the table selection
and the coherent intermediate contracts unjustified.

## Validation and implementation notes

Successful targeted checks before the final source refresh:

- `runway-family-check-2.log`: direct Lean check, exit 0, before the final
  arithmetic helper was added.
- `runway-records-leaf-build-2.log`: 3,898 jobs, exit 0. The leaf proofs were then
  exposed through `PreparedAt`, and phase correction given all actual arguments.
- `lookup-general-lowering-build-2.log`: 3,956 jobs, exit 0.
- `cx-release-build-2.log`: 3,875 jobs, exit 0, including universal transport.

The initial general-channel checks failed on local abbreviation normalization,
sparse-word refolding and explicit bounds for unlookup targets. These were proof
elaboration failures, not accepted proof endpoints. Their logs are retained as
`lookup-general-channel-check-1.log` and `lookup-general-channel-check-2.log`.
The next aggregate checks the corrected code and the final leaf interfaces.

The source refresh via
`python scripts/build/build_hoare.py --source-directory FormalRV/Audit/CainXu2026`
invalidated 25 source-reader traces before rebuilding `FormalRV.Audit.Hoare`,
so the three added `.prog` rows cannot be hidden behind stale parsed bindings.
The first build, `lookup-recursive-fresh-aggregate-1.log`, failed on the new
piece invariant's over-broad unfolding and an obsolete `dsimp` in the final leaf
interface. The corrected invariant's direct check 3 then exposed a dependent
`Decidable` rewrite, fixed using simplification. These failed attempts are not
counted as successful checks.

The follow-up `lake --no-cache build FormalRV.Audit.Hoare` passed, exit 0,
**4,462 jobs**, in `lookup-recursive-final-aggregate-2.log`. It includes the final
piece invariant, both prepared-input adapters, universal release transport and
the complete general lookup channel. Their clean-proof and dependency gates all
passed. The root aggregate includes the existing GE and CainXu final semantic
endpoints as well as the maintained Gidney2025 conditional chain.

The canonical CainXu source SHA-256 is
`9257BDF3103F489FA0D64CF4E78586CBDDBC3A478F7D83440BB18081B10ABE67`.
The other four canonical/shared/draft `.prog` hashes match the preceding validated
checkpoint. The final hashes and conservative closure counts are recorded in
`FullChainValidation.json`.

No `.qppm`, compiler output, new quantum semantics, custom axiom or admitted
theorem is part of the change. Existing GE and CainXu final endpoints remain in
the aggregate. No unrelated shared-checkout changes were reverted or staged.
