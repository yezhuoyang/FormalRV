# Fresh measurement contract repair and discharge

Status: complete validated checkpoint. The repaired measurement rows and both
consolidated endpoints pass all 4,427 aggregate jobs, exit 0, in
`measurement-final-aggregate-2.log`. The full three-paper objective remains open.
The previous 4,425-job checkpoint predates these source changes.

## Defect in the source specification

The canonical CainXu `cxExpMeasure` and GE2021 `gExpAllMeasure` rows required a
basis exponent and zero copy target, but omitted the initial physical record
state. The existing lowering toggles the record with `X` and then measures it
to control the copy/reset operation. A dirty record therefore changes the
operation. With one exponent bit at wire 0, copy wire 1, record wire 2, and
input bits `(false,false,true)`, the source guard and former assumes hold,
but the actual cell flips the exponent to true. This is a translation/spec
defect, not evidence of a bug in the paper's algorithm.

Both canonical source rows now explicitly require `cb + numMults*wExp ≤ dim`
and assume zero on `q[cb,cb+numMults*wExp)`. This names physical slots because
the gadget's lowering already uses a physical `cb`. Outcome readers retain
record base zero. The output columns, probability one, circuit bodies, grammar,
and resource formulas are unchanged. GE's canonical file and requested draft
inherit the same repair through `GE2021.shared.prog`.

Naming hazard retained for source compatibility: the gadget parameter `recBase`
names the quantum copy target, while `cb` names the physical measurement records.
`Ctx.recBase` is a third quantity: the offset added by a classical-band reader.
The new `recordBand`/`emRecordBand` names explicitly mean the physical `cb` band;
the existing `recBand`/`emRecBand` still mean the copy target. Conflating these
three roles was precisely the missing premise in the old row.

## Proof path

- `Basis.MeasBasis.specTriple_of_expMeasure` keeps its existing proof and
  signature apart from the corrected assumed writer shape. The leading zero
  writer acts identically on its existing all-zero prepared background; the
  established `basisOf_ketConst_of_agrees` lemma proves that bridge.
- `Hoare.ExpMeasureContract.emLoop_word_contract` instantiates the existing
  coherent `emLoop_support` and `emFold_bands`. It proves exponent cleanup,
  the copied word, and the actual record word on arbitrary supported matrices.
- `wordBandCells_probability` uses the existing Born projector and normalized
  output trace. There is no separately postulated measurement probability.
- `GidneyEkera2021.HoareExpMeasureDischarge` decodes the actual parsed requires,
  converts the parsed assumes/ensures to cells, and proves universal support
  and the full `SemanticAt` row. The dirty-record regression uses the actual
  cell's existing channel theorem.
- `CainXu2026.HoareExpMeasureTransport.proved_rows` transports the shared
  implementation to the identical CainXu row. The new CainXu top endpoint
  supplies this proved family, leaving coherent modular exponentiation as
  its sole circuit-correctness premise.
- GE2021's canonical modular endpoint supplies the measurement family,
  `HoarePreparationChain.preparation_rows_from_top`, and
  `SemanticProof.gIdealIQFT_correct_of_requires` through the shared
  `preparedAt_of_specTriple` adapter. Both preparation and IQFT admission come
  from the parsed top guard. `iqft_call_lower` derives the actual IQFT command;
  neither its lowering nor correctness is an endpoint premise. The generic
  conditional composition core is unchanged and still consumes all four row groups.
- Existing source-row consumers now derive fresh record fit from the top
  geometry. No fresh-record premise is hidden at the caller boundary.

Endpoint consolidation: CainXu's intermediate
`parsed_program_semantic_with_preparation_iqft_proved` is replaced by
`parsed_program_semantic_with_only_modexp_assumed`. GE2021's canonical wrapper
`canonical_program_semantic_row_from_contracts_measured` is replaced by
`canonical_program_semantic_row_with_only_modexp_assumed`. The interim
`canonical_program_semantic_row_with_measurement_proved` is also retired. A repository-wide
Lean search found no outside callers of the retired wrappers. The conditional
cores (`parsed_program_semantic_from_contracts` and
`parsed_program_from_contracts_measured`) remain available. This avoids keeping
one extra theorem wrapper for every stage of the implementation discharge.

Scope of the paper adapters: their existing `RowCtx` pins the physical record
base passed by the actual program call and sets the classical reader offset
to zero. The proofs are universal over supported states and admitted binders
at that call context. The shared loop theorem supports arbitrary disjoint
record placement, including base zero; this continuation does not introduce
a separate parameter-context API for arbitrary stand-alone gadget calls.

Next CainXu implementation boundary: `cxModExp` iterates `cxMultiplication`,
then `cxMultiplyAdd`, `cxLaAt`, and `cxLaRunwayAt`. The latter has the same
coherent lookup/unlookup structure as GE2021 but substitutes `qclaRunwayAddC`
for its ripple runway adder. The existing `Semantic/ChainRunway.lean` proof
already chains the QCLA piece/in-place/compute rows through the cell Hoare
rules. The remaining work is to integrate that substitution with GE2021's
coherent loaded lookup/loop proofs, including the extra `anzBase` scratch band
and all phase/record support, and author/bind the missing intermediate source
contracts. A basis arithmetic equality alone does not discharge `cxModExp`'s
arbitrary-amplitude row.

GE's final work-register `readout` is still justified by its existing locality
and well-formedness proof in the program chain. Its separate source row in
`GE2021.shared.prog` (near `spec readout`) names the classical record in both
ensures and outcomes, but still lacks an explicit fresh-record input and record
fit bound. The earlier fix there only separated the selected quantum band from
the record band. A future universal-row discharge must repair that interface
before reusing the existing `BasisReadout` semantics; the old prepared-state
proof does not itself admit arbitrary dirty spectator records. This is an open
source-contract obligation, not supplied by the new exponent-measurement theorem.
Do not report either stronger program endpoint as complete recursive contract coverage.

No `.qppm`, `.sysprog`, compiler artifacts, basic semantics, custom axioms,
`sorry`, or native evaluation were introduced by this continuation.

## Validation log

Build-design finding: two assertion/guard edits refresh a broad collection of
source-bound semantic and resource modules. Repeated whole-file parsing and
coarse module dependencies make small contract repairs expensive to validate.
Future build work should track included source content and extracted gadget/spec
dependencies explicitly. Until then, `scripts/build/build_hoare.py` remains necessary;
reusing old source-binding objects would give a misleading green build.

Concrete import-design finding: `HoareExpMeasureRow` combines parsed field pins,
context/band decoding, prepared-input admission, and whole-program terminal
probability transport. Its import of `HoareContractChain` consequently makes a
local measurement discharge wait on the larger algorithm proof tree. The source
bindings already have a lighter owner, `Resource/Bindings.lean`. A later split
should separate the local spec interface from the terminal consumer and give
stand-alone physical-record parameters their own thin context adapter. It must
preserve a single shared loop proof and retain the existing source-binding gates.

A second concrete boundary is `Basis/MeasBasis.lean`: the stable cell/fold
semantics and the syntax-specific `specTriple_of_expMeasure` adapter share one
module. Updating the latter's assumed writer consequently invalidates clients
that only need the unchanged measurement semantics. Separating those owners
would reduce this repair's rebuild cost without inventing another semantics.

Another cross-paper dependency is `CainXu2026/HoareTerminalClean.lean`: it imports
the entire `GidneyEkera2021/HoareContractChainMeasured.lean` endpoint module just
for `pure_cells_of_coefficients`. That generic support lemma duplicates a private
lemma in `HoareFinalCleanupRequires`. Moving the existing proof to one shared
support owner would remove the duplication and keep GE endpoint changes from
rebuilding CainXu terminal correctness. This dependency is recorded, not yet refactored.

The GE generic conditional endpoint also still carries unused `hTT` and `hTB`
array-environment pins (reported by the Lean linter). Its supplied modexp row
already certifies the actual lowered command, so these pins do no work in this
consumer. They are review overhead to remove in a coordinated interface cleanup;
the remaining modexp correctness premise must still be retained until discharged.

- `measurement-contract-check-1.log`: failed on two implicit pair projections
  and a missing import for the existing band-projector idempotence lemma.
- `measurement-contract-check-2.log`: dependency temporarily unavailable while
  the source-refresh build was rebuilding it; not a proof validation result.
- `measurement-contract-check-3.log`: passed, exit 0; both shared theorems
  accepted with only standard Lean axioms.
- `measurement-fresh-source-1.log`: exited 1 with the first discharge attempt's
  errors (a final complex/natural numeral cast, an already-closed tactic goal,
  and concrete context normalization); those have since been corrected.
- `measurement-discharge-check-1.log`: the semantic row, universal block,
  actual-call certificate, and dirty-record regression all pass their gates;
  only the concrete guard witness still failed context-lookup normalization.
- `measurement-discharge-check-2.log`: passed, exit 0, including every clean-proof
  gate, source-call dependency gate, regression, and guard-admission witness.

- `measurement-final-aggregate-1.log`: passed, exit 0, all 4,427 jobs. Both parsed
  measurement contracts, their actual calls, the stronger CainXu endpoint, and
  GE's measurement-supplied endpoint pass every clean-proof and dependency gate.
- `ge-proved-row-endpoint-check-1.log`: passed, exit 0. GE's consolidated endpoint
  supplies preparation, IQFT and measurement and derives IQFT lowering. Its
  contract-use gate consumes one remaining correctness premise; its dependency
  gate cites all ten required constants and avoids all three forbidden top proofs.
  The generic core retains its four-contract-use and twelve-forbidden-dependency gates.
- `measurement-final-aggregate-2.log`: passed, exit 0, all 4,427 jobs after the GE
  endpoint consolidation, including all affected CainXu dependents and both final
  one-contract-use gates. No source bytes changed after the source-refresh repair.

Checked source SHA-256 hashes:

- CainXu `CainXu2026.prog`:
  `89068D8E0ABF8B15AEAE430AC69A73CA380C4D5005EC3042E6AF14A1F4D1B02F`.
- GE `GE2021.shared.prog` (included by canonical and draft):
  `33C319CB8555842EB91015486A9BE20C1C117B1DBB63A19C45B1194771AFE29F`.
- G25 `Gidney2025.prog`, unchanged in this continuation:
  `5B01933B5370298B9B4C2071FBD1A980DD1F0B0D0A3C9614095C63479E77F4C3`.

The canonical GE wrapper and draft hashes are also recorded in
`FullChainValidation.json`. Source hashes were rechecked after the final aggregate.

This closes two actual source measurement contract families at their program
contexts. It does not close full recursive source-spec coverage or the remaining
modular-exponentiation premise. Existing preparation and IQFT proofs are reused,
not counted as new gadget implementations in this continuation.
