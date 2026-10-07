# Certificates for actual OCaml compiler output

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These examples bind actual compiler source, target AST, and emitted text before checking their relationship. [ArtifactGapQuantum](ArtifactGapQuantum.lean), for example, checks a parameter-dependent branch with unused slots for every natural parameter. Generated AST definitions are proof inputs, not proofs by themselves.

## Current evidence boundary

The earlier checkpoint below names proof files that are no longer present: `ExecutionExpansionControls.lean`, `QuantumCompilationControls.lean`. Those claims do not provide a current certificate.

Current local source: [ActualGuardComposition.lean](ActualGuardComposition.lean), [AffineLoopRecords.lean](AffineLoopRecords.lean), [AffineLoopRecordsFixture.lean](AffineLoopRecordsFixture.lean), [AllFixtures.lean](AllFixtures.lean), [AllocationBoundsPlanFixture.lean](AllocationBoundsPlanFixture.lean), [ArtifactCallConstruction.lean](ArtifactCallConstruction.lean), [ArtifactControlRead.lean](ArtifactControlRead.lean), [ArtifactControls.lean](ArtifactControls.lean), [ArtifactFixtures.lean](ArtifactFixtures.lean), [ArtifactGapQuantum.lean](ArtifactGapQuantum.lean). See [the directory](./) for the remaining modules. File presence is an inventory check, not a fresh proof build.

## Check a current certificate

From the repository root:

```sh
lake build FormalRV.Examples.CompilerExport.ArtifactGapQuantum
```

This checks the selected component; it is not a whole-paper theorem.

<details>
<summary>Earlier design notes and hand calculations</summary>

These checkpoint notes include retired modules and superseded status claims.
Use the current source inventory and checks above for present evidence.

The seventh raw artifact pair is `checked_general_code.qppm`: it declares the non-CSS
five-qubit code, measures its logical Z and conditionally applies logical X. Its proof chain is:

| Module | Checked obligation |
| --- | --- |
| `GeneralCodeControls` | Exact independent raw reads, source/target association, signed declarations, rank/sign evidence, translation checks and declaration mutations (21 gates). |
| `GeneralCodeEncoding` | Signed encoder Gram matrix, actual parent checks, all logical X/Y/Z actions, canonical source numbering, and a phase-dropping counterexample (11 gates). |
| `GeneralCodeCompleteness` | Encoder generation from the declared checks, full stabilizer projector, exact codespace range and reconstruction of every supported operator (five gates). |
| `GeneralCodeQuantum` | Actual whole-target execution and raw-file quantum correctness for every logical input: decoded branches, source records and every record-event weight agree (four gates). |

The generic `ExactMatrixEncoder` and `ExactMatrixCompleteness` modules each have five clean
theorem gates. They check finite Gaussian-integer equations before deriving the complex laws;
the example assumes no encoder/channel equality. The complete-file theorem reuses the shared
matrix transport in `EncodedExecution`. This is a concrete M1 increment, not a general
certificate producer or a non-CSS magic-delivery theorem. All statements use the existing
ideal QEC semantics; see the finite completion plan in `Compile/COMPLETION_PLAN.md`.

`GeneralCodeBlockReceipt` applies the common `CertifiedCodeBlock.fromSeeds` producer to the
same declared code (four gates). Swapping logical X/Z keeps the stabilizer declaration valid
but fails canonical logical-action checking. `GeneralCodeBlockControls` then proves its port
laws, full codespace and dimension for every block count, actual ambient layout transport for
every virtual-wire permutation, and branch weights for arbitrary entangled inputs (five gates).
The proof composes checked blocks instead of checking an exponentially larger global matrix.
`ReachableMergeControls` adds four generic controls: contradictory signs on redundant identity
checks give a -I dependency and a zero branch, including the extracted implementation; explicit
plus preparation makes the negative bare-check outcome zero.

`CodeRankSearchControls` removes supplied rank data (six gates). `LogicalEncoderSearchControls`
checks automatic signed-logical and five-qubit encoders, including a proof that plain projected
seeds cannot express a valid negative logical X. `LayoutSearchControls` checks moved, aliased
and empty layouts through the universal permutation-search coverage theorem. The searches are
finite reference implementations; `LogicalEncoderComplete.generate_iff` proves universal
signed-encoder search coverage from structural checks, signed consistency and actual rank/count.
`LogicalEncoderCoverageControls` exercises declaration-derived nonzero-seed/isometry existence,
every logical axis, and a negative stabilizer with an imaginary logical-X amplitude. It covers
zero-qubit declarations and the existing mixed-Pauli sign contradiction. An underfilled encoder
passes the Gram check but fails the full-projector check. The twenty controls also apply the
universal generation theorem to the signed complex-amplitude, five-qubit, redundant-check and
empty declarations, and its converse to reject inconsistent signs and a wrong logical count.
They require no supplied encoder or evaluated search to establish those generation results.

`MergedDeclarationControls` checks the actual parsed five-qubit measurement prefix and the
combined descriptor/rank/sign/execution theorem, plus the dependent-identity and independent
rank cases. `CheckedMergedDeclaration.Evidence.placed_logical_count` connects the printed
distinct-parent sum(n)/sum(k) formula to checked rank and placement receipts. General
guarded/injection compilation and all-parameter acceptance retain their original milestones.
The precise exit criteria remain in the completion plan.

`DynamicPreparationControls` starts M2 with an automatically generated cursor certificate for
the actual guarded-overwrite AST. It computes both final active ports and the shared reservation
boundary, then covers nested guards followed by unconditional preparation. Negative controls
reject continuations that assume only one guard outcome, stale/missing selectors, wrong delivery
bands/species, erased bodies and extra target instructions. Quantum leaf laws remain separate
premises of `DynamicPreparationSimulation.certified_correct`; this is not full M2 completion.

The next M2 controls use the generated runtime tracker (`DynamicReplayControls`), including
nondefault source destinations/latest writers and a CCZ allocation after a skipped overwrite.
`DynamicFileStructureControls` checks the actual complete guarded file plus bounds, alias,
header and overlapping-band mutations. `EncodedActiveResetControls` proves a counterexample to
unrestricted off-code reset naturality. `GeneratedObservationControls` applies uniform generated
initial/output certificates to arbitrary matrices and checks logical-bit selection, empty active
subsystems and noncontiguous joint CCZ delivery. Structural acceptance is distinct from the still
unfinished automatic complete-file quantum certificate.

`AllFixtures.lean` is generated by `compiler/test/lean_export_tests.ml`. Each namespace contains
the actual source AST, the actual `Rules1.compile` target AST, and its exact rendered QEC text.
`ParsedMemory`, `ParsedMeasurement`, and `ParsedLoop` additionally record the original bytes
read from `compiler/examples/memory.qppm`, `checked_measurement.qppm`, and
`checked_loop.qppm`, together with the AST returned by `Qppm_parse.parse_file`. Other source
fixtures use the public AST API, including ordinary `Meas`, which the text parser represents
using `MeasP` instead.

The current aggregate contains 28 original compiler outputs and 34 target mutations. All 134
`#verify_clean` declarations passed Lean's kernel check with only standard Lean axioms. These
include the concrete adaptive and sequential quantum/record
theorems and the acceptance and rejection checks described below; they do not turn the remaining
boundaries into proved claims.
`ExecutionExpansionControls.lean` adds 40 passing kernel checks, and
`QuantumCompilationControls.lean` adds 23 passing public quantum-certificate checks and theorem
instances. The latter includes a complete quantum/record theorem for the actual nested-call
export, obtained from a checker-produced receipt.

The fixtures retain symbolic indices, gadget declarations, loops, and calls. Local certificates
inspect fragments of those exported programs; they do not replace the stored target with a
reconstructed compilation rule. Mutations edit the actual compiled target after compilation.

| Check | Scope |
|---|---|
| Source and target definitions | Lean elaborates the full exported ASTs, including magic preparation, symbolic rotation, and loops/calls. |
| Local measurement certificates | Check preparation, allocation, target/source correspondence, dependent code declarations, parent extraction, decode bands, and split operands at the explicit environment. |
| Outcome selector certificates | Distinguish the last decoded pair from an earlier pair. |
| Freshness certificates | Check the second measurement against the first measurement's occupied bands; consistent reuse of every band is rejected. |
| Complete syntax traversal | Checks reachable statements, source-record bindings, prepared ports, and fresh bands for supported programs. Retained loops and gadget calls are checked at explicit parameter values with loop and call budgets that fail closed. |
| Adaptive quantum and record theorems | For `JointZZ`, `OrdinaryMeas`, and parsed example 04, instantiate `checked_adaptive_correct` and `checked_adaptive_record` on the exported source and target themselves. Each public outcome branch agrees under the actual protocol's operator/codespace validity premise. |
| Sequential quantum and record theorems | `TwoAdaptiveUnits` slices its actual source/target spines into two complete measurement/frame units, overwriting source C0. The checker verifies exact instruction coverage and global band freshness. Concrete theorem instances prove equality for every outcome trace, either from local validity along execution or from an initial code state and static operator laws. |
| Independent execution controls | `ExecutionExpansionControls.lean` adds 40 kernel checks for source and target expansion, logical addresses, nested-loop order, source C/M provenance, and exact action matching. The source expansion is proved equal to `Instrument.eval` for arbitrary leaf semantics; the matcher carries a complete syntactic execution derivation. |
| Public quantum compilation certificates | `QuantumCompilationControls.lean` combines the full-file checker, independent execution matching, and concrete addressed signed-Pauli checks. It accepts retained/nested calls and loops, source-record overwrites, and the Steane/LP2 multi-block exports. Its nested-call theorem compares every output branch and source C/M record from an arbitrary initial density matrix in the declared global codespaces, without assumed matrix laws or source/target channel equality. |

The target-change control preserves every local target cross reference while changing the
requested observable. Its local shape remains valid, but source correspondence is rejected.
Other controls remove or misdirect `|+>` preparation, alter split metadata, overlap ancillas,
change a magic port, remove encoded-Y preparation, or remove a loop/call. A changed program is
not called rejected merely because a checker does not support its original form. The direct-loop
certificates use `n=2` and `n=3`; they retain the parametric AST and check these particular values.
Separate controls reject an absent `n`, a zero checking budget, and reuse of bands across trips.
`DescendingLoop` checks the actual compiler's nested ascending-ordinal/singleton-binding
representation. Mutations reverse the descending execution order or double a singleton trip;
both are refused. Quantum controls also cover zero trips and the budget for both wrappers.
`ParameterBranch` checks both outcomes of the actual compiler's complementary zero/one-trip
wrappers. Constant-folded true/false arms are also accepted. Doubled guards, both arms running,
and swapped arm bodies are refused at both tested parameter values.
The historical memory example supplies its unused declared `n=0` explicitly.
`LP2SameBlock` measures two logical qubits in one encoded block, checking distinct-parent
accounting and the logical-index mapping. `CCZPort` uses the third port of a three-block CCZ
delivery. These complement the Surface-code, T-port, and encoded-Y cases.
`SteaneTwoBlockY` measures Y and Z across two Steane blocks. `LP2ThreeLogicalProduct` measures
X, Y, and Z on three logical qubits in two LP2 blocks. Their address controls consistently
change a block, logical index, or family throughout a protocol; internal consistency cannot
substitute for agreement with the independently evaluated source factors.

Call certificates cover a call inside a parametric loop, separate C/M source records, and two
calls whose outputs overwrite one source record. Mutations change a numeric argument, data
base, family identifier, arity, or callee table, or reuse resource bases across calls. A zero
call budget also refuses. `MaterializedReverseCall` gives the forward and explicitly declared
reverse gadgets different measurement counts and destinations, verifying exact declaration
lookup. It tests dispatch and resource accounting; it does not prove that an arbitrary supplied
reverse gadget implements an inverse.
`NestedLoopCall` retains two symbolic loop binders and a gadget call, then checks the four
instantiated trips at `n=m=2`. Independent controls track each trip's data address and newest
decoded pair. Reusing call bases preserves the data-address trace but fails the record matcher.
A separate source witness demonstrates hidden `rv_database` capture and its explicit refusal.
The public quantum checks derive virtual-qubit indexing and the global parent inventory from
the exported code and data width. Changing an addressed operator, selector, or reused call base
is rejected. `nestedReceipt` comes from `CheckedExecution.check_sound`; declaration fields tie
its code and source body to the actual exported objects before `Certificate.correct` is applied.

Sequence controls substitute the earlier measurement's selector, consistently reuse all bands
of a second protocol, and omit or duplicate a complete segment. A locally valid second protocol
cannot conceal these global errors. The source and target definitions themselves remain intact;
segment boundaries are the supplied certificate data.

Complete compound adaptive T injections and symbolic synthesis are retained in export coverage
but are not accepted by the current complete traversal. Their local measurement certificates
do not establish complete-program correctness. Instantiated loop/call traversal does not infer
acceptance at unchecked parameter values or validate unused gadget declarations. The independent
execution matcher covers finite expansions of measurement/frame programs with loops and calls;
preparation and symbolic synthesis require their own quantum execution contracts.

The dynamic preparation controls now include a complete accepted raw-file instance:
`PreparationDecodedControls.actual_canonical_decoded_preparation_correct` checks the actual
`checked_repeated_preparation.qppm` and its compiled QEC text, then proves T preparation,
Y overwrite, and final measurement for every logical input. Its source interpretation fixes
wire numbering; its physical evidence fixes both emitted delivery bands, all spectator bits,
and the newest output port. Branch densities and every classical-record event weight agree.
The concrete evidence is supplied by `PreparationRebindControls` (17 gates),
`PreparationPhysicalControls` (six), `PreparationDeliveryControls` (six),
`PreparationCanonicalControls` (11), and `PreparationDecodedControls` (four).

`PreparationOutputControls` has 13 gates, including refusal of a stale final output observation.
`PreparationTraceControls` has 11 gates: a scaled encoder with a compensating observation can
pass an algebraic simulation while changing physical probabilities; the stronger certificate
refuses it. `KrausDiagramControls` has eight gates covering unequal physical/logical Kraus
counts and the necessity of restricting the equations to the encoded input subspace.
`CanonicalPreparationControls` pins the source's least-significant-bit wire convention.
`CanonicalDeliveryControls` includes actual Steane T and three-block LP2 CCZ encoders. These
component proofs do not yet supply a complete raw-file receipt for every encoded magic program.

The guarded preparation fixture `checked_guarded_preparation.qppm` is exported by the same
actual OCaml parser/compiler/printer pipeline. `GuardedQuantumModel`, `GuardedQuantumProducts`,
and `GuardedQuantumControls` supply 47 clean gates, including
`actual_guarded_quantum_correct`: a data measurement conditionally prepares Y, then T is
delivered to the next reserved band and measured. Every physical branch and newest source
record agrees with canonical source execution for arbitrary, possibly entangled, three-wire
input. Both skipped and taken paths reserve two bands. The example has a constant active
layout and exact checked port/spectator mappings; it does not yet provide a raw-reader receipt
or prove complete T/Tdg injection. `GuardedPreparationControls` separately checks differing
active ports at the same reservation boundary.

The sixth actual artifact pair, `checked_guarded_overwrite.qppm`, prepares T, measures it,
then conditionally overwrites the same source port with Y at a fresh physical block.
`GuardedOverwriteModel`, `GuardedOverwriteLocals`, `GuardedOverwriteControls`, and
`GuardedOverwriteRegression` have 40 clean gates. The physical input may be entangled; the
skipped branch observes the old block and the taken branch observes the new block. Both reserve
two blocks. A concrete density-matrix counterexample rejects a decoder chosen only from the
reservation count. Exact delivery layouts, initial encoding, code rank/signs and branch weights
are checked. `ArtifactGuardedRead` (seven gates) independently parses the actual files, including
the runtime guard. `GuardedOverwriteArtifact` (five gates) connects those reads to the canonical
quantum theorem `raw_guarded_overwrite_correct`. This remains a concrete accepted-instance
proof; a general guarded certificate producer and full T/Tdg quantum integration remain open.

`PreparationMassControls` proves total physical branch trace preservation for the repeated
preparation example; `PreparationPositivityControls` proves positive branches and record-event
probabilities in `[0,1]` for positive trace-one input. These strengthen the per-branch quantum
equalities rather than treating normalization as an implicit assumption.

This aggregate alone retains the parser/exporter association boundary. The separate
`ArtifactReadControls` and `DecodedArtifactControls` use a total independent reader and actual
raw files, with their current proof status recorded in the compiler checkpoint. Including
`sourceText` and `qecText` alone does not prove either parser or printer correct. These
certificates also do not prove noisy decoding, magic-factory fidelity, or fault tolerance. See
[the compiler proof report](../../Compile/README.md) for the quantum theorem and its assumptions.

The raw encoded-loop endpoint is published in `DecodedArtifactControls` with five checks,
including fixed canonical source numbering and arbitrary logical input. Its four original
negative cases are preserved in `DecodedArtifactMutationControls`, with eight checks including
exact mutated-parser equations. `EncodedArtifactControls` separately has ten checks for the
actual exported AST pair, its quantum theorem, invalid encoders, and changed artifact text.
`ArtifactCertification` provides reusable receipt-to-producer and Boolean acceptance proofs;
these avoid recomputing complete ground certifiers while retaining the original statements.

From the repository root, with OCaml/Dune and Lean/Lake available:

```sh
cd compiler
dune runtest
dune exec test/lean_export_tests.exe -- --aggregate-only ../FormalRV/Examples/CompilerExport
cd ..
lake build FormalRV.Examples.CompilerExport.AllFixtures
```

The generator writes only `AllFixtures.lean` and `manifest.tsv` in aggregate mode. The manifest
distinguishes original compiler output from mutations; it is not a table of proof results.
`dune runtest` checks exporter/refusal regressions in memory. The named Lean targets publish the
fresh generated definitions before checking their dependent controls and `#verify_clean` audits.

`ConstructedLoopExit` applies the constructed loop-exit theorem to the actual `LoopGap` body
for every parameter and source fuel. It checks the enclosing allocation position and the
compiler's uncertainty-barrier rule for loop preparations: unrelated constant source slots
remain readable, overwritten slots are refused, and a later definite preparation restores a
binding. Additional controls cover static emptiness, folded offsets, symbolic source slots
and skipped preparation writes. This is a reference-lowering loop component; automatic slot
relocation, the joint returned context and the uniform whole-file integration remain open.

`ConstructedLoopContext` strengthens the loop-exit examples to a joint returned context:
actual active ports, parametric record families and all allocation boundaries. It covers the
actual LoopGap and MixedLoopRecords bodies for arbitrary parameters and fuel, including a
later caller record read. `ScopedLoopParents` catches a separate production allocation bug:
an imported block and a fresh loop-local block both had temporary index zero. Its actual
Steane export now requests two parents' extraction bands; restoring the undersized bands
fails the Lean protocol checker. The fixture and all three OCaml loop forms are regression
checked. Uniform relocation and recursive whole-file integration remain open.

`ScopedEmbeddedCorrect` runs the actual `EmbeddedScope` source through the shared scoped
compiler. Its proofs quantify over all parameter environments and relocation offsets: the
inner measurement addresses `off + 1`, the continuation restores data qubit zero, and the
prepared ancilla escapes the embedding. `ScopedSparseEmbedded` checks the same source with
unused allocation prefixes using the canonical sparse replay producer. A five-slot prefix
leaves both guard outcomes reserved through slot seven while retaining different active ports.
Both modules are registered in the repeatable review script. These are scoped compilation
results; general retained loops/calls and uniform whole-file integration remain open.

`ScopedParameterGap` compiles both arms and the continuation of the saved `ParameterGap`
source through the origin-aware scoped context. It proves canonical replay for arbitrary
parameters/offsets and exact decoding of the complementary retained target loops. The retained
replay theorem requires freshness of their administrative names; `every_parameter` discharges
that requirement for every natural-valued source parameter. Controls check separate arm bands,
the later allocation at slot two, refusal of cross-arm reads, and refusal of uncertain returned
bindings. Recursive choice dispatch and the uniform whole-file connection remain open.

`ScopedRecursiveChoices` extends that scoped path through nested parameter choices, runtime
guards and embeddings using the actual NestedChoice, GuardNestedChoice and NestedEmbedding
sources. Replay and relocated decoding hold for all natural parameters, offsets and fuel.
At parameters zero, one and two, independent replay of the saved OCaml target yields the same
complete cursors as the recursive reference compiler. The tests also check final reservations,
the continuation's prepared port, and refusal of uncertain returned ports/records. An OCaml
regression checks all three sources, their retained loops and allocation bands, and the same
refusals. General loops/calls and whole-file integration remain open.

`SymbolicFamilySelectors` constructs a symbolic loop-selector receipt from the actual
`AffineLoopRecords` source indices and bounds. Accepted scoped body lowering supplies its
writer entry and pitch. The generated band equals the actual OCaml target selector for every
environment; lookup and origin-sensitive relocation hold for every admissible reader iteration.
Mixed scalar/family histories preserve newest-writer barriers. Controls cover uncertain writers,
out-of-range/parity errors, multiple writer rows, and empty/unknown nonlinear families. This
single-writer entry point deliberately refuses multiple rows. The mixed resolver now also uses
the ordered multiple-writer producer described below.

`OrderedFamilySelectors` derives writer entries and pitch from accepted body lowering for the
actual same-iteration and historical crossed-iteration artifacts. It proves the correct latest
band and mixed-context relocation, including the crossed case for all loop counts n+2. The
frozen wrong band remains rejected; production OCaml still conservatively refuses that crossed
escaping-read case. The new actual `MultipleWriterRecords` artifact has two writers per iteration
and a retained consumer loop: its generated selector agrees with OCaml for all admissible
parameters, with independent whole-file replay checks at n=0,1,2,3. Guarded conflicting writers
remain refused, and guarded disjoint rows can be skipped. General loop/call dispatch, lexical
scope generation, remaining selector coverage and whole-file correctness remain open.

</details>
