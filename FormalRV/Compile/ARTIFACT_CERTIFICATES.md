# Checked artifact association

The guarded-overwrite raw-file example is certified by
`GuardedOverwriteArtifact.raw_guarded_overwrite_correct`. `ArtifactGuardedRead` proves exact
reader equations for the real sixth compiler artifact pair. The target reader handles `when`
blocks, parses selector-list commas separately from record-band commas, and preserves loop
binding depth inside guards. The parsed target's independent execution tree is proved equal
to the checked production tree, including its full measurement protocol and conditional Y
delivery. Output observation is branch dependent. This concrete endpoint does not extend the
old flat complete-file certificate producer to general compound guards.

`CheckedArtifact.Certificate.correct` connects the checked QPPM/QEC ASTs to the actual artifact
surface and then invokes `CheckedExecution.Certificate.correct`. The certificate contains
kernel-checked text equalities, source identifier checks, deterministic checks of printer-erased
QEC metadata, and the existing quantum compilation certificate. It contains no assumed parser
equation or quantum equality.

`ArtifactSurface` is total. It independently renders the QEC instructions, code supports,
canonical merged-code declarations, preparation states, selectors, allocation bands, calls,
loops, headers and resource footer. Its source renderer supports a conservative arithmetic,
measurement/frame/preparation, loop/call and placement fragment; unsupported forms refuse.
Only comments, blank lines and trailing whitespace are ignored. Indentation is retained.
The `*_bytes_fresh` controls separately compare the complete raw UTF-8 strings to the
OCaml export, including comments and whitespace.

`ArtifactMetadata` checks the fields missing from `.qec` text: factor binding depths must be
zero, selector depths must match lexical loop scope, extraction parents and capacity must
match the preceding named merge and its factor count. This is conservative for inherited
selectors and dynamically prepared ancilla bindings. Mutating the hidden parent list or
capacity leaves the printed text unchanged and is still rejected by the metadata gate.
Identifiers cannot introduce whitespace, comments or new surface syntax. File-level
`ftotals` are not the printed program header: three generic theorems prove that changing
them affects neither validation, quantum acceptance, nor actual target execution expansion.
The association is therefore not an injective serialization of the entire implementation
record; omitted fields are either reconstructed or proved irrelevant to these semantics.

`ArtifactText.artifact_text_def` loads raw bytes, refuses invalid UTF-8 and embeds a string
as its exact decoded character list. Its I/O does not claim correctness: Lean's kernel checks
the subsequent association and quantum proof. Directly recheck the containing `.lean` file after changing artifacts;
Lake does not track external file reads as dependency edges.

The focused examples start with actual `compiler/examples/checked_measurement.qppm` and
`checked_loop.qppm`, use `Qppm_parse.parse_file`, `Rules1.compile` and `Qec_print.render`,
and export those exact source and target ASTs. The loop remains parametric in both artifacts;
the quantum acceptance certificate is checked at its declared witness `n=3`.

`checked_encoded_artifact.qppm` adds a distance-one, one-data-qubit loop. Its exact identity
encoding is small enough to check all Gaussian-integer equations in Lean's kernel.
`EncodedArtifact.Certificate.correct` combines both actual surface associations, code rank,
dependency-sign consistency, isometry and logical-source/physical-target branch and record
equality. The concrete endpoint takes arbitrary logical input without a physical codespace
premise, at the file's witness `n=2`.

From `compiler/`, with its OCaml environment active:

```text
dune exec ./test/artifact_export_tests.exe -- --write C:/Users/yezhu/Documents/FormalRV
dune exec ./test/artifact_export_tests.exe -- --check C:/Users/yezhu/Documents/FormalRV
```

The write command changes only `ArtifactFixtures.lean` and
`Artifact{Measurement,Loop,Encoded,RepeatPreparation,GuardedPreparation}.{qppm,qec}` under
`compiler/test/fixtures/translation`.
The generated Lean AST module remains under `FormalRV/Examples/CompilerExport`.
After building the new module imports, run from the repository root:

```text
lake env lean -M3000 compiler/test/generate_parsed_artifacts.lean
lake env lean -M8000 FormalRV/Examples/CompilerExport/ArtifactParsedFixtures.lean
lake env lean -M8000 FormalRV/Examples/CompilerExport/ArtifactEncodedRead.lean
lake env lean -M8000 FormalRV/Examples/CompilerExport/ArtifactPreparationRead.lean
lake env lean -M8000 FormalRV/Examples/CompilerExport/ArtifactHeaderControls.lean
lake env lean -M8000 FormalRV/Examples/CompilerExport/ArtifactEncodedReceipt.lean
lake env lean -M8000 FormalRV/Examples/CompilerExport/ArtifactExportReceipt.lean
lake env lean -M8000 FormalRV/Examples/CompilerExport/ArtifactControls.lean
lake env lean -M8000 FormalRV/Examples/CompilerExport/EncodedArtifactControls.lean
lake env lean -M8000 FormalRV/Examples/CompilerExport/ArtifactReadControls.lean
lake env lean -M8000 FormalRV/Examples/CompilerExport/DecodedArtifactControls.lean
lake env lean -M8000 FormalRV/Examples/CompilerExport/DecodedArtifactMutationControls.lean
```

The parsed-fixture generator runs only when regenerating. It writes explicit AST candidates,
using Lean's executable reader, to one fixed file. This execution is not a proof. The separate
`ArtifactEncodedRead` and `ArtifactPreparationRead` modules prove complete equations between
the independently embedded raw strings and those candidate ASTs. Ordinary review leaves the
candidates unchanged and rechecks these equations, so source or output drift is detected.
Publish the candidate, raw-read, and encoded-receipt modules with `-o` before directly checking
their dependents. The explicit encoded receipt separates checked surface, metadata, execution,
rank, and encoder fields, avoiding repeated reduction of the complete dependent producer.
`ArtifactExportReceipt` independently checks the actual OCaml-exported ASTs and the same raw
pair. `ExecutionCertification` proves that an explicit certificate is returned by the matching
producer when it receives the certificate's exact rank and encoder witnesses. This reuses
checked fields and does not assert acceptance for arbitrary inputs or witnesses.
`ArtifactCertification` extends this completeness result through the surface and independent
reader wrappers. Its dependent-match proof reuses the exact read equations, instead of
re-running the entire decoder while comparing concrete certificate proof fields.
The decoded mutation module separately checks exact parsed source-operator, target-operator,
and code-dimension mutations. Their refusal follows from the structural certificate condition;
the missing-plus-preparation control follows from total decoder refusal.

`ArtifactIndexParse` checks the independent total index reader as a left inverse of printing
for every accepted expression. `same_render_same_value` proves that two checked expressions
with the same rendering have the same value at every scalar and array environment. This
includes the semantic proof of the conservative constant/coefficient folder. Decimal lexing
uses a character fold so these checks reduce in the kernel; the controls include nested
natural subtraction, which must preserve parentheses.

`ArtifactRead` independently constructs both ASTs from surface text, without receiving an
OCaml-exported AST. Its deliberately restricted grammar supports code and complete canonical
merged-code declarations, headers, ascending parameter loops, source measurements and frames,
explicit source T/Y/CCZ preparation, and target allocation, plus and Y preparation, T/CCZ delivery,
typed merges, extraction, decode, split and conditional frames. Named extraction parents and
selector depths are reconstructed. It consumes
the whole body and validates the resource footer. Unsupported syntax refuses.

`DecodedArtifact` applies that reader, rechecks the complete canonical surface association,
and certifies the resulting ASTs with `EncodedExecution`. Its theorem identifies both actual
parser results and proves their logical/physical execution correspondence. The tiny retained
loop has an endpoint equating independently interpreted logical source execution with decoded
physical target execution for arbitrary logical density and initial public records.
Its `CanonicalDecodedArtifact` receipt also fixes source register numbering independently of
the encoder witness and checks coverage of every declared data input, including unused wires.

`checked_repeated_preparation.qppm` rebinds one source ancilla from T to Y before measurement.
Its target explicitly allocates and prepares distinct physical logical blocks. The direct reader
supports every surface instruction in this pair, including its declared zero data registers.

The concrete controls use kernel reduction and standard simplification lemmas. Structural
mutual fuel recursion implements the precedence reader, retaining its large-expression runtime
behavior; primitive recursors implement the character scans. Both avoid unnecessary proof-table
expansion. The enclosing reader keeps
its internal lines and substrings as character lists and uses the same index reader's
`parseIdxChars` entry point; it creates Strings only for AST names. Raw text is embedded as
`String.ofList` of its exact decoded characters, and `String.toList_ofList` removes a redundant
UTF8 roundtrip in proofs. No custom evaluator or native-evaluation axiom is used.

A source-renderer review found that a nested `return` skipped the code, parameter, and witness
headers whenever a program body existed. The branch now uses `pure`, and four header controls
check complete-file acceptance plus omitted-header and wrong-witness refusal. The direct raw
reader receipts contain the complete files, including those headers.

The rendered-only API remains an artifact relation; the decoded API removes the exported-AST
trust for its accepted grammar. Neither API proves the OCaml executable correct for every
input or proves agreement of the entire OCaml grammar with the restricted Lean reader. The
QEC printer performs more normalizations than the conservative renderer, so some equivalent
spellings refuse. Dynamic preparation, synthesis and all-parameter acceptance retain the
underlying quantum certificate's stated boundaries.
