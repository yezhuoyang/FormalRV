# Source-selected code checkpoint

The native compiler now binds the complete signed code to the admitted source before
allocation. `Qppm_admission.selected` has a hidden constructor; both public R1 entry points
cross this boundary. A selected registry/declaration must equal the supplied code, including
every stabilizer and logical representative. Headerless library callers retain their explicit
code argument; the standalone exporter uses its documented Surface d=3 default.

## Actual defects

The old public API accepted a source selecting Steane with `Code.rotated_surface 1` as its
implementation. The frozen actual `.qec` consequently declared one data qubit, no parent
checks and one extraction round instead of Steane's seven data qubits, six checks and three
rounds. `Examples/CodeSelection/Before/api_code_override.{qppm,qec}` preserves this result.
The regression also supplies a well-formed Steane code with a changed logical-Z sign: checking
only the name or [[n,k,d]] would miss this replacement.

A second `code` header silently overwrote the first selection. The captured input requests
Surface d=9 and then d=3; both native parsing and independent Lean parsing now refuse it.
Case-insensitively duplicated source code declarations are also refused during name admission,
before first-match resolution can hide an alternative declaration.

## Checked endpoint

`CodeSelection.check_sound` recovers the complete source-resolved code and proves that the
target's code list is exactly its singleton. `declared_preserved` covers arbitrary source
code declarations, including signed/non-CSS and multi-logical codes, with other unselected
declarations present. Identity includes all rows, signs and logical representatives.

Registry resolution reuses the existing rotated-surface face construction, Steane/LP2/five-qubit
declarations and lifted-product matrices/imported logical bitsets. The LP adapter retains the
native hex reader's written factor order. These are code definitions/data; selection does not
prove their distance, rank or logical-basis validity. Fixed registry codes retain their intrinsic
distance convention. A source-declared code takes precedence over the registry and must match
the selected distance.

Every new native-plan export requires `code_selection_checked` and
`selected_files_checked : NativePlanArtifact.SelectedCertificate ...`. The latter includes
the existing independent source parsing, full QEC text agreement, current-file freshness and
finite-plan checks. The older certificate API is preserved for existing clients; the command
checks the stronger endpoint. Exporting data alone is not certification.

## Validation

The generic selection theorems and eight frozen/mutation audit theorems pass Lean's clean
verifier. Native code-selection, source-pass, measurement-manifest, call-summary and lowering-
plan regressions pass. The existing exporter tests pass on 28 original ASTs, 34 mutations and
10 refusal controls. Seven regenerated native artifacts pass all 168 clean checks, including
the mandatory selected-file endpoint: actual LoopMerge and GadgetLoop sources, CallResources,
SharedParent, ScopedLoopParents, EffectLoop and the source-declared non-CSS ArtifactGeneralCode.
The review script includes the regression, frozen audit and registry freshness check.

The full native `dune runtest` gate (114 registered test stanzas) passes after migrating four
test helpers that depended on the prohibited override. Descending-resource, descending-return
and recursive-layout distance sweeps now change the source selection with the implementation;
source-effect tests resolve each fixture's actual code. In particular,
`RecursivePortPreservation.qppm` selects distance three and had been tested with distance one.
Frozen inputs/output were not regenerated. The final native log is
`compiler/_scratch/code-selection-all-native-final.log`; the preceding log preserves the four
initial rejections. Dune reuses the successful unchanged tests on the final incremental run.

Six actual native registry exports (Surface distances 1/3/5, Steane, LP2, FiveQubit) pass clean
kernel checks in `Examples/CodeSelection/Registry.lean`. Regeneration is byte-identical.
The LP20/LPProc definitions are connected to the existing full matrices and basis data, but
large concrete native exports for those two entries were not kernel-checked in this run.
This distinction concerns tested coverage, not a relaxed equality check for those entries.

Logs: `compiler/_scratch/code-selection-lean.log`, `code-selection-audit.log` and
`code-selection-validation-final.log`. The earlier `code-selection-validation.log` is a
superseded batch-harness failure (imports were concatenated between declarations); it was
corrected by collecting imports first. It is not a compiler counterexample.
The seventh fresh artifact is checked in `code-selection-effect-plan.log`.

## Remaining resource scope

This closes source-to-code identity at the selected-file certificate boundary. It does not
close general composition of local resource bounds through calls/recursion and relocation,
the remaining source-linked implementation/profile contracts, or the whole release matrix.
QPPM algorithm semantics, noisy fault-tolerance proofs and geometry remain outside the revised
resource goal. A valid code name alone is never a protocol or resource certificate.
