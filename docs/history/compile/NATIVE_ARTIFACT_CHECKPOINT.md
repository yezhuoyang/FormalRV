# Mandatory source/file association — 2026-09-17

The stronger current endpoint is `selected_files_checked`, which additionally binds the
complete source-selected signed code; see [the code-selection checkpoint](CODE_SELECTION_CHECKPOINT.md).
The certificate described below remains available as its preserved parent interface.

The native-plan exporter now requires independent parsing of its source text, agreement between
the complete QEC text and the existing total renderer, and exact freshness of both saved files.
`NativePlanArtifact.Certificate` joins those facts to the existing `NativePlanPortBounds`
certificate. Exported source/target ASTs remain untrusted inputs to these checks.

The generated `files_checked` theorem refers to the actual `.qppm` and `.qec` files. It checks
every significant QEC line, including declarations, code rows, symbolic expressions, instructions,
and the instruction-count footer. Exact freshness additionally catches changes to comments or
whitespace. File loading and the Lean kernel remain in the trusted computing base. This is a
checked association with the defined language reader/renderer, not a proof of arbitrary OCaml
parser execution or of the separate QEC consumer parser.

Run from the repository root, with the OCaml and Lean toolchains available:

```powershell
./scripts/drivers/CheckQecPlan.ps1 -Source FormalRV/Examples/QParamPPM/LoopMerge.qppm
```

The command exports a fresh QEC/proof pair and runs Lean directly. It does not reuse a cached
proof after a source/QEC file changes. Exporting alone is not certification. The command fails
if parsing, source normalization equality, printed text, freshness, or any existing native-plan
obligation fails. The broader resource-composition theorem is still required for the final
whole-program resource claim.

## Actual compiler bug fixed

`code surface distance=9` previously selected the default distance 3 without a diagnostic.
`code surface d=9 trailing` also silently ignored the extra token. The parser now accepts only
the code name and an optional explicit positive distance. Misspelled options, trailing tokens,
empty/nonpositive distances and symbolic distances are rejected before lowering. The six refusal
controls and the valid default/explicit-distance controls are in `source_passes.ml`.

The actual old `.qppm`/`.qec` pair is frozen under
`Examples/SourcePasses/Before/ignored_code_distance.*`. `ArtifactAudit.lean` independently proves
that the input is malformed and the old emitted code has distance 3. A suspected duplicate-main
issue was tested and found already rejected by the compiler; no such new bug is claimed.

## Reader coverage and proof reuse

The independent source reader now supports the native default distance and strips only
indent-delimited `spec name:` blocks from the executable source projection. Those specifications
are neither verified nor assumed here. A following top-level line is retained and must parse;
misspelled specification headers are not silently dropped. Independent controls check both
boundaries. Machine/service/specification claims remain separate inputs and obligations.

No quantum replay proof, matrix state or witness parameter assignment is needed for the new
artifact association. Existing native-plan checks supply all their previous coverage, operand,
record, allocation, header, call and measurement obligations. Unsupported source spellings and
binder-renaming cases fail closed rather than bypassing the new association checks.

Validation uses fresh exports of the actual LoopMerge and GadgetLoop Examples, CallResources,
SharedParent, ScopedLoopParents and the non-CSS ArtifactGeneralCode fixture. The independent
reader exposed an unsupported specification-block spelling; the apparent rotation-renderer
failure was a proof-tactic issue, not a difference in printed arithmetic.

All 126 generated theorem checks pass for those six fresh pairs. The four independent parser/
counterexample controls and both generic artifact theorems pass their clean checks. The new
check command passes on the adaptive mixed-axis measurement Example. Native source-pass and
lowering-plan regressions pass, as do exporter checks on 28 original ASTs, 34 mutations and ten
refusal controls. This is a focused acceptance gate, not a claim that the broader legacy
fixture-freshness matrix is green.

The final saved-file tampering test changes the source measurement axis and deletes helper
`|+>` preparation from the saved QEC after export. Lean rejects both freshness obligations;
the test restores the private scratch copies afterwards. Freshness proofs compare character
lists before reconstructing string equality, avoiding costly UTF-8 reduction on unequal files.
The final command and negative-test evidence are `native-artifact-command-final.log`,
`native-artifact-tamper.log` and `native-artifact-tamper-result.log`.

Logs are under `compiler/_scratch/native-artifact-*.log`. The current six-file proof batch is
`compiler/_scratch/ArtifactValidation.lean`; the check-command smoke proof is
`compiler/_scratch/QecPlanSmoke.lean`. Failed diagnostic logs are retained separately from the
final validation logs.

## Remaining endpoint

This closes the previously optional text/AST association for this accepted native-plan path.
It does not close all four resource deliverables. Remaining work must connect accepted local
contracts and placements to the general whole-program resource bound (including recursion and
composed relocation), cover the remaining production primitive/profile paths, and finish the
fixed release matrix. The historical broader semantic-refinement milestones stay deferred.
