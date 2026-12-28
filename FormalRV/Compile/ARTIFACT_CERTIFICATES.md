# From a printed file to a statement about it

[Compiler proofs](README.md) · [Checks of the R1 output](PASS_ARCHITECTURE.md) ·
[File certificates](FileCertificate/)

A Lean theorem is about a syntax tree, and the compiler writes text. This page describes how Lean connects
the two for a pair of `.qppm` and `.qec` files, and what a certificate of such a pair states. The OCaml
parser and printer are not trusted: Lean reads and prints the same surface with its own total functions, and
its kernel compares the results.

## Four certificates

Each row adds a condition to the row above it. All four live in [FileCertificate](FileCertificate/). Each has a
function `certify`, which builds the certificate or names the check that failed.

| Certificate | Where the syntax trees come from | What `Certificate.correct` adds |
|---|---|---|
| `CheckedArtifact` | Given, for example by the OCaml exporter. They must print to the two texts | The target executes to the same branches and records as the source, for a state in the code space |
| `EncodedArtifact` | Given | The code's rank and signs are right and the encoder is an isometry. The input is any logical density matrix: no assumption on the physical state |
| `DecodedArtifact` | Read from the two texts by `ArtifactRead`. No exported tree is used | The same, for the trees that the texts determine (`Certificate.ast_unique`) |
| `CanonicalDecodedArtifact` | Read from the two texts | The numbering of the source registers is fixed, and every declared data input is covered, also an unused one |

The comparison is at one parameter environment: the loops of both files are expanded there.

## Embedding the text

`artifact_text_def NAME from "PATH"` ([ArtifactText](Artifact/ArtifactText.lean)) reads a file and defines
`NAME` as the list of its characters. It refuses invalid UTF-8. The path may be a
[program folder](../../docs/design/PROGRAM_STAGE_FOLDERS.md). `artifact_string_def` and
`artifact_chunked_text_def` do the same for large files, with terms that are cheaper for the kernel. The
commands make no claim. The theorem that follows them is what the kernel checks.

```
artifact_text_def measurementSource from "compiler/test/fixtures/translation/ArtifactMeasurement.qppm"
artifact_text_def measurementTarget from "compiler/test/fixtures/translation/ArtifactMeasurement.qec"
```

Lake does not track these reads. After a change of the text, check the Lean file again with `lake env lean`.

## Comparing text and tree

**Rendering.** `ArtifactSurface.sourceLines` and `targetLines` print a tree in the compiler's format.
`checkSource` and `checkTarget` compare them with the significant lines of the text. Only comments, blank
lines and trailing spaces are ignored. Indentation counts, and so does the resource footer. A line without a
matching rule is a refusal, so an extra instruction cannot pass.

**What the text does not show.** Some fields of the tree are not printed, for instance the parents of an
extraction or the loop depth of a selector. `ArtifactMetadata` accepts only a tree in which these fields are
the ones that the text implies: the parents are the factors of the preceding named merge, and a selector has
the depth of its loop. A tree with another parent list prints the same text and is refused. The field `ftotals`
of the file is the exception: `validation_ignores_file_totals`, `expansion_ignores_file_totals` and
`quantum_check_ignores_file_totals` prove that no check and no execution reads it.

**Index expressions.** The printer folds constants, and `foldIndex_correct` proves that folding keeps the
value. `ArtifactIndexParse.check` tests that an expression is read back from its own print. Two expressions
that pass and print the same have the same value everywhere (`same_render_same_value`).

**Reading.** `ArtifactRead.source` and `ArtifactRead.target` build the trees from the text. The grammar is
the part of the language that the compiler prints. It covers code declarations with merged codes, headers,
loops, gadgets and calls, measurements, frames, preparations, retained rotations, guards with one or several
selectors, and the noise block. Other syntax gives `none`.

## How it is checked

[ArtifactControls](../Examples/CompilerExport/ArtifactControls.lean) certifies two pairs that the OCaml
compiler wrote, a joint measurement and a loop at `n = 3`. It also refuses changes one at a time: another
preparation, a changed selector or source operator, an extra instruction, a changed indentation or footer, a
missing loop, and an unprinted parent list.
[ArtifactGuardedRead](../Examples/CompilerExport/ArtifactGuardedRead.lean) reads a pair with a guard.

```sh
(cd compiler && dune exec ./tools/artifact_export_tests.exe -- --check ..)
lake env lean FormalRV/Examples/CompilerExport/ArtifactControls.lean
```

The first command compiles seven sources of [compiler/examples](../../compiler/examples/README.md) again and
compares the results with the stored files. `--write` replaces the stored files. `ArtifactControls` is
outside the build targets ([list](../../docs/codemap/outside_targets.txt)), so the second command is its only
check.

## Limits

- The statements are about the two given texts. They do not prove the OCaml compiler correct for other inputs,
  and they do not prove that the OCaml parser and `ArtifactRead` agree on every text.
- The compiler's printer simplifies more than the Lean one. An equivalent spelling can be refused.
- Reading the file from the disk is trusted. The kernel checks what follows from the characters.
- The repository applies `CheckedArtifact` to the two pairs above. The other three certificates have their
  general theorems and no stored instance.
- `CheckedExecution` compares branches and records of ideal operations. Noise and decoding are outside it.
