This read-only census found **16 saved target rows missing both `assumes` and `ensures`** despite
complete source rows: all 13 rows in `Examples/MeasAdder/MeasAdder.qppm` and all three rows in
`Examples/Lookup/Lookup.qppm`. The shared Lean and OCaml slicers have been repaired, but this
census did not regenerate those saved artifacts.

The snapshot was taken on 2026-09-07 UTC (2026-09-06 in America/Los_Angeles), with working-tree
HEAD `d76de297cff1e78b3ec0e920b461216d5d2c2098`. Exact input and reader hashes are recorded in
`source-clause-retention-provenance.tsv` (54 source/include, saved-target and reader files).
The optional paper census was refreshed at 2026-09-07 02:27:14 UTC. Exactly one input changed:
`Audit/GidneyEkera2021/GE2021.shared.prog`; the other 53 hashes still match. Its new SHA256 is
`0e5aecf86b2f1a4763ba83e109edd87d49428b5ea9eb39b1576c99038c7b471d`. The original hashes are retained
in `source-clause-retention-provenance-before-paper-refresh.tsv`.

Scope is the 19 `SourceSpecs.corpusUnits` mappings whose `dstOf` path is under `Examples`: 14
primary and five `ex_` pairs. `srcOf` is used literally, including the arithmetic sources and
`Audit/Vanilla/Shor.prog`. This is not a recursive census of every auxiliary `.qppm` fixture.

| Examples result | Count |
|---|---:|
| Mapped pairs; all source/target files present | 19 |
| Pairs whose source specification file parsed | 18 |
| Complete source rows in those parsed files | 119 |
| Matching parsed targets retaining both clauses | 102 |
| Matching parsed targets missing both clauses | 16 |
| Matching target row that failed parsing | 1 |
| Missing/duplicate matching rows | 0 |

The affected MeasAdder source units are `measAdder` (target `program`), `gidneyAddMeasured`,
`gidneyForward`, `gidneyForwardProp`, `gidneyInterior`, `gidneyFirst`, `gidneyLast`,
`finalCxCascade`, `gidneyMeasReverse`, `gidneyMeasLastRev`, `gidneyMeasInteriorRev`,
`gidneyMeasFirstRev`, and `measANDNRelease`. The Lookup units are `lookup` (target `program`),
`unaryQROMCoh`, and `unaryQROMSegCoh`.

Two failures remain separate from the omission count:

- `modmult`: the source specification parser refuses the loaded source with
  `` `if` without `then`: if y ``. Its rows are excluded from the 119 complete-source count.
- `Shor:program`: the saved target places `within ||.|| <= ...` on line 5036, before the
  continued tensor and closing assertion braces on line 5037. The target row fails parsing.

The five `ex_` `.prog` inputs contain no complete source rows: four contain no source spec
blocks, and `LookupLegacy:program` lacks both quantum clauses. Separate exercise `.spec` files
and their proofs are outside this paired-`.prog` census; no success is inferred from their absence.

The optional paper audit is reported separately:

| Mapping | Complete source rows | Both retained | Missing target row | Target parse failure |
|---|---:|---:|---:|---:|
| `GE2021` | not admitted | — | — | — |
| `Gidney2025` | 26 | 24 | 0 | 2 |
| `CainXu2026` | 35 | 33 | 0 | 2 |

The refreshed GE2021 source fails the source program parser at
`Audit/GidneyEkera2021/GE2021.shared.prog:1454`: `define geModStep(...)` appears after
spec/gadget blocks, where the actual reader expects a gadget, spec, or program declaration.
No GE2021 source rows are admitted by the current paired-reader census. The earlier snapshot's
36 complete / 34 retained / 2 missing rows (`mulInPlaceConst`, `holdCtrl`) are historical only;
reachability was not assessed. This source admission failure is separate from saved-target
parse failures and missing-clause counts.
The paper parse failures are Gidney2025 `program` and `gGradientPrep`, and CainXu2026 `program`
and `cxIQFT`. Gidney2025's `gQftMeasure` source row lacks `ensures`, so it is excluded from
its complete-source count. No successfully parsed paper target was missing either quantum clause.

Reproduce from the Lake root:

```powershell
lake env lean --run FormalRV/Audit/CompilationApproximation_2026_09_05/CensusSourceClauseRetention.lean
lake env lean --run FormalRV/Audit/CompilationApproximation_2026_09_05/CensusSourceClauseRetention.lean --include-papers
```

The script uses `SourceLoad.loadProg`, both actual source parsers, the actual target file parser,
and `SpecParse.checkedBlockWithOutcomePrepared`. Source program names map explicitly to target
`program`; no missing result is replaced with an empty successful row. Raw results, including
every mapped path and diagnostic, are in `source-clause-retention-census.log` and
`source-clause-retention-with-papers.log` (original snapshot). The current optional-paper result
is `source-clause-retention-with-papers-refreshed.log`; it repeats all Examples mappings too.
All runs exited successfully: original Examples 7.2 seconds, original papers-inclusive 27.6
seconds, refreshed papers-inclusive 14.1 seconds of census execution. An exit of zero means the
census completed, not that every input parsed successfully. These are runtime clause-presence
checks, not semantic compilation proofs.
