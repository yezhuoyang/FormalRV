# Progress-estimate audit — 2026-09-19

**The 96% overall estimate is withdrawn.** There was no fixed denominator, weighting of
remaining work, or demonstrated critical-path estimate supporting that precision. Repeatedly
holding it at 96% while substantial endpoint obligations remained open was misleading.
This audit supersedes numerical estimates in earlier checkpoints; those records are preserved.

## What the current evidence actually establishes

| Measure | Recorded result | What it does not establish |
| --- | --- | --- |
| Required positive QEC output freshness | 36/36, 100% | Uniform resource correctness or system-output freshness |
| Registered historical controls | 15/15 preserved | Fifteen present-day source refusals: nine are archived wrong-output controls |
| Ordinary system inputs in the current manifest | 27 | A passing current 27-input system release run |
| Full native regression suite | Passed on the retained horizon-cache change | Formal correctness of all compiler outputs |
| Generic range constructor and actual loop example | All clean gates pass | Derivation of its recursive child premise for every admitted plan |
| R1–R4 final exit criteria | All have partial evidence; none recorded fully closed | Zero work done, or a percentage of effort remaining |

The current manifest has 51 rows: 36 required positives (27 system, six QEC-only, three
fixture-stage inputs), nine archived controls, and six required refusals. The previous plan's
33-source / 28-positive / five-control matrix was stale. It must not define the release gate.

These are **coverage counts and recorded validation results**, not a new estimate of project
completion. Overall remaining effort is not reliably quantified. Do not replace 96% with an
equally unsupported number or average unequal gates. Keep a progress bar for 36/36 QEC
freshness, explicitly labeled as such, while reporting endpoint status separately.

## Theorem audit

1. `NativeResourceAudit.Certificate` is indexed by an explicit `env`, syntax budget and call
   fuel. `certify` independently expands that instance, constructs reservations and checks
   capacities. `Certificate.checked` derives four address-space bounds and disjointness.
   It does not assert that all admissible environments of an arbitrary native plan pass.
   Its own module explicitly excludes physical service work and time.
2. `NativeResourceLoops.range` constructs an ordinary emitted range, but takes `steps`:
   a child certificate at each actual iteration, plus executable freshness premises.
   Reusing it in one parametric example is progress, not the missing whole-plan induction.
3. `NativeScopedArtifact.ArtifactCertificate` joins actual parsed source, a checked formal
   renaming, native target checks and instance allocation. `SourceFormalRenaming` explicitly
   rejects additional loop alpha-renaming. A general loop-normalization link remains absent.
4. `ResourceComposition.System` proves the actual LP2/CCZ example's 35-qubit / 6000-ns
   result and service vector. Decoder and magic source-resource bridges also exist. These
   do not constitute one general source-linked certificate for every selected production
   path. Required missing paths must be named in a production-path inventory before new
   service proofs are undertaken.
5. The latest Cuccaro system profiles were interrupted. The 14.703→3.657-second improvement
   concerns one horizon stage only. It supplies neither end-to-end speed evidence nor a
   completed release gate. The broader cache experiment was reverted.

## Evidence inspected

- `NativeResourceAudit.lean`, `NativeResourceLoops.lean`, `NativeScopedArtifact.lean`,
  `SourceFormalRenaming.lean`.
- `Examples/ResourceComposition/Physical.lean` and `System.lean`.
- `Examples/CORPUS_MANIFEST.tsv` and the extraction-decoder / magic-resource checkpoints.
- `compiler/_scratch/m5-generic-loop-corpus.log` (36 positives, zero differing).
- `compiler/_scratch/m5-generic-loop-example.log` (successful normal Lean build).
- Full native suite and interrupted-profile status recorded in
  `NATIVE_RANGE_CONSTRUCTION_CHECKPOINT.md` and the preceding task's tool exit results.

This was a read-only audit of theorem interfaces and recorded validation evidence, not a
fresh full proof build or a fresh system release. No compiler or proof behavior changed.

## Work rule to shorten the remaining path

Use the four fixed exits in `COMPLETION_PLAN.md`. Every implementation change must either
remove a named endpoint premise, fix a reproducible resource bug, or unblock the fixed
release command. Do not add standalone example proofs, semantic history infrastructure,
new physical rotation claims, or performance work merely to increase apparent progress.
For performance work, preserve a small replay of the blocking input before trying changes;
measure the entire blocked phase and reject regressions before another corpus run.
