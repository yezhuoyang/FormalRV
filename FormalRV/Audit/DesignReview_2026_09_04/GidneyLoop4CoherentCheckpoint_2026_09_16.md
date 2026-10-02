# Coherent fourth-loop checkpoint (2026-09-16)

**Current checkpoint (2026-09-16, eleventh in the standing sequence): coherent
`gLoop4Step` and `gLoop4` rows validated.** Both rows use the actual parsed spectator families
and their explicit source table laws. The parent fold consumes the coherent step Block at
every iteration, retains future clean records, and binds the actual parsed call. The previous
basis consumer derives its cells from the coherent step. The two new table laws are
transcription/spec repairs; circuit bodies, resource clauses and success bounds are unchanged.
Aggregate validation passed **4710 jobs**, with 1284 frozen inputs,
172 clean checks, 53 dependency gates and
8 contract-use gates; zero missing gates. This used an independent
source/cache snapshot after repeated shared-cache collisions. Both snapshot and live hashes
match after the fresh census. Gidney2025: 49 spec rows, 48 with implementation theorems, 34 call-bound, 17/48 consumed by another row. Rows without an implementation theorem: ['gApproxModexp'].
These counts do not establish full recursive adequacy or use. Conditional third-loop rows,
remaining fourth-step callee-row consumption and the final Gidney outcome are still open.
See `tmp/l4loop-row-validation.json`, `tmp/l4loop-row-impl-census-report.json` and
`tmp/l4loop-row-post-census-rehash.json`.


| Paper | Source rows | Implementation present | Call-bound | Consumed |
| --- | ---: | ---: | ---: | ---: |
| GE2021 | 34 | 34 | 29 | 23/33 |
| CainXu2026 | 51 | 51 | 35 | 36/50 |
| Gidney2025 | 49 | 48 | 34 | 17/48 |

The step's source binder is `∀ i < P . ∀α .`; each family member keeps its original
`acc < trunc` bound. Both vent cubes and the comparison-operand cube appear in `requires`.
The corresponding parent laws quantify over every executed step. Their transfer to the
callee is proved for every instantiated amplitude; no external table-law hypothesis remains
in the parsed contracts. `HoareLoop4LoopContract.parsed_contract` binds the source row to
the actual lowered `gLoop4` call. The abstract fold's dependency gate excludes the raw step
implementation, and its contract-use gate checks the supplied row argument.

Build evidence lives at `C:\Users\yezhu\.codex\scratch\FormalRV-audit-loop4-20260916-1755` and in the copied `tmp/l4loop-row-*` reports.
The root workspace and independent source closure were rehashed after the fresh census.
The `.prog` source-aware refresh preceded this retry; the source bytes did not change again.
No shared cache or source was reset, cleaned, staged or committed. No `.qppm` was edited.

Remaining work is explicit in `GidneyLoop4RemainingCalleeUse_2026_09_16.md` and
`ConditionalEnsuresImplementation_2026_09_16.md`. The separate record algebra and actual
X-readout branch adapter pass isolated checking but are outside this aggregate; they are
not parsed conditional rows. The authorized conditional-ensures language extension must
preserve fixed-word outcome obligations and prove record placement before the third-loop
source migration. Repair A2 remains unapplied. This checkpoint does not close all three papers.
