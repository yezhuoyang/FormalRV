# Automatic guarded compilation producer

This milestone extends generated compilation proofs to retained classical controls whose
branches allocate VM resources. It reuses the existing gate/run certificates, guarded
capsules, allocator, scoper, and source-specification transport.

## Construction

`GuardedProductionFrontend.build` reads the source compiler and the actual saved target.
Successful ordinary regions use the existing plain producer. Other supported regions are
assembled automatically through classical conditionals, sequences, symbolic ascending loops,
and identity-placement gadget calls. The program client proves the generated conditions;
it does not supply child packets or target-channel equations. Small projection lemmas reduce
retained-control lists without unfolding allocation proof terms. The Cain/Xu draft is cached
in `GuardedReadoutDraft`, separately from its address proofs and semantic endpoints.

`qppm_solve_guarded [parameters, context]` discharges the Cain/Xu address proof in one
command. It splits logical obligations, checks allocator syntax by ordinary reflexivity,
simplifies scalar fields, evaluates closed counts/flags, and invokes arithmetic reasoning.
It preserves frontend numerals for `omega`; full reduction had obscured these numerals and
spent millions of heartbeats on symbolic address equalities. Every changed goal is checked
for definitional equality, and the resulting theorem is checked by Lean's kernel.

The generated checks retain the actual allocator output, returned cursor, and classical map.
The branch must leave its control read-only. A suffix, including a later loop iteration, must
leave earlier retained controls read-only. These checks inspect the canonical source command;
a produced source-execution proof guarantees that the elaborator read succeeded.

The conditional error is the child error. A conservative target amplification is `K + 1`,
derived from the child bound on projected clean inputs. The junk is branch-dependent and the
frame contract applies on classical retained controls. It is not replaced by an unconditional
frame assumption. Sequence and loop errors reuse the existing four-scalar composition rules.

## Source specifications

`GuardedProductionOutcomes` derives the retained marginal error and jointly transports the
quantum and probability columns. `GuardedProductionReviewed` connects these results to the
actual reviewed target expressions and the original `.prog` semantic proofs. Quantum error
includes compiler error plus a continuity factor times the full inherited source error.
Probability error adds the compiler contribution and inherited source tolerance once.

Outcome transparency is derived from the applied-frame theorem and the source record-safety
check. Controls must initially be classical; fresh zero records establish that premise through
the existing `ClassicalExecution.classical_of_clean`. Quantum transport currently uses the
existing writer-support contract, whose postcondition wires must avoid the retained controls.
No complete classical-support, resource, or SSA specification column is inferred here.

## Regression scope

`GeneratedGuardedReadout` reads `cxExpMeasure` from the actual saved Cain/Xu `.prog` and `.qppm`.
Its body is a parametric loop containing measurement, conditional CX, and an applied X frame.
The checks separate exponent data, copied data, classical records, and compiler private space.
A two-iteration instance establishes that the generated conditions are inhabited.

Writing `N = numMults * wExp`, the client supplies only `expWire + N ≤ recBase`,
`recBase + N ≤ cb`, `cb + N ≤ D`, and `D + 12*N < dim`. The generated checks derive
the retained records `[cb, cb+N)` and the allocated record interval `[D+3*N, D+12*N)`.
The instance `dim=31`, `D=6`, `wExp=1`, `numMults=2`, `expWire=0`, `recBase=2`,
`cb=4` satisfies these premises. These are semantic placement bounds; this theorem does
not by itself verify the saved resource-count or SSA specification columns.

`GuardedProducerRegression` proves a successful resource-allocating conditional CX and a
strictly positive conditional truncation budget below 1/16 at precision 7. Both positive cases
use the same condition tactic. The suite also rejects
writing a retained control, rejects a suffix that overwrites an earlier retained control, and
rejects a saved target whose conditional uses the wrong classical record.

## Validation

**Validated 2026-09-09 00:16:04 UTC:** the aggregate completed all 9,154 jobs; all 54 milestone
exports were accepted with standard axioms only. All 941 actual target inputs matched the
checkout and private snapshot. The broader 2,268-input manifest also matched completely,
with no unresolved input paths or missing exports. See `GuardedProducer.validation.json`,
`ReusableCompilation.source-check.json`, and `ReusableCompilation.build.log`.

The first aggregate also accepted all 54 exports, but the validator rejected its stale
`Audit/GidneyEkera2021/GE2021.shared.prog` input. That file's readout specification gained
bounds and fresh-zero-record assumptions during the build. The snapshot was refreshed and
the affected `SourceSpecs`, `ConstPrepData`, and `PowerProductData` readers were rebuilt before
the final validation. The mismatch was not waived. The first build and reports are preserved
under `ReusableCompilation.guarded-producer-source-drift.*` and
`GuardedProducer.source-drift.*`; the previous retained-frame checkpoint remains under
`before-guarded-producer` filenames.

## Remaining work

This is not full Examples/Shor or full saved-row coverage. Remaining dispatch gaps include
resource-allocating parameter branches, descending/embedding regions, reverse/control prepass
provenance, and synthesis within merged coherent runs. Automatic useful symbolic error ceilings,
per-row source-spec instantiation, and the classical/resource/SSA columns remain separate work.
