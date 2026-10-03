# Pauli-ladder program contracts

Four more canonical `Examples/` programs receive the complete whole-program endpoint that
`PauliCallSpecification.verified_program` established for `PauliCall`: the leaf `Pauli`,
the sequence `PauliSeq`, the parametric loop `PauliLoop` and the parameter-branched loop
`PauliCond`. Each endpoint is produced by the same general producer
(`ProductionSavedFrontend.build`) from the actual parsed `.prog` source and the actual saved
`.qppm` file. Nothing is assumed about the target: its compilation, its saved legacy operation
row and its VM admission are proved from the files.

For each program, `<Name>Specification.verified_program` concludes, for one saved program, one
parameter environment and one actual scoped target execution:

- an actual execution of the original parsed source (so the source premise is not vacuous);
- the actual `ScopedInterpretation.denote` value of the saved body at explicit bases;
- the saved target's full approximation-aware assertion column and its declared outcome
  column, both completed from `outcomes none` and the absent classical-register conjunct by
  `SpecificationCompletion`;
- the independently parsed legacy operation row (`CountsAt`) and its zero synthesis error
  (`ErrorAt`), reused from `PauliLegacyRows`;
- explicit zero-origin VM admission (`AccessCapacity.Admitted`) with every capacity zero, since
  a pure-frame program creates and reads no VM handle.

The semantic premise is the original parsed source specification (`qparmspec_def ... for
"program"`), as the contract requires. `PauliLadderSources` additionally discharges that premise
for all four programs from the existing `Examples/<Rung>/Proof.lean` theorems by pinning the
actual source execution to the command those theorems are stated about; the resulting
`*_program` theorems have no semantic hypothesis at all. The compiler endpoints are unchanged
by that file.

## Admission conditions

`D` is the data end and the parity wire required by the general interpreter; `dim` is the
ambient width.

| program | parameters | explicit conditions | saved row |
|---|---|---|---|
| `Pauli` | `n` | `0 < D`, `D < dim` | exact, `frame: 1` |
| `PauliSeq` | `n` | `1 < D`, `D < dim` | exact, `frame: 2` |
| `PauliLoop` | `n` | `n ≤ D`, `D < dim` | exact, `frame: n` |
| `PauliCond` | `n, cst` | `n ≤ D`, `D < dim` | upper, `frame: n` |

The `PauliCond` row is an upper bound: the actual execution emits one frame per set bit of
`cst`, and the saved row reserves `n`. No exact count is claimed for it. Each file also carries a
`positive_admission` witness at which the parsed source precondition and all generated compiler
conditions hold; the `93` witness (`n = 4`, `cst = 5`) exercises both branch polarities.

## Approximation

All four sources and targets are exact. The producer's draft is `isExact`, so the transported
compiler error is literally zero, and the saved rows carry `synthEps: 0`. No nonzero error is
introduced or discarded.

## Coverage accounting

This adds **four** complete canonical Example program endpoints to DJ, Grover, PauliCall and
Lookup: **eight**, conditional on the proved input specs and explicit VM admission (for these
four, the input spec premise is also discharged). They are deliberately small pure-frame
programs; they were chosen because the existing producer path covers their leaf, sequence,
loop and parameter-branch shapes without a gadget call, so the transfer is mechanical reuse of
the `PauliCall` route. They do not certify any measurement, rotation or call-bearing program,
and whole-program coverage of the three Shor audit targets remains zero.

The aggregate `PauliLadderPrograms.lean` includes the four new endpoints, the source discharge,
and the prior DJ/Grover/PauliCall/Lookup endpoints with the accumulated Lookup compiler work up to
`LookupWholeAdmission`. Build/source-manifest validation is recorded separately in
`PauliLadderProgramsEvidence/`.

## Concurrent change: the Gidney readout chain is not re-validated here

While this milestone was being built, another session edited
`Audit/Gidney2025/Gidney2025.prog` (2026-09-11, local 17:59): the `mxDescending` spec gained a
second binder `∀ mr < 2^W`, both readout specs now `assume` an explicit `|0⟩_q[cb, cb+W)` record
band, and `mxDescending`'s `outcomes` changed from `none` to `Pr[c[cb, cb+W) = mr] = 1/2^W`. The
saved `Gidney2025.qppm` was not regenerated, so `GidneyReadoutSpecs.preserved_fields`
(target columns equal source columns) is now false as stated and that module fails to build;
every retained Gidney readout module above it (`GidneyReadoutRows`, `…Outcomes`, `…Placed*`,
`…Call*`, `GidneyRetainedAdmission`) is therefore unbuildable until the artifact is regenerated
and those pins are redone by the owner of that lane. This milestone's aggregate and validator
list exclude exactly that chain (19 modules) and keep every other module of the previous
`lookup-complete-program` list. Nothing in this directory's Gidney modules was edited here.

## Validation

Final validation on 2026-09-12 UTC passed: `PauliLadderPrograms` built with **9,296 jobs**; the
validator accepted all **695 tracked declarations** of the `pauli-ladder-programs` module list,
including the **78 newly added declarations** (14 + 14 + 15 + 15 in the four endpoint files and 20
in `PauliLadderSources`), with no missing/rejected exports or unrecorded target inputs; **21 audit
tests pass**. The source check at `2026-09-12T03:45:49Z` matched all **1,122 inputs** (1,071 Lean
modules, 51 literal source/spec files, 58 stamped readers); validation succeeded at
`2026-09-12T03:46:34Z`. The 110 declarations of the excluded Gidney readout chain are not
re-validated here. `Initial.build.log` through `Fourth.build.log` record the earlier builds: the
first exposed the Gidney breakage and the two straight-line proof shapes, the second a tactic
layout error, the third passed with hedged fallbacks, the fourth a cleanup regression on the
gate-check form; the final `ReusableCompilation.build.log` is the validated build.
