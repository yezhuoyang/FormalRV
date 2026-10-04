# Source-linked recursive admission — 2026-09-17

`NativePlanRecursion` makes the existing source recursion and multiplicity proofs mandatory
for reports exported by the actual OCaml compiler. It reuses `ReportedSourceConstruction`,
`ReportedSourceMultiplicity`, `RecursiveResourceCheck`, and the finite native plans.

Every self call must carry a rank and a recurrence report. Every ordinary call must refer to
an earlier checked body in the native plan order. The compiler's existing fixpoint provides
that order, including forward-declared helpers. `every_call`, `ordinary_decreases`, and
`self_classified` connect file acceptance to these per-call conditions. Thus an ordinary-call
cycle cannot evade the self-recursion admission requirement.

Each report is checked against the actual source gadget and its complete body. The checker
requires guarded positive rank, decreasing actual arguments, stationary resource parameters,
and a sufficient immediate-child bound, including loop multiplicity. Other gadget calls are
leaves of this self-recursion analysis; they retain their independent `NativePlanCalls`
resource checks. `selfBody_expand` proves the exact relationship to the existing source
expansion with ordinary calls delegated to a separate handler. `Certificate.body_ready` is
this relative readiness result, not a claim that all gadget bodies have already been proved
correct together. `Certificate.immediate` bounds actual source self-call visits in every
parameter environment.

The new `NativePlanArtifact.RecursionCertificate` retains the source/code/text/extraction
and finite-plan obligations and adds this admission gate. Native exports require
`recursion_checked`, `recursion_artifact_checked`, and `recursion_files_checked`.
The latter binds the checks to the current `.qppm` and `.qec` file contents.

## Evidence

All 18 existing Example plans pass the new checker; see
`compiler/_scratch/native-recursion-probe-final.log`. This is a check of the new obligation
on their saved AST/plan definitions, not a rerun of every old artifact proof.

Two full fresh artifacts are saved in `Examples/RecursionAdmission`: the actual binary
`RecursiveLoop.qppm` fixture, and `Helper.qppm`, a recursive gadget calling a forward-declared
ordinary helper. Their source parsing, selected code, target text, extraction, native plan,
recursion, and current-file checks are included in the generated proofs. Both source/target
artifact pairs regenerate identically (apart from the expected output-path replacement when
comparing temporary proof files). The earlier saved extraction example was regenerated for
the stronger exporter as well.

The audit has nine clean controls. In particular, a consistent unary numerical recurrence
and a numerically valid report with no declared recursive edges are both rejected when paired
with the actual binary source. Other controls remove the positive guard, disguise a self call
as ordinary, remove its report, or reverse the helper dependency order. These are deliberate
certificate mutations; this checkpoint does not claim the current OCaml compiler emitted them.
The native recursive-contract regression passes its historical overlap/refusal cases,
168 recurrence evaluations, second-formal rank case, and three symbolic-endpoint loop spans.

Final targeted build: `compiler/_scratch/native-recursion-final-build.log`.
Earlier failed logs preserve development/harness errors and are superseded by that final build
and `native-recursion-probe-final.log`.

## Remaining composition and a removed redundant obligation

A separate theorem about the temporary zero-width sizing probe is not required for the
resource conclusion. The final checked body, its local intervals, call reservations, and
solved frame are what matter. `RecursiveResourceCheck.LayoutCertificate.cursor` already
connects the accepted final cursor formula to the solved recurrence. `localCost` can serve
as a recurrence witness; it need not be independently trusted as the true source cost.

The remaining proof must compose the actual final placements through sequences, loop pitches,
guards, and these admitted calls, then connect those bounds to the reported resource vector.
Final cursor equality alone does not prove containment or disjointness. This checkpoint
does not assert whole-execution allocation safety, peak usage, or scheduled system resources.
Remaining implementation/profile links and the complete release matrix are also still open.
