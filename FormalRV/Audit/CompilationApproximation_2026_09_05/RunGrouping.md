# Checked regrouping across mixed sequence boundaries

This continuation removes a source-association obstacle in the shared obligation generator.
The compiler carries pending rotations across `.seq` nodes. Previously the proof generator
could close the two children independently, producing different resources and an unprovable
allocator comparison. `SourceRunGrouping.normalize` now groups adjacent coherent operations
before that split. It changes only sequence nodes; parameters, loop bodies, branches,
measurements and gadget calls remain intact at this step. Recursive production handles their
bodies through the existing structural rules.

`SourceSequenceAssociation.Shape` is syntactic certificate data. Its Boolean checker verifies
the fuel-stability premises using the existing `QParam.groundAfter`. `Shape.sound` proves both
execution equality and preservation of source qubit freshness. This extra fuel check matters:
source elaboration spends fuel at sequence nodes, so bare associativity is insufficient.
`SourceRunGrouping.preserves_structure` also proves equality of the ordered non-sequence
nodes, keeping their complete binders, parameters, call arguments and bodies.

`SourceSequenceAssociation.packet` transfers the resulting packet back to the original source
syntax. It preserves the compiler error, all three amplification bounds, the fresh-resource
interval, and the local applied-frame contract. `ProductionDraft.reassociate` and
`ScopedPacketProducer.Checked.reassociate` expose only the generated syntax/fuel checks.
Clients do not supply a quantum equivalence or a manually assembled reassociation tree.
`ProductionFrontend.buildDraft` constructs that tree internally when grouping changes syntax.
The shared `qppm_and_true` helper splits reduced gate checks while retaining their original
decision procedures; resulting arithmetic proofs are still checked by Lean's kernel.

The large corpus reflections now live in `ConstPrepData` and `PowerProductData`, which import
the parsers independently of the producer. Editing compiler proofs therefore reuses their
cached source/target declarations. The external-input digest still invalidates those caches
when a `.prog` or `.qppm` input changes. Existing declaration and theorem names are preserved.

The compiler and scoper still run on the original source. `AllocatedAssociation` separately
handles different target parentheses and explicit `nop` statements after scoping. Its proof
inverts the real allocator and preserves both final cursor fields and the represented channel.
Loop, branch, conditional and placement bodies are opaque atoms to this rule. A successful
comparison cannot change any operation, operand, control or record binding. `finishDraft`
tries this rule before the existing renderer normalization, avoiding unnecessary body rewrites.

`ProductionAssociatedArtifact` also connects this rule to saved files. Its checker runs the
actual saved library/program synthesis and scoping, then builds the syntactic association
certificate against the generated scoped output. The allocator proof derives the channel
equality. Shared exact-source and approximate-source endpoints transport the emitted spec
without an external semantic-equivalence premise. The older strict allocated-circuit-equality
endpoint remains available. The distinct printed-measurement channel rule remains separate work.

The producer's final allocator comparison is retained. A normalized program is not accepted
solely because its independent compilation succeeds. The saved association path additionally
requires a successful syntactic relation to the generated output, whose successful allocation
follows from the compiler certificate. Inherited source error is still multiplied by an explicit
continuity bound and added to compiler error.

The producer bypasses association-certificate construction when the target syntax already
matches; the ordinary allocator comparison still runs. The existing saved `nparH` proof now
pins the compiler output using `stage.compilation` and separates scalar resource intervals
from spec transport, avoiding repeated reduction of the generated certificate.

## Regressions and scope

- `GeneratedMixedRuns`: symbolic-address S-gate pairs before, after and between measurements;
  the actual compiler merges each pair to a Pauli frame and uses zero preparation sites.
  The two-measurement witness uses distinct logical records. Too little source fuel is rejected.
- `GeneratedMixedApproximation`: a regrouped exact prefix followed by a parametric truncated
  rotation loop, with the explicit sum `sum i<n, 2*pi/2^(k+i)`.
- `GeneratedTargetAssociation`: a three-measurement example whose actual target needs
  reassociation; all generated conditions and its zero-error compilation theorem are proved
  parametrically. Changing a retained record or a loop body is rejected by the syntax check.
- `GeneratedSavedAssociation`: saved targets with additional no-ops have different allocated
  circuit syntax, yet the checked association transports the same retained measurements and
  parametric nonzero error sum. Changed records and unresolved saved calls are rejected.
- `PowerProductGrouping`: parsed `powerProduct` bodies from all three Shor audits, checked
  parameter headers, and the same parametric source-regrouping theorem. This certifies the
  regrouping step for those bodies; it does not discharge their nested-loop allocation or
  saved target specification rows.

**Passed at 2026-09-08 06:10:06 UTC:** 9,125 aggregate jobs, all 92 milestone exports accepted
with standard axioms only, and all 912 actual target inputs matched the checkout and private
snapshot. The broader manifest contains 1,965 inputs. Its only checkout mismatch is
`Audit/CainXu2026/HoarePreparationModExp.lean`, which changed during the build and is outside
the target dependency closure. The report explicitly retains that mismatch; the broader
snapshot is not claimed fully unchanged. No target-input mismatch was waived.

Reproduce the verification with `snapshot_reusable.py <private-directory>`, a private
`lake --no-cache --rehash build FormalRV.Audit.CompilationApproximation_2026_09_05.ReusableCompilation`,
then `snapshot_reusable.py --verify` and `validate_checked_calls.py --milestone run-grouping`.
The latter checks the actual target closure and axiom-guard exports; the former also reports
changes in the broader snapshot. Results are in `RunGrouping.validation.json` and
`ReusableCompilation.source-check.json`.

The previous successful milestone is preserved in `ReusableCompilation.before-run-grouping.*`
and `CorpusDispatch.before-run-grouping.validation.json`. The first source-regrouping aggregate
passed 9,119 jobs. Later target-association attempts exposed an incomplete frontend helper
proof and then the `nparH` elaboration timeout; their logs are preserved as
`ReusableCompilation.run-grouping-target-phase1.*` and
`ReusableCompilation.run-grouping-nparH-timeout.*`. Both were fixed before the final passing build.

Remaining work includes synthesis inside a merged run, retained classical-control invariants,
descending/embedding dispatch, reverse/control prepasses, the saved `.measP` channel bridge,
automatic symbolic error ceilings and complete saved-spec-column proofs. Full Examples/Shor
coverage is not claimed by this change.
