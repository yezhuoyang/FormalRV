import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorSourceRow
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorClauseTransfer
import FormalRV.Audit.CompilationApproximation_2026_09_05.EmbedProducerWitness
import FormalRV.QParamSpecPPM.InputZeroClean
import FormalRV.QParamSpecPPM.CompileDiagnostics
import FormalRV.Audit.CompilationApproximation_2026_09_05.ProbeEmbedFrontend
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCompileStages
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorStatements
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorDraft

/-! Aggregate for the `Shor` program contract work.

⚠ The lakefile has no glob: a module nothing imports is never compiled, so a proof that is not
reachable from an aggregate is not checked by anything. This file exists to make the three Shor
modules reachable, and it adds no proof of its own.

What is under it, and what is NOT:

* `ShorSourceRow` — the SOURCE half. Both parsed columns of `Audit/Vanilla/Shor.prog`, the
  quantum row and the outcome row, from the single `PendingCompiler.SourceAt` premise a compiler
  endpoint supplies, at the block's own context. Anti-vacuity is carried three ways.
* `ShorClauseTransfer` — the target's CLAUSE TEXT. Every semantic clause of the saved
  `Examples/Shor/Shor.qppm` program block is the source's clause, the only difference being
  the compiler's printed synthesis budget, plus the idle-band cleanliness column.
* `EmbedProducerWitness` — anti-vacuity for `ScopedPacketProducer.Checked.embed`, the producer
  rule standing between the ctrl-eliminated Shor program and the production route.
* `ProbeEmbedFrontend` — the embed path end to end: `ProductionFrontend.build` drafts a program
  containing a `Circ.embed`, and separately a `for j: embed …` loop, the conditions are
  discharged, and a producer certificate is obtained. Carries its own negative control.
* `ShorCompileStages` — `Shor.prog` passes all three compiler stages the frontend depends on,
  pinned by `#guard`. Also pins the trap that made me read this wrong once: the synthesis policy
  must be applied to the gadget ENVIRONMENT as well as the program, or the scoper refuses
  `qftInv`'s parametric rotations and the refusal looks like a scoper blocker.
* `ShorStatements` — the four top-level statements of the ctrl-eliminated program, written out
  and pinned against the artifact by one `rfl`, so downstream work runs on small terms instead of
  re-reducing `elimCtrlG`.
* `ShorDraft` — every top-level statement of `Shor.prog` drafts through
  `ProductionFrontend.build`, each under 3 GB. Also records the tactic measurement: `rfl` blows up
  in the ELABORATOR where `qppm_kernel_rfl` does not.

⚠⚠ **THE TWO HALVES ARE NOT JOINED.** There is no `Generated` for Shor here and no compiled
`.qppm` execution row. The draft layer can now emit a `Circ.embed`, and Shor passes every
compiler stage, but the whole-program conditions have not been discharged and the two halves have
not been joined. Do not read this aggregate as a
proof of the compiled Shor specification. -/
