# Remaining source/protocol connection

**Historical checklist.** Automatic ordering-plan assembly and general local protocol composition
have since been implemented. Read [AUTOMATIC_COMPOSITION.md](AUTOMATIC_COMPOSITION.md) for the current
proof boundary, examples, compiler fixes, validation and remaining universal obligations.

The physical construction in items 3–6 and the memory part of item 8 below are now implemented:

- `CallLocalProgress.Entry` records actual input readiness and an exact local entry peak.
  `snapshot_exists` constructs the exact canonical local ledger for any certified prefix.
  `Progress.next`, `covered`, and `finished` derive the next step, private allocation scope, and
  exact returned output leases. `enter_progress`, `global_next`, and `global_return` reuse the
  existing canonical boundary/snapshot rules without caller-supplied successor ledgers.
- `CallMixedExecution.Plan.execute` inducts over arbitrarily many entries, caller/internal steps,
  and returns. The plan contains local instruction order, accepted `CallMemory.step` transitions,
  abstract reservation bounds, and time comparisons. No intermediate physical state is an input.
  `Plan.from_initial` constructs the whole canonical physical run, peak bound, and final ownership.
- `CallSourceContracts.layout_contracts` recovers each immediate callee contract from an arbitrary
  `SourceServices.Layout`. Its positional `Forall₂` association retains separate loop/call
  occurrences, exact operations, time windows, budgets, and nested memory certificates.
- `MixedSystemCalls/ConstructedExecution.lean`, `CallerExecution/Constructed.lean`, and
  `CallMemory/Constructed.lean` apply the general induction to actual parsed text. They cover nested
  release/return/reuse, caller allocations while a callee is active, and overlapping callees with
  a non-head active frame stepping. These construction theorems supply no global physical run.

The remaining adapter must construct `CallMixedExecution.Plan` from the generated source schedule,
using the recovered contract association. The three examples currently assemble this ordering
proof with constructors. General protocol composition is still separate: the new induction proves
physical memory safety, not decoding, records, route capabilities, or the whole resource certificate.
Its clock is the last physical instruction start, not the program completion time. Source completion
and all machine service constraints continue to use the existing independent admission framework.

`layout_contracts` is an existence theorem in `Prop`, not an executable registry extraction.
An executable adapter should retain the same certificates produced by `SourceServices.compile`
as data, or use a separately justified proof-only choice. It must not recertify a flattened body
with a weaker memory summary merely to make the adapter compute. Keep the canonical primitive
order for each owner: a permutation of the body's instructions does not justify its local run.

The original integration checklist follows; the completed pieces above should be reused.

The source-tree construction is now executable in `QParamSpecSys/MixedSourcePlan.lean`.
`Block.layout` retains exact source call boundaries and all loop trips. `layout_erase` reuses
`Materialize.Expands`; `matches_admission` uses source determinism to match the existing admitted
service groups. `Tree.schedule` generates mixed events with scoped call identities. Its general
permutation theorem preserves every primitive. The current examples check global execution;
the separate construction examples now derive physical execution using local certificates.

The final adapter should take a source service certificate, its generated plan, and explicit local
ordering/interface obligations. Its conclusion should construct canonical lifetime and protocol
runs and bound the physical peak by the admitted reservation peak. No intermediate physical
ledger, global run, or desired global peak bound should be a premise.

1. Recover each immediate callee's storage certificate, nested `CallMemory.Certificate`,
   `physicalBound`, and exact outputs from `SourceServices.Layout/Trips`. Preserve the association
   with its source occurrence. Do not treat a nested descendant as another simultaneous global
   memory frame: it belongs inside its parent's local proof and reservation.
2. Relate each owner's primitive projection to its certified local instruction order. A mere
   permutation is insufficient for either protocol or quantum refinement. Boundary-aware sorting
   can move equal-time operations; prove projection equality where it holds, otherwise supply an
   existing verified independence/commutation rule. Do not silently replace the callee certificate
   by a new unproved run of its reordered body.
3. Implemented by `CallLocalProgress` and `CallMixedExecution`. Start from canonical data ownership.
   The underlying rules use `CallEntryExecution.enter_prefixes` and
   `CallBorrowedView.entry_view_exact` to construct the actual entry view, exact initial local peak,
   and every actual/reference callee prefix. Record progress for each active callee. Borrowed
   readiness may differ from the conservative reservation ledger; keep that distinction.
4. Implemented by `Progress.global_next`. At an internal event, obtain the next local step from the
   callee's remaining certified suffix.
   `CallInternalSnapshot.source_step_obligations` supplies private allocation scope, no borrowed
   release, and the completion window. `step_preserves` constructs the global successor. Preserve
   global historical peak independently of the local peak used by the frame.
5. Implemented in `Plan.execute`. At a caller event, use `CallCallerSnapshot.step_preserves`.
   Canonical
   reservation admission supplies exclusion from all active complete quantum footprints.
6. Implemented by `Progress.global_return`. At return, prove the callee suffix is empty and use
   the exact private outputs from the local
   certificate. Apply `ReadySnapshot.leave` and `leave_coherent`; return transfers ownership and
   does not allocate outputs again. The 1000 ns release/inner-return/outer-return/caller-use example
   is the required ordering regression. Empty calls must still retain their boundary events.
7. Thread protocol state alongside the physical construction. Reuse `ProtocolFraming` and
   `ProtocolInterleaving`; classical inputs, syndrome readiness, decoding, routes, and outputs
   cannot disappear merely because the quantum memory frame was proved. Check whether each
   interface requires separation or explicitly supports a shared read-only classical record.
8. Induct over the complete mixed plan, deriving every intermediate snapshot. Close with the
   existing `ExecutionComposition.verified`/`ComposedSourceResources` boundary and source completion.
   Finite VM and kernel evaluations remain independent tests, rather than premises replacing this
   induction.

Separate outstanding work: connect the general `SSAFrames` namespace rules to every compiler
allocator/guard/call rule; establish complete QEC-to-system quantum/channel refinement, including
signed and non-CSS checks and all logical-measurement/surgery cases. The all-round-count extraction
address proof is source-bound, but does not imply these universal statements.

During the current validation another process regenerated `QParamPPM/LoopMerge.sysprog` and
`GadgetLoop.sysprog`. At witness `n=1, base=0`, their symbolic schedules conservatively retain
two 57,100 ns family-maintenance windows even though protected-parent guards skip those bodies.
The VM regression now derives the 240,150 ns expected upper time from merge preparation, parent
extractions, reserved windows, decoding, split measurement, and frame update. Removing this idle
slack is an optimization obligation; these upper times are not unavoidable work or lower bounds.
