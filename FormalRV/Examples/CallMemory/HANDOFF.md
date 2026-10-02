# Canonical system resource proof continuation

## Mixed calls, loops, and caller system calls

`../MixedSystemCalls/README.md` documents three concrete mixed programs. An outer loop calls
`checkedPair`, whose inner loop calls `probe` and then uses its decoded syndrome. Concurrent
caller instructions prepare a magic output, produce it, explicitly release factory workspace,
route/measure/release the output, decode, and update the other data qubit's frame. The caller's
two-data-qubit join starts only after gadget return. Two or three iterations still peak at six
qubits because every private allocation is released.

The two-iteration fast schedule takes 23800 ns at 40 bits/us classical bandwidth. Moving its
caller frame update after gadget return reduces required bandwidth to 21 bits/us and takes
23900 ns. Three fast iterations take 35700 ns. Every program has a complete canonical text
certificate with all source companions; this exercises mixed source admission, not automatic
mixed-plan proof synthesis.

`PersistentFootprint.lean` adds three general rules proving that persistent inputs and an
instruction's occupied operands/workspace must coexist. Applied to these files, they give a
five-qubit floor for every independently admitted retiming. Existing factory-work rules give
10000/15000 ns floors from two/three jobs on one slot. These are genuine universal lower bounds,
not equalities with emitted upper budgets, and are not claimed tight.

Run `python -m ftq_vm.audit_mixed_calls --lean --report PATH`. The scoped report is
`MIXED_CALLS_AUDIT.json`; require PASS and matching source hashes. It checks three positive
programs, ten invalid controls, fresh cleanliness gates, and all Python regressions. No OCaml
compiler implementation or legacy aggregate-idle admission changed in this extension.
The checkpoint passed 44 example/control declarations, three generic rules, and 130 Python
tests; all 270 recorded hashes were rechecked after the run.

## Nested composition and explicit maintenance extension

The current extension is documented in `../IdleMaintenance/README.md`. Its audit entry point is
`python -m ftq_vm.audit_composition --lean --report PATH`; use `COMPOSITION_AUDIT.json` only when
PASS and all recorded source hashes still match. It does not replace historical aggregate counts.
The fresh checkpoint passed 20 generic rules, 47 example/control declarations, four positive
programs, seven negative controls, and 126 Python tests; all 266 recorded hashes were rechecked.
The separate `composition-compiler.log` records 26 passing scheduler fixtures.

`ProtocolFraming` and `ProtocolInterleaving` now construct canonical protocol executions alongside
the existing lifetime rules. Separation includes complete quantum footprints and classical record
identities; foreign route invalidation and record readiness are proved explicitly. `ExecutionComposition`
composes both interpreters sequentially or in any chronological weave. `ChronologicalMerge` constructs
such a weave from sorted local traces, preserving every occurrence. `ExecutionIterations` handles any
finite iteration count with exact returned leases, records, routes, and historical peak.

`ComposedSourceResources.Certificate` binds the composed text resource result to mandatory source
completion, ownership, and recursive memory/service companions. Its conclusions expose physical
and reserved service capacity, authored upper bounds, and nested event completion. The maintenance
composition example constructs its global lifetime/protocol runs from separately checked rounds;
it supplies no checked global run premise. This is a reusable sequential/parallel composition path,
not automatic synthesis of every mixed nested event plan from `SourceServices.Layout/Trips`.

Four positive `.sysprog` cases implement explicit decoded XXXX/ZZZZ maintenance: one round,
three rounds, two nested concurrent calls, and staggered calls. Hand costs are respectively
5 / 11700 ns, 5 / 35100 ns, 10 / 23400 ns, and 10 / 25400 ns (qubits / time).
Seven invalid controls exercise protocol, release, ownership, and decoder reservations. In the
staggered case actual decoder jobs never overlap but opaque decoder reservations do; admitting
it on a one-decoder machine would break the caller boundary. The control is rejected by both
the VM and the Lean checker with the required source companions.

These examples establish resource/protocol admission of finite physical maintenance circuits.
They do not prove logical error rates, quantum-state correctness, automatic idle coverage, or
compiler-wide admission of legacy count-only `idle_extract`. No compiler implementation changed
in this extension. Keep those opaque paths fail closed until explicit operands/operations exist.

## Machine-parameter extension

`PARAMETERS_AUDIT.json` is PASS with 239 clean example/control declarations, seven new generic
bandwidth rules, and 121 Python tests. The scheduler regression also passed all 26 existing cases
(`parameters-compiler.log`). These counts describe this extension, not a new aggregate of old reports.

The focused suite is `FormalRV/Examples/MachineParameters`: 25 hand-authored positive files and
25 single-parameter controls cover all 15 current machine fields. Bandwidth cases cover variable
payloads, sub-microsecond durations, conservative rounding, overlap, and adjacent intervals.
`BandwidthVolume.lean` adds seven general rules using the existing machine weights: payload/work
coverage, volume invariance, and a lower bound for every independently admitted retiming.
`Proofs.lean` checks exact time/qubit observations, all services over every interval, and 13
payload-volume bounds. `Controls.lean` checks both acceptance and rejection through the same
canonical physical/protocol checker. No VM output is a Lean premise.

Run `python -m ftq_vm.audit_parameters --lean --report PATH`. The resulting report must say PASS
with matching current source hashes before being used as evidence. See the suite README for
manual calculations and the continuous-service / batch-readiness distinction. This is a scoped
extension; it does not close the source/protocol obligations below.

## Previous caller checkpoint

CALLER_VALIDATION.json is PASS: 91 text examples, 1,062 mandatory clean example declarations,
114 Python tests (91 VM plus 23 specification tests), and 26 fresh scheduler fixtures. The extension
adds nine generic entry/caller rules and 32 example declarations. At that checkpoint, affected audits reconciled
against its recorded source hashes; revalidate them before combining old and new counts. Compiler provenance tracks the actual Dune resource_schedule target:
its module, test/build declarations, and formalrv_compile library sources. The concurrently edited
lean_export_tests executable is a separate target. No compiler implementation was changed here.

## Current trust boundary

ResourceCertificateCommand reads the actual `.sysprog`. Its certificate requires canonical
physical lifetime/protocol admission plus source completion, full-call ownership, service and
memory companions. VM observations are independent audit evidence, never Lean premises.
All supported machine constraints must pass; missing service contracts are not silently admitted.
Do not remove the expanded physical/protocol checker until a general compositional theorem
supplies the same conclusion. Quantum-state correctness is a separate outstanding obligation.

Machine parameters have explicit units. QEC cycle time is derived, not an independent cycle_ns
parameter. Factory workspace belongs in its gadget/factory contract, not a factory_tiles machine
parameter. Allocation preparation, classical traffic, and routing consume their declared shared
bandwidth during their operation intervals. Releases are explicit, including factory workspace.

## Reuse these proof paths

- SourceCompletion accounts for primitive completion, every loop trip, nested return, and named
  upper budgets. SourceOwnership excludes overlapping complete quantum footprints.
- SourceServices.Layout carries canonical CallLifetimeContract storage certificates, recursive
  CallMemory certificates, physical-peak dominance, exact outputs, and six service reservations.
  Service groups charge whole-call gates, factories, decoders, classical/routing/ancilla bandwidth.
  Nested groups do not double-count children, and callers cannot inspect a gadget's idle gaps.
- CallMemory keeps borrowed leases in its outside ledger once, locks them until return, and reserves
  each active call's private peak over the whole call. Full private identity sets govern exclusion;
  private peak, not the union of reused names, governs capacity. Outputs transfer to caller ownership.
- CallLifetimeContract and CallBorrowedPreservation establish canonical local execution, no borrowed
  release, readiness at return, exact outputs, and the bounded private complement at every prefix.
- LifetimeFraming and LifetimeInterleaving construct actual canonical executions with foreign leases
  and any chronological weave of disjoint complete footprints. Global execution is not a premise.
- LifetimeReadiness, LifetimeLeaseRefinement, and CallLeaseRefinement reuse the local proof for actual
  input readiness, arbitrary input order, and caller history. Private outputs keep exact identities.
- CallMemoryRefinement.LocalSnapshot supplies bounded local/private state. CallMemoryReturn.ReadySnapshot
  partitions actual global ownership into outside leases plus active private leases and relates
  actual outside readiness to the conservative reservation ledger. Snapshot.live_bound derives
  physical capacity from opaque demand; never assume the desired global resource bound.
- CallMemorySeparation derives unique active IDs and disjoint complete footprints from canonical
  admission. CallBorrowedLocks derives the exact busyUntil = call.finish invariant for active inputs.
- CallBorrowedView.Agrees records actual borrowed leases, including readiness. CoversPrivate records
  that each active private identity lies in its reserved footprint. internal_step reconstructs the
  physical partition and actual global step from a local step and whole-call separation.
- CallInternalSnapshot.update and step_preserves construct each internal successor, update actual
  borrowed readiness, preserve other views, and bound the new peak by prior peak and opaque demand.
  source_step_obligations derives allocation scope, no borrowed release, and windows from the callee.
- CallBoundaryCoherence preserves Agrees/CoversPrivate through entry and return at any frame position.
  Outputs cannot enter another active borrowed filter. Return changes ownership without reallocating
  output qubits or erasing the historical physical peak.

## Gaps closed in the current extension

CallBorrowedView.entry_view_exact exposes the actual lease view, input permutation, readiness,
clock, exact initial local peak, and live count. The old entry_view signature and docstring remain
unchanged and delegate to this stronger theorem. The previous missing local-space sanity premise
is now derived; LocalSnapshot alone still must not be assumed to imply live.length <= peak.

CallEntryExecution.enter_prefixes constructs entry and every actual body prefix from the existing
callee certificate. It uses exact entry space/readiness and preserves the caller's physical ledger.
The caller supplies matching source inputs/start and chronology, not initial zero readiness or an
unproved local-peak lower bound. The callee's own certificate still supplies its body/window budget.

CallCallerSnapshot transfers accepted reservation-ledger instructions to actual more-ready leases.
step_more_ready and advance_more_ready preserve keyed readiness under allocation, use, and release.
private_untouched follows from canonical unprotected admission and the active private coverage.
step_preserves constructs the physical caller step, unchanged active frames, coherent readiness
views, canonical separation/locks, and a bound retaining physical history. run_preserves constructs
an arbitrary chronological caller segment with no intermediate physical snapshot witnesses.

These are lemmas about the existing Lifetimes and CallMemory semantics, not another interpreter.

## Text examples and evidence

CallReadiness.two_calls constructs six interleaved internal updates and both returns. CallBoundary
checks first/last-frame return with nonempty ancilla/magic outputs; factory workspace is released.
CallerExecution adds caller allocation/use/release while a gadget holds borrowed/private qubits.
Its examples construct the whole caller segment, an internal release, return, and the final caller
instruction, then relate the construction to the complete sorted source trace and bound its peak.
The incoming source prefix/snapshot is concretely checked; arbitrary nested trace construction is
not already established by these examples.

Hand results: active_private is 4 qubits / 4,100 ns. historical_peak is 7 qubits / 5,100 ns; its prior
five-ancilla allocation is released before entry, and a data gate finishes exactly at entry. Local
callee peak remains two while the actual borrowed readiness is nonzero and global history is seven.

Use ftq_vm.audit for the eleven existing suites. For the scoped extensions use:

    python -m ftq_vm.audit_boundary --suite CallerExecution --lean --report PATH
    python -m ftq_vm.audit_boundary --lean --report PATH

The shared auditor requires fresh elaboration, mandatory cleanliness gates, before/after source
hashes, and the local Lean import closure. It runs the independent VM and Python regressions.
validate_caller_reports.py reconciles the fresh CALLER_{LEASETRANSFER,CALLRETURN,CALLREADINESS}
reports, the unchanged eight INTERNAL suite reports, and CALLER_{BOUNDARY,EXECUTION}_AUDIT.json.
CALLER_VALIDATION.json is authoritative only when PASS with all recorded current hashes matching.
Earlier MEMORY/REFINEMENT/SEPARATION/INTERNAL/BOUNDARY aggregate reports describe older checkpoints.

## Next obligations

1. `MixedSourcePlan.build` now constructs a source-indexed nested tree, and source determinism ties
   its primitive erasure to SourceServices admission. See
   [source-plan checks](../MixedSystemCalls/SOURCE_PLANS.md). Lift the per-event rules to these
   arbitrary generated plans. `CallLocalProgress` and `CallMixedExecution.Plan.execute` now construct
   all physical snapshots from local contracts and an explicit ordering/admission plan, without
   supplied intermediate global runs. Three parsed-text examples instantiate that induction.
   `CallSourceContracts.layout_contracts` recovers the per-occurrence source contracts. Automatic
   assembly of the ordering plan and mixed protocol construction remain open; see `MIXED_PLAN_NEXT.md`.
   Entry precedes its own first instruction. Internal release at a return time precedes that return,
   and return precedes caller reuse at the same time. A flat return-before-all-primitives rank is wrong.
   Keep immediate-child/private ownership separate from actual nested execution; reuse recursive
   storage/memory proofs instead of recertifying a fake flat local memory summary.
2. Integrate the new protocol framing/interleaving rules into automatically constructed mixed
   source event plans. Sequential, finite iteration, and disjoint parallel composition are proved;
   arbitrary entry/return/caller execution synthesis remains to be connected to the generated plan.
3. The R2 count-only emission paths have now been replaced with addressed, code-derived primitive
   maintenance circuits. See [CompiledMaintenance](../CompiledMaintenance/README.md) for six
   regenerated VM/Lean fixtures, source-stabilizer recognition, symbolic allocation/return, and
   structural parameter-scope rules. The earlier COMPILED_MAINTENANCE_AUDIT.json checkpoint passed
   six VM cases, 135 Python tests, and 67 clean declarations. Continuous idle coverage, conditional
   ownership joins, and relocation of inherited encoded allocations still need general contracts;
   the compiler refuses the unsupported ownership cases. Legacy manually authored idle opcodes
   remain outside strict admission. Existing older artifacts have not all been regenerated.
   The newer SOURCE_PLAN_SSA_AUDIT.json checkpoint passed 17 VM cases, 139 Python tests, and 175
   clean declarations with stable source hashes. It adds all-count extraction SSA, the zero-round
   decoder fix, generated nested plans, and the equal-time nested-return regression.
4. Extend symbolic/guarded CFG scheduling and general source-derived lower bounds. Lower bounds must
   quantify over every admissible schedule and use unavoidable work/dependencies/capacities. Never
   use printed starts, loop periods, gadget spans, or runtime upper specs as unavoidable work.
5. Complete larger DJ/Shor certificates and universal compiler quantum correctness separately.

The unchanged OCaml scheduler tries three finite list priorities and selects its best candidate.
It checks dependencies, all six service capacities, full-call exclusion, and recursive private peak.
There are 26 checked fixtures and eight small matching universal lower/upper proofs. This is not a
universal optimizer theorem. A concrete admitted parallel schedule suffices for an upper certificate.
The latest large specification inventory is historical and not admission: 303 gadget profiles were
incomplete. Recompute inventory before quoting repository-wide counts; do not equate declaration
coverage with complete DJ/Shor admission.

Other agents share this dirty repository. Preserve unrelated edits; do not stage, clean, or commit
as part of validation. Keep standard-axiom #verify_clean checks and avoid native_decide/placeholder
proofs. goal_complete remains false until the remaining source/protocol/algorithm obligations close.

Latest validation: `MIXED_EXECUTION_VALIDATION.json` reconciles 18 VM cases, 139 Python tests,
211 fresh clean Lean declarations, and 12 reproduced artifacts. All non-compiler inputs agree
between the fresh Lean phase and the later stable compiler/VM phase. The original whole-tree
Lean audit remains marked `FAIL` because `rules1.ml` and `compiler/test/dune` changed during it;
do not erase that provenance or describe it as one stable snapshot. The forced OCaml suite passed
after correcting the overflow fixture to `measure Z data[0]`. A separate bounded-loop control
compiled, while the oversized loop produced an explicit arithmetic-overflow refusal.
