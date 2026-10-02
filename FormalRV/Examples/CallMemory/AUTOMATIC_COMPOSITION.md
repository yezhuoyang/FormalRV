# Automatic composition checkpoint, 2026-09-08

Later interface inference and scaling work is recorded in [SCALABLE_INTERFACES.md](SCALABLE_INTERFACES.md).
The audit records below describe this earlier checkpoint, not that later source snapshot.

`SourceServices.Registry` now retains each immediate source occurrence's actual storage and nested
memory certificates in `Type`. The existing admission traversal constructs it; no weaker admission
path, classical choice, or hand-written lookup is needed.

`CallPlanAssembly.entries_exact` connects that registry to the admitted operations/actions.
`schedule_exact` preserves every operation. `assembleSource` generates events, checks each owner's
next certified instruction and canonical reservation transitions, and builds the existing
`CallMixedExecution.Plan`. `source_execution` constructs physical execution with both the machine
qubit limit and program budget. Nested reservations remain inside the immediate parent's contract.
The builder refuses unsupported ordering rather than silently reordering a callee certificate.

`CallMemory/Automatic.lean` exercises overlapping non-head callees, caller activity, nested
release/return/reuse and repeated loop calls without hand-written plan constructors. Negative
controls reject insufficient capacity and unowned internal instructions.

`MixedProtocolExecution.Plan.execute` constructs protocol execution from local continuations and
exact token transfers. Records retain readiness/decoded fields; routes cannot disappear at a
boundary. `weave` constructs the plan for a physical order. `prepareRoutes` transfers invalidated
foreign route tokens into the acting scope and re-certifies affected local continuations. A future
dependency on the removed route causes refusal. This fixes stale caller routes in repeated loops.

`MixedSystemCalls/AutomaticComposition.lean` constructs complete `VerifiedResources` certificates
for `mixed_two.sysprog` and `mixed_three.sysprog` from these local rules. All machine services use
existing source admission. No global lifetime/protocol run is a premise of the construction.
Concrete completions are 23800 and 35700 ns with at most 6 qubits.

`MixedSystemCalls/ClassicalReturn.lean` proves a nonempty interface: a callee returns a record
decoded at 3000 ns and the caller consumes it then. The record cannot be dropped by a transfer.
The independent VM reports 3050 ns and one qubit.

Compiler fixes:

- `Rules2.maintenance_window` trims symbolic excluded endpoints without changing the positive
  loop pitch or removing active interior blocks. The known `n=1, base=0` times in `LoopMerge`
  and `GadgetLoop` fall from 240150 to 125950 ns; peak space remains 26 qubits. Regenerated
  text preserves existing authored machine/gadget/program resource assumptions.
- Maintenance used `CSyn` writes with `CSeam` decoder reads. Enclosing-loop relocation separated
  producers from consumers. Both now use the compiler-owned record namespace.
- Gadget text omitted address frames applied implicitly by the OCaml SSA walk. Export now writes
  physical, syndrome and classical bases explicitly, composes nested call bases, and adjusts
  gadget bounds. Repeated calls have fresh physical allocations and records.
- A finite comparison checks 24 witnesses of both programs, preserving opcodes, data operands
  and traffic shapes. Private/record addresses are intentionally repaired. Fourteen old executions
  fail VM checks; all 24 repaired executions pass. A separate 5832-instance control checks endpoint
  trimming with aliases and out-of-range exclusions. These are not universal refinement proofs.

Remaining obligations:

1. Universal correctness of every OCaml QEC lowering rule, including complete signed/non-CSS
   channel semantics, logical measurement/surgery/injection, and emitted-text linkage.
2. Connecting the general SSA frame laws to every allocator, guard, recursive/conditional call
   rule, and the complete exported ABI. All-round extraction proofs and finite regressions are
   narrower than universal compiler SSA preservation.
3. Automatically extracting arbitrary nonempty classical call interfaces. The general transfer
   rule is proved and the decoded-return example uses it; the two automatic mixed-loop examples
   start local protocols with empty incoming records. Never manufacture ready inputs.
4. Optimizing interior maintenance holes and broader schedules. Endpoint trimming closes the
   identified witness gap, not global optimality. All-schedule lower bounds remain separate
   CFG/work/dependency obligations, independent of the emitted upper schedule.
5. Guards/open tables/recursive programs outside current finite admission need a sound adapter.
   A failing optional builder is a refusal, not a proof about those programs.

The reconciled checkpoint is
`compiler/_scratch/resource-review/AUTOMATIC_COMPOSITION_VALIDATION.json`: **PASS**, with 20 VM
cases, 144 Python tests, 271 clean declarations from 21 freshly elaborated Lean roots, and 12
byte-identical regenerated compiler artifacts. The forced OCaml suite also passed; its log and
exit status are `automatic-composition-compiler-tests.log` and
`automatic-composition-compiler-tests.exit` in the same directory.

The original `AUTOMATIC_COMPOSITION_AUDIT.json` remains **FAIL** because concurrent edits changed
`compiler/lib/rules1.ml` and `compiler/test/dune` during the audit. Every command and Lean check
in that report succeeded. A subsequent stable `AUTOMATIC_COMPOSITION_RUNTIME_AUDIT.json` passed.
`validate_automatic_composition.py` checks that all non-compiler proof inputs agree between those
phases, regenerated artifacts agree, and the final recorded source hashes match the checkout.
This preserves the failed snapshot rather than relabeling it as a successful single-snapshot run.
Older mixed-execution checkpoints predate these changes. None of these audits establishes the
remaining universal compiler refinement obligations listed above.
