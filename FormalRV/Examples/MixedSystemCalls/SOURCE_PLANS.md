# Source plans and parametric namespaces

`QParamSpecSys.MixedSourcePlan.build` constructs a tree directly from a system program and a
scalar witness. Calls retain their name, actual entry and return times, and recursively expanded
body; loops retain every executed trip. Its dependent result carries a `Layout` derivation for
that exact source. Erasure reuses `Materialize.Expands`, and `MaterializeDeterminism.expands_unique`
proves that the result agrees with the existing `SourceServices.Certificate` for the same input.
Neither an expanded input trace nor intermediate physical snapshots are supplied to the builder.

The event scheduler attaches distinct tree paths to call boundaries. At a call's finish time,
its remaining internal events precede its return; the completed call precedes unrelated caller
work at that timestamp. A global return-before-instruction rank does not implement this rule.
The generic permutation theorem proves that scheduling retains every primitive occurrence.

`SourcePlans.lean` constructs plans for seven parsed programs: mixed two/three iterations,
bandwidth tradeoff, active caller work, retained historical peak, parallel maintenance, and
staggered maintenance. It checks chronology, canonical physical execution, protocol completion,
and the hand-calculated resource observations. These finite global-run checks are deliberately
identified as cross-checks. They are not a universal derivation of execution from callee contracts.

`boundary_release.sysprog` isolates the equal-time boundary. At 1000 ns the sequence is:

1. Release the inner gadget's ancilla.
2. Return from `inner`.
3. Return from `outer`.
4. Let the caller use its borrowed data qubit again.

Its peak is two physical qubits, and completion is 1100 ns. `BoundaryPlan.lean` pins this order
and rejects the naive global return-first rank. The independent VM checks the same file and
rejects moving caller reuse to 999 ns or the internal release to 1001 ns.

`CompiledMaintenance/ParametricSSA.lean` separately proves uniqueness and declared bounds for
the emitted extraction schema at every natural round count. It reads actual parser expressions,
including the caller's base arguments, and uses the general nested namespace theorem `SSAFrames`.
The zero-round test exposed an unguarded empty decoder request; R2 now guards symbolic empty
record batches and emits no decoder for a statically empty batch.

Run the combined fresh audit from the repository root:

```text
python -m ftq_vm.audit_compiled_maintenance --lean --report compiler/_scratch/resource-review/MIXED_EXECUTION_AUDIT.json
```

The audit regenerates compiler artifacts, executes the independent VM, runs Python regressions,
builds local Lean dependencies, freshly elaborates the selected Lean files, and compares source
hashes before and after. The dependency build prevents direct elaboration from silently loading
stale local `.olean` files. Fresh root elaboration also re-reads the actual `.sysprog` text.

The `SOURCE_PLAN_SSA_AUDIT.json` checkpoint passed 17 VM cases, 139 Python tests, and 175 clean
Lean declarations, with no watched source changes during the run. All twelve regenerated compiler
artifacts matched the repository working copies. The forced OCaml regression suite also passed.

The new checkpoint adds `CallMixedExecution.Plan.execute`: a general mixed physical execution
construction from local contracts and an ordering/admission plan. `CallLocalProgress` derives
successor local states and returned leases, and `CallSourceContracts.layout_contracts` recovers
contracts from arbitrary admitted source layouts. The nested boundary, active caller, and
overlapping call examples now instantiate the construction without global physical-run premises.
See [the integration checklist](../CallMemory/MIXED_PLAN_NEXT.md).

Still open: automatic construction of this execution plan from the generated source schedule;
general mixed protocol-state construction; numerical SSA for every R2 rule and parameter valuation;
and universal quantum/channel refinement. The physical-memory theorem is not a substitute for
protocol correctness or for checking every machine service limit.

`MIXED_EXECUTION_VALIDATION.json` records the current reconciled checkpoint: 18 VM cases,
139 Python regressions, 211 fresh Lean cleanliness checks, and twelve reproduced compiler
artifacts. The forced OCaml regression suite also passed. The full Lean audit detected concurrent
changes to `compiler/lib/rules1.ml` and `compiler/test/dune`, so its original report remains `FAIL`.
The later runtime audit passed with stable hashes. `validate_mixed_execution.py` accepts their
combination only when every watched non-compiler input is identical across both reports and
the current checkout matches the final runtime snapshot. This preserves the fresh Lean evidence
without claiming that the earlier whole-checkout snapshot was stable.

The reports and validator are under `compiler/_scratch/resource-review/`. The validator checks
all command outcomes, all sixteen fresh Lean roots, the dependency build, cleanliness gates,
artifact reproduction, and current hashes. It must reject any changed proof/example input.
# Current automatic-composition update

See [the current checkpoint](../CallMemory/AUTOMATIC_COMPOSITION.md): the new automatic builder
retains source callee proofs, constructs mixed physical execution, and composes protocol proofs.
`AutomaticComposition.lean` closes both runs through the canonical resource-certificate framework.
`ClassicalReturn.lean` covers an actual decoded-record transfer. The historical notes below predate
these additions and their new audit.
