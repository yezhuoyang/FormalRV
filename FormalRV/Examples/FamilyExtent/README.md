# Source-linked family extent admission

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

The R2 family call check previously verified names, codes and caller visibility but did
not compare declared family sizes. `Controls.old_check_misses_extent`
proves that the previous Lean check accepts a callee requiring two blocks when its
caller declares only one. The new check rejects that same source.

The OCaml `Qec_call_arguments.validate_families` now substitutes every scalar actual
into the callee's family extent before comparing it with the caller's declaration.
It accepts only when natural subtraction `required - available` simplifies to zero.
This permits a smaller callee family to use the caller's prefix. It does not rely on
a witness, and unresolved inequalities produce a diagnostic naming the family and both
extents. Calls in guards, zero-trip loops and uncalled gadgets are checked structurally.

## Proved rule

`Compile.QecFamilyExtent` reuses the existing identity-family projection, simultaneous
substitution, index simplification and whole-source occurrence walk. `fits_sound` proves
the extent inequality for every natural-valued environment, including array environments.
`call_sound` connects the result to the complete QEC callee signature and source binding.
`checked_program` and `checked_gadget` apply it to every syntactic call occurrence.
The prior scope/code/uniqueness checks remain required.

`physical_address` composes the extent inequality with a gadget's local operand-bound
proof: if its logical block is below the required extent and its physical offset is
below the code-block size, the resulting physical address is below the caller's capacity.
This retains the intended local proof boundary. A size declaration alone does not prove
that the gadget body stays inside its declared size.

The extraction certificate command now emits `qec_family_extent` for both single-region
and sequence certificates, alongside the existing source/quantum/resource/SSA proof gates.
The separate `QecFamilyScope` API and existing theorem statements remain unchanged.

## Actual compiled examples

Both files come from the OCaml compiler, with explicit machine, gadget and program
specifications supplied before compilation. The source declares three FiveQubit blocks
and calls `touchSized(LogicData, 2)`. The gadget declares `FiveQubit[n] LogicData` and
updates logical Z on block `n - 1`. Thus the source binding selects block 1, whose
physical qubits are data[5:9]. The emitted system call retains the scalar argument 2.

| Output | Frame-update latency | Persistent qubits | Actual finish |
| --- | --- | --- | --- |
| extent80.sysprog | 80 ns | 3 × 5 = 15 | 80 ns |
| extent140.sysprog | 140 ns | 3 × 5 = 15 | 140 ns |

`Extent80.lean` and `Extent140.lean` check the original QEC text, full source and emitted
calls, family admission, explicit machine/specification agreement, complete materialization,
SSA and resource admission. Their direct-frame quantum receipts use the callee environment
constructed by the existing source-binding function, with scalar actual 2. Changing that
binding to 3 fails the quantum check against the saved target.

The independent VM reproduces both hand calculations. Its negative tests increase the
machine's frame latency beyond the scheduled gadget span, and change the call's scalar
to 4 so its physical operand exceeds the data register. `VM_AUDIT.json` records observations,
machine parameters and hashes of all eight original inputs/outputs. Other service capacities
are explicit but unused by this frame-only workload; the existing service-focused VM suite
continues to test routing, decoding, factory and all bandwidth constraints.

The compiler tests additionally cover all 81 pairs of constant extents from 0 through 8,
symbolic and nested substitution, insufficient caller extents, unexecuted call sites, and
the distinction between a valid single witness and a universal bound. Testing a zero
family size here concerns the call boundary only; a body accessing block zero would still
need a separate local operand-bound proof.

## Replay and boundary

Validation on 2026-09-10: all 32 new explicit proof gates passed with standard Lean
axioms only. The changed extraction command passed both the single signed-code certificate
and the FiveQubit/Steane sequence certificates (successful builds of 3,825 and 3,832 jobs).
The full OCaml suite passed, including the new extent regression and the existing 100,000-call
structural walk. Both independent VM audits matched the hand calculations; all 259 VM tests
passed. No custom axiom, `sorry` or `native_decide` was introduced.

From `compiler`, in the configured OCaml environment:

```text
dune runtest --build-dir _build_system_contracts
dune exec --build-dir _build_system_contracts test/qec_family_extent.exe -- ../FormalRV/Examples/FamilyExtent
```

From the repository root:

```text
lake build FormalRV.Examples.FamilyExtent.Controls FormalRV.Examples.CursorSSA.Extraction
python scripts/vm_audits/audit_family_extent.py FormalRV/Examples/FamilyExtent/VM_AUDIT.json
python -m unittest discover -s ftq_vm -p "test_*.py"
```

This is universal soundness of an accepted family-extent check, not a universal OCaml
compiler-correctness theorem. The inequality simplifier is deliberately incomplete: some
valid symbolic inequalities require further proof infrastructure and are refused. Full
body addressing/ownership, arbitrary callee quantum composition, universal allocator SSA
preservation, and executable/parser refinement remain separate obligations. There is no
new paper resource conclusion or claim of optimal scheduling.

## Check this example

The local [Controls.lean](Controls.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.FamilyExtent.Controls
python -m unittest ftq_vm.test_family_extent
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
