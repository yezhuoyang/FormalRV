# Source/system call scope boundary

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

The source PPM interpreter and QEC target interpreter inherit caller-local scalar
bindings. SysProg materialization and the independent VM bind a callee's explicit
actual arguments over the global witnesses. Treating those environments as equal
without an additional condition can change the addressed qubit.

For example, with global `n=0`, let `outer(n)` call `leaf()` whose body addresses
`data[n]`. Calling `outer(1)` addresses qubit 1 under the source calling convention
and qubit 0 under the system calling convention. The production R1 compiler
accepted this example before this checkpoint. The new diagnostic refuses it and
requests that `n` be passed as an explicit argument to `leaf`.

Production now normalizes shadowed loops after checking these call dependencies
on the original source. Changing only a loop binder cannot hide an implicit-call
capture. See `../AutomaticRenaming/README.md` for that later checkpoint.

## Compiler check

[qppm_call_scope.ml](../../../compiler/lib/qppm_passes/qppm_call_scope.ml) collects implicit scalar dependencies and closes
them over the gadget call graph. The computation reaches a finite fixed point,
including cycles, rather than truncating at a call-depth limit. It then checks
each call against the caller's formal and loop-local bindings. It checks unused
gadgets and zero-trip bodies as well. The dependency summary is conservative;
an unnecessary refusal is preferable to silently choosing one calling convention.
Existing compiler checks remain responsible for missing callees, arity and other
structural failures.

The new guard is installed at the production R1 entry point, before its result is
passed to R2. Direct API clients supplying an independently constructed QEC AST
to R2 do not pass through this guard; their call-environment refinement remains
an explicit obligation. This checkpoint does not claim universal R2 safety.

The regression executable covers direct and indirect capture, an 80-gadget chain,
cyclic dependencies, unused/empty bodies, valid explicit arguments, and unrelated
caller locals. `--audit-source <path.qppm>` runs just these scope checks; acceptance
in that mode is not a successful compilation or a resource proof.

## Lean and independent VM

[CallScopeBoundary.lean](../../Compile/Source/CallScopeBoundary.lean) reuses [SourceScope.lean](../../Compile/Source/SourceScope.lean) to prove that
all closed callee index expressions agree between the two environments when
implicit names cannot be captured. It also proves the actual interpreter
counterexample and the explicit-argument repair. These are universal environment
lemmas. A universal proof that the OCaml footprint calculation establishes their
premises for every source AST is still required; it is not assumed here.

`global_and_explicit.sysprog` intentionally demonstrates the system convention.
Its caller receives `n=1`; its first callee reads global `n=0`, while its second
callee receives `n` explicitly. Lean and the VM both verify exact operands
`data[0]` then `data[1]`, and the hand-calculated result: **2 qubits, 200 ns**.
Every machine parameter and every gadget/program resource contract is explicit.
This hand-authored example is not presented as an emitted QEC compilation.

`Proofs.lean` constructs the complete canonical resource certificate from that
text file. Run the independent check with:

```sh
python -m unittest ftq_vm.test_call_scope_integrity -v
```

The combined audit report is
`compiler/_scratch/resource-review/CALL_SCOPE_AUDIT.json`. Universal QEC compiler
correctness and complete physical resource proofs for the three papers remain
separate, unfinished obligations.

The scope-only paper check is recorded with source hashes in
`compiler/_scratch/resource-review/PAPER_CALL_SCOPE.json`: all three paper sources
pass the new call-capture check. GE2021 still fails the separate loop-binder
check at `g`; Gidney2025 and CainXu2026 pass that scope check as well. These checks
do not resolve Gidney2025's later record-alias refusal or establish a completed
CainXu2026 compilation.

The settled combined checkpoint passed **49 VM examples, 165 Python tests, and
13 fresh Lean cleanliness checks**, reproduced 12 compiler maintenance artifacts,
and reported no source drift. The full OCaml test suite passed; the expanded
80-gadget call-scope regression was also rebuilt and passed separately.

## Check this example

The local [Proofs.lean](Proofs.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.CallScopeIntegrity.Proofs
python -m unittest ftq_vm.test_call_scope_integrity
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
