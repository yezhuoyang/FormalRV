# Checked recursive approximation transport

This checkpoint removes a demonstrated recursive-scoping blocker and proves a complete
source-to-target quantum-specification transfer for a saved parametric recursive audit
program. It does **not** establish whole-program Examples/Shor quantum coverage.

## The blocker and the reusable rules

The old scoper traverses both arms of a parameter conditional. Consequently it follows a
recursive arm even at the base case. `RecursiveScopingRegression.every_finite_fuel_refused`
already proves that increasing its fuel cannot fix the smallest counterexample.

`QParamPPM/ClosedBranchScoping.lean` supplies an explicit alternative interpretation path.
It selects only guards proved independent of every parameter and array environment by the
existing `closedE` theorem. Free parameters, array reads, record bands, and measured guards
are not silently evaluated at default zero. The selected output retains its conditional
boundary; the allocator restores the incoming classical map. Ancillas created privately in
a branch or gadget do not escape. The existing primitive scoper, capture avoidance, actual
first-match gadget lookup, arity checks, loop pitches, and placement checks are reused.

`SelectedProgramBranches.lean` proves source execution, actual target allocation, and
packet composition for the selected arm. Its quantum rule carries the child's error,
amplification, resource map, clean-resource obligations, and local-frame obligations
unchanged. It also supports the existing guarded packets. An unreachable recursive arm
does not require an execution certificate.

`ClosedBranchInterpretation.lean` uses the existing synthesis resolver, allocator and
quantum interpreter. Its `approximate_source` theorem reuses the existing approximate
source-spec transport theorem. No composite channel bound or target specification is
assumed in place of a proof.

The old `ScopedInterpretation` API remains unchanged. The new path is explicit; automatic
production-certificate discovery for arbitrary recursive corpus programs remains open.

## A saved recursive program with a nonzero error bound

`RecursivePhase.prog` contains a decreasing retained call that applies one `Rz(0,k)` per
level. `GenerateRecursivePhase.lean` reuses the source loader, compiler, source-spec slicer,
error emitter, and target parser to produce `RecursivePhase.qppm`. Recursion and parameters
remain in the emitted file. At interpretation, only the invocation depth is specialized
to an arbitrary natural number; `k` stays symbolic through compilation and synthesis
resolution. The explicit audit policy truncates opaque rotations.

The kernel proves actual source execution and successful scoping for **every** natural
depth `n`, using fuel `3*n+3`. It composes the existing local Rz capsule to obtain

```
compiler error = n * (2*pi / 2^k)
written target error = n*synthEps[k+1] + 2*sourceEps[0]
synthEps[k+1] = 2*pi / 2^k
```

The request exponent is `k+1`, whereas the source Rz exponent is `k`; the saved expression
and its evaluated context are checked at that actual request index. The coefficient two
on inherited source error bounds the existing comparison-state reset on the private
syndrome. It is not an extra emitted operation. The compiler bound is positive for
positive depth, and is below `1/2` at precision `k=n+4` for every depth.

`RecursivePhaseChecked.saved_quantum` consumes the source file's already proved approximate
specification and `1 < dim`, and proves the quantum column parsed from the saved `.qppm`.
Its array-binding, numeric, clean-input and postcondition-locality obligations are proved
in `inputs`; they are not left as assumptions of that endpoint. `total_error` checks the
written formula, including arbitrary inherited source error. The source file, complete
gadget table, target program, target library, definition table, declaration widths and
generated quantum row are all separately reflected and pinned in Lean.

For the same resolved program, `saved_resources` proves successful scoping, zero-origin
SSA/read-before-write/capacity admission, and zero operation counts. This policy creates
no VM handles, but still has a nonzero approximation bound. Its one parity workspace wire
and ambient embedding requirement are distinct from SSA handles.

`RecursivePhaseSavedResources.lean` reads the program's own strict nine-field resource row.
It checks the operation/layout fields against the scoped body and pins the synthesis
expression to the compiler bound. It deliberately does not use `ResourceColumn.Correct`,
whose existing contract requires a zero synthesis error. Inherited source error belongs
in the quantum assertion, not in the compilation-only resource field.

## Saved corpus checks and remaining work

Three kernel checks admit the real saved QROM base cases in both Lookup files and the
Cain/Xu audit. Width, placement, table expressions and loops remain symbolic. Runtime
diagnostics additionally accept all 24 tested cases: four saved QROM segments at depths
0–3, plus both Lookup whole programs at those depths. The runtime checks are diagnostics,
not all-depth proofs and not quantum-specification certificates.

Still open: recursive quantum capsules for the actual QROM/Shor call hierarchies, their
whole-program quantum/classical/outcome specifications, all-depth corpus SSA/capacity
admission, remaining legacy and physical resource rows, and automatic selection of these
certificates by the production frontend. No additional Examples/Shor whole-program
quantum certificate is claimed by the synthetic recursive audit example.

## Evidence

The final aggregate passed **9,217 jobs**, including **71 new guarded exports**. All
**2,497** manifest inputs and both copies of the **1,015** actual target inputs match;
there are no missing exports, rejected proofs, unresolved paths, or hash mismatches.

`ClosedRecursion.validation.json` records the final aggregate build, guarded exports,
dependency closure, and source/private freshness. `RecursivePhase.reproduction.json`
records byte-identical regeneration. `ClosedRecursion.tests.log` records the 17 passing
Python tests. `ClosedQromScoping.probe.log` contains the separately labelled diagnostics.
The earlier 9,205-job checkpoint is preserved in `ReusableCompilation.before-closed-recursion.*`.
