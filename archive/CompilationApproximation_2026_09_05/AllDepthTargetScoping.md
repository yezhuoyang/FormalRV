# All-depth staging of the actual Lookup target

This milestone constructs target scoping for every natural recursion depth of the saved
`FormalRV/Examples/Lookup/Lookup.qppm` gadget `unaryQROMSegCoh`. It removes an existence
premise needed by the recursive compiler proof. It does not establish all-depth target
quantum correctness or whole-program Examples/Shor correctness.

## What the theorem constructs

`QromAllDepthScoping.scoping` proves that the existing `ClosedBranchScoping.inlineAt`
succeeds for any target library whose first matching declaration is the independently
parsed saved gadget. It constructs the actual returned program, ancilla counter and empty
outgoing local map. It assumes no child or parent scoping receipt.

The theorem applies to every closed arithmetic argument expression, including every
natural parameter instance. Recursive arithmetic expressions are kept in the actual
substituted target, and the table arrays remain arbitrary. At depth `d`, an explicit
sufficient fuel bound is `95*d + 512`. This is interpreter fuel, not a physical resource.

Starting at zero, the actual returned reservation counter evaluates to

```
3*W*2^d + 39*(2^d - 1).
```

The proof also supports an arbitrary closed incoming counter and adds this amount to it.
The width counts local compiler ancilla reservations. It is not a claim about physical
qubit capacity, private measurement-record capacity, or fault-tolerant hardware costs.

`QromAllDepthStage.staging` constructs the existing `ClosedProductionCompile.Stage` and
proves that the actual `stage` function returns it. Synthesis resolution, target scoping
and the width equation therefore refer to the same target stage. The saved gadget has no
unresolved rotation request, so the resolution receipt works for any synthesis policy.
This receipt makes no assertion about quantum error; approximation transport remains the
responsibility of the existing compiler semantic theorem.

## How local encapsulation is reused

`ClosedScopeSpine.extend` is a generic continuation theorem for right-associated saved
instruction sequences. An actual prefix receipt can be combined with an actual suffix
receipt while threading both the counter and local map. The exact instruction structure
is preserved.

`QromTargetSpine` cuts the independently parsed saved body at its two recursive calls.
Kernel-checked receipts validate the three intervening local blocks and their counter
increments: 21, 3 and 15. The leaf loop has a checked pitch of 3. `QromTargetParameters`
checks both actual recursive argument substitutions, including the high table offset and
low classical-output offset. Those local results are reused in a natural-number induction.
The second call starts after the first call's returned counter and the middle block;
it does not restart the global ancilla reservation at zero.

No alternative target body, quantum interpreter, additional axiom, or unproved parent
receipt is introduced. The existing `.prog` and saved `.qppm` artifacts are unchanged.

## Remaining boundaries

The target stage now exists at all depths for this gadget, but the all-depth quantum
packet construction is still needed. Its allocated output must also satisfy public-output
SSA, ancilla SSA, read-before-write and physical capacity admission. The reusable private
record allocator theorem is already available; its remaining input checks and explicit
all-depth record width still need discharge. Other Examples/Shor gadgets, wrappers and
remaining saved resource rows also need coverage.

The next connection is `ClosedProductionFrontend.Generated`: this result supplies its
`target` stage. The compiler-side `compiled` receipt, recursive `draft`, output/width
agreement, and the draft's quantum conditions still need all-depth construction. Existing
`QromRecursiveComposition` can discharge retained-record commutation from the already
proved source support, and `Generated.approximate_source` can then transport the source
specification. Neither interface is bypassed here.

The accepted scope of this theorem is closed parameter instances. It does not establish
one successful target scoping run with an unresolved recursive depth, or arbitrary open
argument expressions under surrounding binders. The parametric file itself is preserved.

No new whole `.qppm` program is counted as fully verified by this milestone. Existing
source-spec transport continues to retain both source approximation and compiler error;
this staging result does not replace or weaken those obligations.

## Validation

The integrated aggregate passed **4,107 jobs**. All **146 guarded exports** were accepted,
including **32 additional exports** from the five new proof modules. All **19 Python tests**
pass. All **777 target inputs** match both the working tree and private snapshot, with no
missing or rejected exports, unresolved paths, unrecorded inputs or hash mismatches.

The canonical report is
`AllDepthTargetScopingEvidence/AllDepthTargetScoping.validation.json`. The same directory
contains the successful build log, input manifest, source check and test log. The validated
target is `FormalRV.Audit.CompilationApproximation_2026_09_05.AllDepthTargetScoping`, built in
`C:/Users/yezhu/.codex/scratch/FormalRV-compiler-closure-20260910` from the recorded snapshot.
