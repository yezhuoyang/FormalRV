# All-depth access admission and compiler spec transport

For the actual saved `Examples/Lookup/Lookup.qppm` gadget `unaryQROMSegCoh`,
read-before-write safety now follows at every natural recursion depth. The proof starts
with no available VM handles. It covers arbitrary table arrays, every measurement-outcome
choice, skipped measured branches, and all closed parameter instances. It includes reads
made by software frame updates.

The public/private record and ancilla reservation proofs from the preceding milestone
are now connected to the existing compiler specification interface. Resource clients
supply explicit capacity arithmetic; they no longer supply recursive public SSA or
access proofs. All-depth quantum certificate construction remains a separate unfinished
obligation.

The `.prog` and `.qppm` files are unchanged. Their parameter, loop and gadget-call
structure is preserved; specialization occurs in the checked proof interpretation.

## Reusable proof construction

`AccessContinuation` composes the existing `AccessSummary.Verified` predicate over
actual instruction sequences, continuations, parameter branches and loops. Its summary
continues to distinguish definite writes from writes inside a measured conditional.
It does not grant an initial handle or make a conditional result available unconditionally.

`QromLocalAccess` checks the actual front, middle, suffix and leaf blocks of the independently
parsed saved gadget. Each block has no unmet read requirement. Separate index checks show
that closed parameter expressions and allocation bases cannot read the dynamic record
array. Ordinary table reads remain permitted. `AccessSyntax` exposes the same saved AST
by definitional equality so that the existing access simplifier can work on its constructors;
it does not prove a proposition or supply a replacement program.

`QromTargetInduction.actual` centralizes the actual-output induction. It reconstructs the
saved target from the existing scoper and the two checked recursive argument substitutions.
Clients provide local leaf and node rules. They no longer repeat fuel arithmetic, recursive
scoping, or the equality with the actual saved output. `stage_property` connects such a
property to any successful production stage for that same saved call.

`QromAllDepthAccess.certificate` and `execution` apply that induction to definite assignment.
The execution theorem is about `AccessSummary.trace` extracted from the actual scoped PPM
target. It holds for every measurement choice; it is not a check of one sampled execution.

## Capacity and classical support

Let `d` be the recursion depth and `W` the value of the closed width argument. Existing
all-depth reservations remain

```
A = 3*W*2^d + 39*(2^d - 1)
R = 9*W*2^d + 117*(2^d - 1) = 3*A.
```

`R` includes preparation-reset records. `ReservationContinuation` and `QromPublicLayout`
prove the local address conditions and exact public width used by the existing SSA
interface. `QromAllDepthPublicLayout` derives those conditions at every depth, with
public width `2^d - 1` and explicit origin `cb`.

`QromGeneratedAdmission.records` supplies the existing `RecordInputs` for a generated
compiler certificate when the private record base is closed and

```
cb + (2^d - 1) <= mBase
mBase + R <= ctx.M.
```

There is no recursive allocation-success, public-SSA, private-SSA, or target-access
assumption in this resource derivation. The stage used by the compiler certificate is
proved equal to the stage used by the all-depth resource certificate.

`AccessHandleSupport` proves a general fact: once reads require prior creations, any
support property of all creations holds for every read too. The Lookup instance proves
that all actual ancilla accesses lie in `[0,A)` and all public classical accesses lie in
`[cb,cb + (2^d - 1))`. Together with `ancBase + A <= ancillaLimit`, this bounds translated
ancilla reads as well as preparations. The actual freshly allocated circuit's record
write uniqueness and capacity remain supplied by the preceding allocator theorem.

Local `.m` names before fresh allocation are not claimed globally unique. The allocator
renames them to fresh private records; its actual circuit is the one returned by the
combined compiler theorem. Data qubits are excluded from VM handle SSA and remain reusable.

## Combining the source theorem with compiler correctness

`Generated.correct_with_access` combines quantum compiler correctness, actual target
execution, fresh record admission and definite assignment. All conclusions refer to the
same target stage and actual allocated circuit. The compiler approximation allowance
is unchanged.

`Generated.approximate_source_with_access` reuses the existing source-spec transport and
checked error emitter. It retains inherited source approximation as well as compiler
approximation. `QromGeneratedAdmission.source_spec` instantiates its resource and access
inputs from the all-depth theorems and explicit capacity inequalities.

This endpoint still requires a constructed `Generated` quantum draft, a proof of its
generated quantum conditions, the assumed-proved input source specification, and the
existing source-spec input/locality/error-budget conditions. It does not assume a target
quantum theorem, but it also does not discharge those quantum conditions by counting
resources. The all-depth quantum draft and its conditions are the remaining recursive
semantic task.

## Regression checks and scope

The corruption regressions remove a preparation or a measurement from the actual saved
front block. Both resulting programs are rejected by definite assignment. A retained-call
regression proves the combined compiler result while retaining the symbolic allowance
`n * RzTruncationPacket.error k`.

`QromAdmissionInstance` constructs a non-base invocation (`d = 1`, `W = 1`) from the
actual source and saved target, for arbitrary table arrays and every `dim > 300`. Its
quantum conditions are discharged. The combined theorem proves zero compiler error,
actual execution, private/public record uniqueness and capacity, and safe PPM access.
Its record obligations are obtained through `QromGeneratedAdmission.records`; they are
not supplied as assumptions. The explicit placement uses data end 5, ancilla base 5,
private record base 100, and parity workspace 300. The all-depth arithmetic yields
45 ancilla reservations and 135 private records.

This instance reuses `closed_compilation_data`, extended to accept an explicit argument
list in addition to its existing depth-specialization form. Both forms use the same
parsers, compiler, resolver and scoper. Every reflected instance output is checked by
kernel equations before entering a certificate; the cache itself supplies no proof.
An incorrect argument count is rejected. Splitting cached syntax from proof construction
avoids repeatedly reconstructing the same large target while assembling the certificate.
The instance uses sufficient proof fuel 1024, which is not a physical resource charge.

The scope is the selected saved Lookup gadget. This does not establish its whole-program
wrapper or all three Shor algorithms. Other saved gadget copies, source data-wire bounds,
parity-workspace and quantum cleanliness conditions, whole-program specification columns,
and remaining saved resource rows still need coverage. No additional whole `.qppm` file
is counted as fully verified by this milestone.

One further structural gap identified during this pass is explicit descending-loop
generation: the production draft frontends have rules for `forRange` and `forRangeH`,
but no `forRangeDown` dispatch rule. Its resource/scoping support does not by itself
supply a quantum draft rule. Adding that case requires a checked semantic adapter for
the descending execution order; it must not be routed through an ascending rule unchanged.

Validation evidence is collected in `AllDepthAccessAdmissionEvidence/`. The canonical
report is `AllDepthAccessAdmission.validation.json` in that directory.

The integrated aggregate passed **4,135 jobs**. All **259 tracked guarded exports**
were accepted, including **66 additional exports** from this milestone. All **19 Python
tests** passed. All **805 actual target inputs** match both checkout and private snapshot,
with no missing/rejected exports, unrecorded inputs, unresolved paths or hash mismatches.
The build follows the recorded snapshot. The explicit-argument arity rejection and both
saved-block corruption regressions also pass.

The validated target is
`FormalRV.Audit.CompilationApproximation_2026_09_05.AllDepthAccessAdmission`, built in
`C:/Users/yezhu/.codex/scratch/FormalRV-compiler-closure-20260910`. The evidence directory
contains its successful build log, source manifest, source check, test log and validation
report. The snapshot covers the target's complete dependency closure.
