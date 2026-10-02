# Scalar inputs and generated control binders — 2026-09-18

This closes a concrete resource-relevant admission hole. It does not close the generic
accepted-plan induction or service-counter composition. The overall estimate remains 95%.

## Counterexamples

`Examples/ControlScope/Rotation.qppm` uses a parameter branch and a symbolic magic request.
The current compiler emits a fresh `rv_g0` branch variable. Replacing only that variable
with `n`, and updating the plan's associated target, passed the previous complete
`NativePlanPortBounds.checkFile` gate. The actual independent target interpreter then
decoded **zero** magic states at `n = 5`, instead of five. Its physical and record windows
were unchanged. Successful allocation checks alone cannot detect this resource loss.

The old complete-gate acceptance and the changed decoded quantity were kernel checked in
`compiler/_scratch/scope-capture-before.log`, before strengthening the gate. The permanent
audit proves the mutation still passes node-local coverage, changes the decoded service
quantity, and is refused by the strengthened complete gate. This is a validator defect;
the native compiler did not generate the capturing name in this example.

Separately, the actual OCaml R1 entry accepted `UnboundBad.qppm`, emitting a magic requirement
named `missing` without declaring it as a parameter. The frozen old output is
`Examples/ControlScope/Before/Unbound.qec`; its source/target ASTs are saved beside it.
This is an invalid emitted scalar interface, not a claimed wrong quantum outcome.

## Shared pass and proof

R1 now runs the existing `Qec_scalar_scope.validate` before returning the completed artifact.
R2 already consumes this pass. The check covers all scalar expression payloads, retained
calls, loop bounds, both syntactic branches, unused gadget bodies, declarations and totals.
It rejects undeclared scalar inputs and active-scope loop shadowing. Tables remain separate
inputs; their scalar indices and maximum bounds are checked without requiring table names
to become scalar parameters. The added check does not change valid emitted syntax.

The mandatory Lean coverage gate now independently checks `QecScalarScope.checkFile`,
source/target parameter-list equality and the compiler-reserved source namespace. Every
stronger existing native-plan/file certificate includes these obligations automatically;
no optional certificate field or new resource semantics is introduced.

`NativePlanCoverage.file_scope` and `program_scope` expose these consequences to later
passes. `NativePlanArtifact.Certificate.scalar_scope` derives the program and every declared
gadget's scope invariant directly from the existing artifact certificate, without new inputs.
`NativePlanControlScope.loop_preserves` proves that entering an accepted loop
preserves any expression closed in the incoming scalar scope, for arbitrary values and
table environments. `loop_bounds` specializes this to both endpoints. These facts also
apply to compiler-generated one-trip control loops and support resource composition.

## Validation

The complete native test suite passes with the new admission gate, including 7,560 recursive
source/target replay cases and 30 mixed-namespace recursive-return cases. The new regression
covers four undeclared-input refusals and three parametric/table controls. It also refuses the
exact saved `UnboundBad.qppm`. See `compiler/_scratch/r1-scalar-suite-final.log`.

The stronger gate exposed three incomplete positive test interfaces: an undeclared outer loop
bound, a replay fixture's undeclared `x`, and `params n off` (one malformed parameter name) in
the embedded-record Example. The positive interfaces now declare their inputs; the omitted
loop input remains an explicit negative control. The actual embedded-record source now uses
`params n, off`, its generated files were refreshed, and its existing parametric correctness
proof and mutation controls pass unchanged.

The normal combined Lake build of `ControlScope.Audit` and `GeneratedEmbeddedRecordContext`
passes, including the artifact scope theorem, both loop-preservation lemmas, all 36 positive
artifact checks and all ten permanent scope controls. See
`compiler/_scratch/control-scope-combined-final.log`. The existing ordinary-call composition
Example also builds with the strengthened gate.

All 18 resource-matrix sources and the new positive rotation Example were regenerated from
the current native compiler: all 19 QEC outputs are unchanged. The positive rotation's proof
also matches after output-path substitution. The 18 matrix targets pass the new scalar check
in the kernel (`compiler/_scratch/scope-matrix-lean.log`). The separate complete batch of
fresh native certificates passes **648 clean kernel checks**, with no errors, rejected
declarations or `sorryAx` (`compiler/_scratch/scope-close-all-lean.log`, exit 0). These include
source/QEC freshness, code selection, extraction, recursion, capacities and allocation-plan
admission; they are not a substitute for universal whole-program resource composition.

The full release script has a regeneration/freshness check for the new positive artifact,
an explicit refusal check for the frozen negative input, and the permanent Lean audit.
The unrelated Lookup/release blockers and general resource finish line remain as stated in
`WHOLE_PROGRAM_ALLOCATION_CHECKPOINT.md`.
