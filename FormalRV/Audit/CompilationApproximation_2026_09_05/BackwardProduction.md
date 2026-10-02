# Structural backward compiler certificates

The guarded and closed production frontends can now construct certificates for
descending loop bodies that combine record-allocating gates with approximation.
This closes the structural backward-composition limitation recorded in
`DescendingProduction.md`. The existing coherent-run and empty-interval rules
remain available.

`GuardedRegionBackward.Capsule` extends the existing guarded region contract
with preservation of earlier private-record intervals. A local run obtains this
property from `ScopedCheckedRunBackward.packet`, using the existing operand,
backend, placement, and capacity checks. Dropped rotations use the existing
`RzTruncationPacket` error theorem. No local quantum correctness premise is added.

The stronger contract composes through sequences, measured controls, parameter
branches, calls with identity placement, and all three loop forms. Descending
composition reverses address order while retaining actual execution order for
guards and error accumulation. The recurrence remains
`error(A; B) = idealAmp(B) * error(A) + error(B) * targetAmp(A)`.
Each loop folds this recurrence over its actual iteration order. Local frames
are inherited from the same proved, applied-frame lowering rules.

The record floor is the evaluated VM private-record base. Every loop iteration
must prove that its binder leaves this floor unchanged. Ancilla sites lie below
that floor; each child's private interval must match the allocator pitch. These
are explicit generated scalar conditions. Read-only guard conditions still
follow execution order. No conditional write is treated as an unconditional
definition by this extension.

`BackwardProductionDraft.Draft` extends the ordinary generated draft with a
stronger witness for the same source, allocated target, guards, and bounds.
Forgetting the extra witness returns the ordinary draft, so existing semantic
and specification transport theorems are reused unchanged. Normalization and
retargeting require the existing proved syntax relation or equality of actual
allocated syntax. Parameter branches restore the incoming classical map.

The new frontend checks backend admissibility before choosing an exact coherent
run. A structurally coherent sequence containing a symbolic rotation can instead
be decomposed and use the explicit dropped-rotation rule. Generation is only
obligation construction: successful admission still requires proving the
generated conditions.

`BackwardProductionRegression.lean` exercises a parametric descending loop with
`H; Rz(k)`, a measured-control version, zero iterations, its private-record
interval, actual target semantics, and source-specification transport. Both
admission proofs use one `qppm_solve_closed` invocation. The transport theorem
assumes the input spec is proved and retains both its approximation and the
compiler's error, together with the explicit continuity/locality obligations.

`BackwardStructureRegression.lean` exercises nesting, retained calls, selected
parameter branches, a capacity rejection, and a changed loop-bound rejection.

This milestone does not prove whole-program Examples/Shor correctness,
all-depth Lookup quantum certificates, or corpus-wide SSA/capacity and saved
resource-row admission. It adds no fully verified corpus program. The regressions
are compiler clients with explicit source/target syntax, and source-spec transfer
remains conditional on the assumed-proved input spec and its stated transport
conditions.

Validation passed: 4,182 aggregate build jobs, 341 tracked accepted exports
(49 added in this milestone), and 21 Python tests. The recorded snapshot contains
855 inputs, including 839 Lean modules and 11 stamped file readers. There are no
missing or rejected exports, unresolved paths, unrecorded dependencies, or hash
mismatches. The build follows the snapshot. Evidence is recorded in
`BackwardProductionEvidence/BackwardProduction.validation.json` and its adjacent
manifest and build log.
