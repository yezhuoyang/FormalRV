# Resource proof infrastructure checkpoint, 2026-09-08

## Ordering and independent execution at scale

`StableSort.merge_eq_insertion` proves equality of merge sort and the previous insertion sort for
total preorders. Antisymmetric-sort uniqueness would be insufficient: distinct instructions can
have the same time/rank. A structurally recursive, reducible implementation supports kernel
checking; a proved compiler simplification uses the library's efficient implementation at runtime.
All four certificate sorting paths now use it. Tie order and release/return priority are unchanged.

The VM ownership audit now sweeps intervals indexed by physical identity. It still reserves a
callee's entire opaque footprint, including its idle gaps. It retains nested-call exemptions and
the existing half-open and zero-duration release rules. An independent all-pairs predicate agrees
on 2500 generated cases, with additional opaque-gap, boundary, and 10000-call controls.

The VM no longer mistakes ancilla/classical SSA namespace widths for materialized live storage.
Large address indices are checked against declared bounds; physical qubits still require explicit
allocation, readiness and release. Tests relocate actual small programs above index 10^12 while
preserving their physical peaks. Persistent data materialization and operand expansion remain
subject to execution limits.
