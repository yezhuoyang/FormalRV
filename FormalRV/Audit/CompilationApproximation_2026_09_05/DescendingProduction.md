# Descending compiler proof generation

The guarded and closed-production frontends now dispatch `Circ.forRangeDown`.
Source and target retain the descending binder. The implementation reuses the
existing source interpreter, record allocator, backward region theorem, and
source-specification transport.

Two checked paths are implemented:

- Coherent bodies reuse `ScopedCheckedRunLoops.forRangeDown`. Its conditions
  include a common record floor, ancillas below that floor, the actual private
  record pitch, and sufficient workspace. Those checks derive preservation of
  earlier private intervals and the shared measurement workspace. The emitted
  body must match the existing local run lowering or its renderer normalization;
  the local frame updates are included in that lowering.
- Bodies with an empty private-record interval use `Packet.forRangeDown_same`.
  The child is produced recursively, so it can contain retained calls, measured
  controls, and truncated rotations. Each child must prove both interval ends
  equal the enclosing cursor. Actual allocation remains checked even for a
  zero-trip loop. Earlier executed guards must remain read-only in later
  executed bodies; in a descending loop this means the larger index comes first.

`Bounds.down` folds error and all three amplification bounds over the actual
reversed range. It does not assume the error is zero or the same in each
iteration. With unit amplification, the result is the sum of local errors.
`varying_spec` transports an assumed-proved source specification through the
existing emitter, retaining the source's approximation as well as the compiler
error. No target correctness premise is introduced.

The shared condition solver now decomposes the existing backward-run bounds into
their checked fields and handles literal Rz read-only conditions. The regression's
resource admission is discharged by one `qppm_solve_closed` invocation.
`DescendingHData` retains the existing parsed declaration names while separating
them from the source-algorithm proof. The compiler client avoids 27 source-proof
inputs that importing both developments would require; the regression aggregate
still checks the old proof after this refactor.

Regressions include the actual parsed `DescendingH.prog` and `DescendingH.qppm`,
zero iterations, descending retained calls with constant and index-dependent
rotation error, and a measured conditional around a truncated rotation.
Changing the target's loop bound or direction is rejected. A quantitative order
regression obtains error 22 in descending order and 21 in ascending order from
the same local bounds.

This does not establish all-depth quantum correctness for Lookup, whole-program
Examples/Shor correctness, or corpus-wide SSA/capacity and saved resource rows.
Descending structural bodies that allocate private records and are not admitted
coherent runs still need a stronger recursively composed backward certificate.
The plain frontend continues to provide its existing fragment; descending
dispatch is implemented in the guarded frontend used by closed production.

Validation passed: 4,169 aggregate build jobs, 292 tracked guarded exports
(33 added in this round), and 21 Python tests. The source snapshot contains 842
inputs, including 826 Lean modules and 11 stamped file readers. There are no
missing or rejected exports, unrecorded inputs, unresolved paths, or hash
mismatches. The build follows the recorded snapshot. Evidence is under
`DescendingProductionEvidence/`; the focused regression also passed 4,077 jobs.

The evidence extractor now recognizes Lean identifier suffixes `?`, `!`, and
apostrophe. It refuses unsupported guard syntax instead of silently omitting a
`#verify_clean` command. This exposed and fixed the missing evidence entry for
`descendingRun?`; Lean had already checked that declaration.
