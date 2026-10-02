# Automatic private-record admission

This milestone removes per-program private-record SSA proofs from the compiler proof path.
It does **not** establish whole-program Examples/Shor quantum correctness or all-depth
QROM target certificates.

## What is proved

`AllocatorRecordShape.allocated` follows the actual `ToCirc.allocCircAt` implementation.
For any successful allocation whose loop layout is admitted, the actual circuit's
measurement destinations are a permutation of:

1. The original PPM public-output destinations, unchanged.
2. A duplicate-free list of private destinations in the reserved interval starting at
   `mBase + base`, of size `ToCirc.mWidth p`.

Private destinations include **preparation-reset records**, not just printed `m` outcomes.
The proof covers arbitrary structural nesting, all three loop orders, embeddings,
measurement conditionals and both parameter branches. It uses the existing reservation
interval lemmas, record-pitch bound, allocator consumption equation and circuit write
inspection. It does not introduce a new quantum interpreter or allocator.

`AllocatorRecordAdmission.admitted` derives actual physical record uniqueness and capacity
from four checks on the PPM program: safe loop layout, public-record SSA, public/private
separation, and a private-capacity bound. It does not assume private-record uniqueness,
inspect an expanded circuit to prove it again, or treat allocation success alone as SSA.

`ClosedProductionRecordAdmission` connects that result to the existing compiler theorem.
`Generated.correct_with_records` proves quantum approximation, actual record uniqueness
and capacity for the **same allocated circuit and interpreted command**.
`Generated.approximate_source_with_records` additionally transports the proved source
specification through the existing target-spec emitter. Both compiler error and inherited
source approximation remain in that transport.

## Applications and controls

- `AutomaticQromRecords` proves record uniqueness and capacity for the independently
  parsed and scoped depth-one `Lookup.unaryQROMSegCoh`, with arbitrary width and tables.
  This proof only reuses its public SSA and capacity arithmetic; it does not import the
  expanded record-view certificate used in the earlier manual proof.
- `GeneratedRecordError` joins record admission to the existing retained-call head-loop
  regression, preserving the symbolic error `n * RzTruncationPacket.error k`.
- `AllocatorRecordRegression.all_orders` proves the parametric reset-plus-measurement
  example at every trip count, including zero, in all three loop orders.
- A concrete low-level allocation with incoming base `1-i` produces records `[11,11]`
  when loop `i` runs twice. The new capture checker rejects this layout. A separate
  public/private overlap produces `[10,10]` and fails actual record uniqueness.

The capture check establishes invariance of the incoming physical start and loop lower
bound under the loop binder. This condition is necessary: the existing allocator's pitch
check alone does not establish it. The low-level allocator API is preserved; the new
compiler admission theorem explicitly requires and checks the missing condition.

## Remaining boundaries

This theorem applies after successful target scoping and allocation. It does not prove
that the actual recursive Lookup/Shor target scopes and produces quantum certificates at
every depth. Those construction proofs and their explicit parametric capacity bounds
remain necessary. Public-output SSA, ancilla SSA, read-before-write, source-spec locality,
and the remaining saved resource rows remain separate obligations. No new whole `.qppm`
program is counted as fully verified by this milestone.

## Validation

The focused aggregate passed **4,101 jobs**, with **114 guarded exports** accepted (29
additional tracked exports compared with the previous milestone). All **19 Python tests**
pass. All **771 target inputs** match both the current checkout and the private snapshot;
there are no missing/rejected exports, unresolved inputs, unrecorded inputs or hash
mismatches. The successful build is newer than its source snapshot.

The canonical report is
`AutomaticRecordAdmissionEvidence/AutomaticRecordAdmission.validation.json`.
The same directory contains the build log, input manifest, source check and test log.
The validated target is
`FormalRV.Audit.CompilationApproximation_2026_09_05.AutomaticRecordAdmission` in the warm
workspace `C:/Users/yezhu/.codex/scratch/FormalRV-compiler-closure-20260910`.
