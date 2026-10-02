# Recursive record support — 2026-09-10

The actual parsed `Lookup.unaryQROMSegCoh` now has a source record-preservation
certificate for every natural recursion depth. This closes the source read-only side
condition needed to compose recursive quantum compiler capsules. It does **not** complete
the all-depth target quantum certificate or add a fully verified whole `.qppm` program.

`QParamSpecPPM/SourceWriteSupport.lean` reuses `SourceExecution.At`, `ClassicalRead.ReadOnly`,
and the existing interpreter. Its structural rules construct successful execution as well
as a read-only certificate outside an explicit write-support predicate. They cover primitive
gates, measurement, measured conditionals, sequences, parameter choices, all three loop
orders, embeddings, and forward identity/shifted calls. Calls check lookup, arity, placement,
and the actual frozen arguments. Reading a classical control is permitted repeatedly;
writing it requires membership in the write support. This is not a proof that arbitrary
quantum states on a measured control remain unchanged.

`QromSourceSupport.lean` applies these rules to the source gadget reflected independently
from `Lookup.prog`. For arbitrary width, table values, placement, caller environment and
depth `d`, the allowed support is

```
w < dataEnd  OR  cb <= w < cb + (2^d - 1).
```

The data-operand inequalities are explicit in `Fits`; they include every segmented table
destination. The proof checks both recursive calls' actual arguments and their record
intervals. It uses source fuel at least `16*d + 17` for a call, including a successful source
execution witness rather than relying on the interpreter's failure fallback. The theorem
works in any source gadget environment whose lookup resolves to the parsed gadget.

`previous_records` and `following_records` prove the read-only condition for records outside
that output interval and outside the data region. No quantum theorem for either the source
algorithm or its target is assumed to obtain this condition.

`QromRecursiveComposition.lean` connects the result to `ScopedGuardedPacket.Packet.seq`.
Given the two child compilation packets, their parameter and record-interval inequalities
discharge the commutation condition. The existing quantum theorem then derives the parent
packet with error `L2*e1 + e2*K1`, including both children’s errors and all amplification
factors. It does not assume the parent channel bound or discard approximation error.

`SourceSupportRegression.lean` checks arbitrary-length measured loops, descending loops,
repeated reads of a low-index input record, rejection of a write to that record, and shifted
calls whose classical record destination stays unshifted. The integrated
`RecursiveRecordSupport.lean` target also retains the prior compiler/specification,
nonzero-error recursion, and actual depth-one QROM SSA tests.

## Remaining work

The two child packets in the composition theorem still have to be constructed at every
depth for the actual target. In particular, the target scoping/allocation family, its private
record widths, guard-list bounds, local-frame conditions and capacity admission must be
connected to the recursive induction. Existing all-depth operation-count summaries do not
by themselves prove those allocation facts. Public-record uniqueness is also stronger than
the write-support theorem proved here.

Whole-program Examples/Shor quantum/classical/outcome specification coverage, corpus-wide
SSA/capacity admission, and remaining resource rows therefore remain unfinished. The existing
exact-source and approximate-source specification transport APIs are unchanged; inherited
source approximation error must still be retained by their usual explicit bound.

## Validation

The integrated build passes **4,093 jobs**. The validator accepts **85 guarded exports**
(30 new in this checkpoint), with no missing or rejected exports. All **763 source inputs**
match both the current checkout and the isolated build; there are no unresolved inputs.
The **19 Python tests** for dependency tracking, export checks, and resource-row tooling pass.
Evidence is under `RecursiveRecordSupportEvidence/`, including the successful build log,
source manifest, source-hash check and `RecursiveRecordSupport.validation.json`.
