# Resolved composite contracts and direct QEC input validation

For the subsequent prepared-body/interface optimization, signed and non-CSS extraction rules,
SSA band validation and paper input readiness, see
[the signed extraction audit](../Examples/SignedExtraction/README.md).

## Concrete and quantified witnesses

`resolved_batch_scopes.sysprog` calls `batch(m + 1, 0, outer*(m + 1))` inside an outer loop.
At `n=3, m=2, epoch=700`, the independent VM observes 27 primitive operations, 9700 ns completion
and two peak qubits. The VM also checks zero and larger instances. A variant with three
persistent data qubits and changing borrowed identities peaks at four qubits; capacity three
is rejected.

Releasing an ancilla frees physical storage, but does not make its SSA identity available again.
The VM now rejects subsequent allocation of that identity with `SSA_REALLOCATION`, including
nonoverlapping reuse. The looped-private-port regression checks both physical release and
persistent identity freshness.

Batch examples activate gates and preparation; individual machine-parameter controls
and the mixed VM suite activate decoding, routing, classical traffic and factories as well.

## QEC input-to-output boundary

`Compile/DirectExtraction` validates a complete direct positive-CSS extraction followed by decode.
It checks the actual declared code, data family, source round count, explicit ancilla and syndrome
bands, every physical round, the exact final decoder inputs, and decoder ordering using the
machine's operation durations. No source instruction or output operation may be dropped from
this accepted two-instruction form. Its theorem identifies each measured observable with the
interpreted source code's stabilizers.

This is translation validation of this supported fragment, not universal correctness of the
OCaml compiler. It does not prove full quantum-channel equivalence, general signed/non-CSS
extraction, logical surgery/measurement, adaptive control, rotations, arbitrary recursive gadget
semantics, or universal SSA preservation across all lowering templates. Those branches need
their own source-linked correctness theorems and composition into a complete compiler theorem.
