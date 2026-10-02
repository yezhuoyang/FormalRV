# Resolved composite contracts and direct QEC input validation

For the subsequent prepared-body/interface optimization, signed and non-CSS extraction rules,
SSA band validation and paper input readiness, see
[the signed extraction audit](../Examples/SignedExtraction/README.md).

## Proven caller-scope transport

`ExpansionUniqueness.Materialize.Expands.unique` proves equality of complete physical expansions
from two source derivations with the same resolved bindings, even with different admitted caller
stacks. `CompositeScope.Layout.actions_unique` proves the corresponding equality of opaque
actions, including nested inferred memory summaries. Service envelopes need not be equal:
different overreservations remain subject to their own admission check.

`CompositeScope.Block.reuseLocal` transports the existing full local contract using these
equalities. It does not rerun physical, protocol or opaque-memory interpreters in the caller.
`ResolvedCallFamily.Provider.family` resolves actual argument expressions and start time, asks
the gadget provider for its own proved implementation, then transports that proof to the caller.
Freshness, argument closure, named resource budgets and parent service admission remain checked.
Unknown providers, recursive stacks and unsupported bodies are rejected rather than trusted.

The transport theorems cover every body expressible by the existing `Expands`/`Layout` derivations.
They are not a theorem that a proof provider exists for every gadget. The current finite assembler
still constructs child source derivations and service groups; this change removes repeated local
execution proofs, not all trace construction or all asymptotic cost for enormous programs.

## Concrete and quantified witnesses

`Examples/GadgetServices/BatchIdentityFamily` transports the full batch local proof for arbitrary
loop count, borrowed data index, ancilla base and start epoch. `ResolvedBatch.implementationAt`
connects it to the actual parsed batch body. The named billion-nanosecond budget imposes the explicit
condition `count * 1000 <= 1000000000`. It is not silently enlarged for a large argument.

The provider accepts computed arguments, unrelated and shadowed caller bindings, and nonzero data
identities. The containing program must still own the borrowed identities and admit its complete
machine demand. The local gadget certificate alone does not authorize a data index globally.

`resolved_batch_scopes.sysprog` calls `batch(m + 1, 0, outer*(m + 1))` inside an outer loop.
At `n=3, m=2, epoch=700`, the independent VM observes 27 primitive operations, 9700 ns completion
and two peak qubits. `ResolvedBatchFile` proves the parsed program's VM admission, source expansion,
all six service axes, fresh allocation identities and lexical parameter scope. The VM also checks
zero and larger instances. A variant with three persistent data qubits and changing borrowed
identities peaks at four qubits; capacity three is rejected.

Releasing an ancilla frees physical storage, but does not make its SSA identity available again.
The VM now rejects subsequent allocation of that identity with `SSA_REALLOCATION`, including
nonoverlapping reuse. The fresh fixture also has a separate Lean `allocation_ssa` proof; the
looped-private-port regression checks both physical release and persistent identity freshness.

The unchanged machine-variation regression targets prove body times `400*n`, `900*n`, and
`1750*n` ns. Batch examples activate gates and preparation; individual machine-parameter controls
and the mixed VM suite activate decoding, routing, classical traffic and factories as well.

## QEC input-to-output boundary

`Compile/DirectExtraction` validates a complete direct positive-CSS extraction followed by decode.
It checks the actual declared code, data family, source round count, explicit ancilla and syndrome
bands, every physical round, the exact final decoder inputs, and decoder ordering using the
machine's operation durations. No source instruction or output operation may be dropped from
this accepted two-instruction form. Its theorem identifies each measured observable with the
interpreted source code's stabilizers.

`Examples/ScheduledExtraction/DirectInputs` applies it to all six actual LP2 and Steane inputs
(one round, two rounds, and slower machines), using the same raw outputs as their existing
resource, scope and allocation/record SSA certificates. Negative controls reject fewer source
rounds, wrong decoder counts, missing decoder records, extra source instructions and omitted
output rounds.

This is translation validation of this supported fragment, not universal correctness of the
OCaml compiler. It does not prove full quantum-channel equivalence, general signed/non-CSS
extraction, logical surgery/measurement, adaptive control, rotations, arbitrary recursive gadget
semantics, or universal SSA preservation across all lowering templates. Those branches need
their own source-linked correctness theorems and composition into a complete compiler theorem.
No complete paper resource theorem follows from the six examples.

## Validation and reproduction

The final combined Lean build passed all 3850 jobs. The full independent VM suite passed
219 tests. All new theorem gates passed with only the standard Lean axioms.

Build `ResolvedBatchFile`, `ScheduledExtraction.DirectInputs`, `MachineParameters.Controls`,
and the `FastPrepare`, `GateLimited`, `SlowPrepare` examples with Lake. Run the full
`ftq_vm` unittest discovery suite. Logs are under `compiler/_scratch/resource-review/`:

- `scoped-inputs-final-lean.log`: final combined Lean regression.
- `scoped-inputs-final-vm.log`: independent VM regression.
- `scope-compiler-stabilizers.log`: fresh OCaml test, 128 exact emitted readout pullbacks,
  1868 preserved observables and 392 rejected circuit mutations.
- `scope-compiler-scope.log`: three positive and 23 negative controls.
- `scope-compiler-ssa.log`: fresh SSA integrity controls, including aborted walks.

The OCaml tests are audit evidence, not premises of any Lean theorem. New theorem gates allow
only the project's standard Lean axioms; they do not allow proof holes or native evaluation as proof.
