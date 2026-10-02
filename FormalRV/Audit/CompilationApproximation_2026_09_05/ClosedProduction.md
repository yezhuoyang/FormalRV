# Closed-recursion production certificates and QROM admission

This is the earlier checkpoint. See `QromCompiler.md` for the subsequent proof of the
actual depth-one quantum conditions and source-spec transport. The corresponding older
aggregate files are preserved as `ReusableCompilation.before-qrom-compiler.*`.

This checkpoint extends the reusable compiler path and proves further admission facts for
the actual saved Lookup QROM. Whole-program Examples/Shor quantum semantics and corpus-wide
SSA/capacity admission remain unfinished. In particular, successful draft construction is
not counted as a discharged quantum certificate.

## Reused compiler and specification transport

`ClosedProductionCompile` pins the existing compiler, synthesis resolution, and the explicit
`ClosedBranchScoping` interpretation. `ClosedProductionFrontend` constructs guarded drafts
through identity-placement calls, sequences, ordinary loops, measured conditionals, and
environment-independent selected parameter branches. Existing gate, loop, and call capsules
provide the quantum proofs. Source syntax keeps its loops and calls; only the proof's scoped
execution representation unfolds a closed call. Existing interpreter APIs are unchanged.

`ClosedProductionSemantics`, `ClosedProductionOutcomes`, and `ClosedProductionReviewed`
transport the source quantum, classical, and outcome columns through a generated draft once
its conditions are proved. Their target-execution conclusions use the actual scoped allocator
and retain the source execution witness. Reviewed endpoints also check the target block's
transformation, preserved clauses, and written compilation obligations.

`GuardErasedFrame` closes a separate general-ket limitation of the guarded interface. A guard
may be coherent or correlated with data if the postcondition erases that guard. The proof
splits its two projector blocks, uses the existing projector-local resource contract, and
reuses the classical frame theorem on those blocks. It does not assume that junk is linear,
or assert an unchanged marginal that still retains a coherent guard.

`GuardErasedSpec` reuses the existing clean-comparison reset. `ClosedProductionGeneralSpec`
then proves general quantum assertions, including superpositions, from an already proved
source specification and a generated compilation certificate. Its reviewed endpoint concludes
the target row's quantum column; it does not silently certify other columns. Support, guard
exclusion, input cleanliness, generated conditions, and explicit scalar bounds remain checked
obligations. No target assertion-preservation or whole-program channel equation is supplied
as a premise.

The general path explicitly requires a written source-error coefficient at least

```
junkAmp * ExactChannelBounds.factor (resetChain dim privatePool)
```

The target error is compiler error plus that coefficient times inherited source error.
The reset constructs the proof's comparison matrix; it adds no instruction to the program.
The source specification may already have nonzero approximation error.

## Actual saved non-base QROM

`ClosedQromData` independently parses `Examples/Lookup/Lookup.prog` and its `.qppm` and
selects `unaryQROMSegCoh`. The checked invocation has depth **one**, including both recursive
base calls and the complete measured cleanup. Width, placement expressions, and table data
remain symbolic in the scoped syntax. This is a gadget invocation, not the whole Lookup
program, and the depth is not universally quantified.

`ClosedQromPins` checks the reflected compiler body, resolved libraries, and actual scoping
equations in Lean. `ClosedQromGenerated` constructs the complete recursive draft without
requiring child quantum certificates. **Its arithmetic/structural conditions remain unproved.**
The attempted condition proof is preserved in `ClosedQromQuantum.attempt.txt`; it is not an
imported theorem. The old reducer exhausted six million heartbeats, and the kernel reducer
also took too long to finish. Neither attempt is evidence of semantic correctness.

The following independent facts are proved for that saved scoped body:

| Fact | Checked result |
| --- | --- |
| Read-before-write | Every parameter environment, array environment, and branch choice |
| Ancilla reservation | `6*W + 39` |
| Ancilla writes | Distinct, start at relative zero, and lie below the reservation |
| Source classical writes | One slot in the explicit interval `[cb, cb+1)` |
| Internal record reservation | `18*W + 117`, including private reset records |
| Ancilla capacity | Fits before the explicit internal-record base |
| Internal-record capacity | Fits the explicitly supplied VM capacity |
| Insufficient capacity | Rejected below the proved internal-record requirement |

`W` in the formulas is the evaluated width parameter. Capacity endpoints use the explicit
embedding in `ClosedQromPins.context`; reservation, access, and SSA statements quantify over
arbitrary environments. The classical slot is relative to the gadget's declared `cb`
interface, not claimed to have absolute address zero.

`SymbolicAccess.check_sound` discharges exact syntactic dependencies before parameters are
evaluated and implies the existing actual-path `AccessSummary.Verified`. Conditional writes
are not exported; loop bodies must satisfy their dependencies locally. It is conservative
and is not an SSA uniqueness checker. `ScopedSSAConditions` discharges the existing dense
reservation obligations using syntax reduction and arithmetic. `FreshRecordConsumption`
proves the allocator's cursor equation for every successful allocation.

Printed call-local `m` names may repeat after expansion. They are distinct from the allocator's
fresh internal records. Cursor consumption and capacity do not by themselves prove uniqueness
of all internal physical writes. These facts are kept separate from the scoped ancilla and
source-classical SSA proofs; no all-namespace admission certificate is claimed here.

## Validation and remaining work

The aggregate passed **9,239 jobs**, with **66 new guarded exports** accepted. All **2,545**
snapshot inputs match the checkout and private workspace; the actual target closure has
**1,038** inputs. There are no missing or rejected exports, unrecorded dependencies,
unresolved paths, or source-hash mismatches.

`ClosedProduction.validation.json` records the final aggregate result, guarded declarations,
and dependency hashes. `ReusableCompilation.source-check.json` checks the main/private copies.
`ClosedProduction.tests.log` records 17 passing Python tests. Lean controls reject a skipped
write, a mismatched namespace, an inadequate record pool, and invalid kernel equalities.
The guard-erasure regression permits arbitrary guard input only when that guard is omitted
from the retained data.

Still needed: discharging the non-base QROM draft conditions efficiently; all-depth quantum
certificates for the real recursive hierarchies; applying the new general-ket endpoint to
their saved rows; whole-program Examples/Shor quantum/classical/outcome coverage; actual
internal-record SSA and corpus-wide capacity admission; remaining legacy/physical resource
rows; calls inside `forRangeH` and nonidentity-placement calls in the new frontend.

The previous 9,217-job evidence is preserved as `ReusableCompilation.before-closed-production.*`.
