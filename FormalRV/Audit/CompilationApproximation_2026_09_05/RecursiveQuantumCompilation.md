# All-depth Lookup quantum compiler theorem

The saved recursive `unaryQROMSegCoh` gadget now has a quantum compiler proof
at every recursion depth, under explicit scalar geometry and resource
admission. Both the source and target come from the independently parsed
`Examples/Lookup/Lookup.prog` and `Lookup.qppm` files. This closes the
all-depth assembly gap for this gadget. It does not establish whole-program
Examples/Shor coverage or certify every printed specification column.

## Accepted semantic endpoints

`QromAllDepthQuantum.actual` proves `Certified d p base out` for the actual
successful saved-target scoper receipt. `constructed` proves existence from
zero origin. `stage` applies the same theorem to a real
`ClosedProductionCompile.Stage`, retaining its synthesis and scoping checks.
The explicit sufficient fuel bounds are `16*d+64` for the source and
`95*d+512` for target scoping.

`Certified` quantifies over caller placement, incoming allocator bindings,
source gadget environment, arrays, dimension, and resource capacities. It
constructs the source and allocated target quantum commands, resource map,
frame and continuity guarantees, returned cursor, and retained public guards.
There is no premise asserting the correctness of the parent quantum program.
The leaf and recursive step discharge the contract separately; target
induction then assembles every depth.

The argument retains closed arithmetic expressions and their parameter
substitutions. Width and table contents remain arbitrary. The source and
target keep their loop and call structure; the theorem uses the existing
interpreters and call scoper to give those structures semantics.

## Resource and frame composition

For recursion depth `d` and output width `W`, the reservations are

```
ancilla sites   = 3*W*2^d + 39*(2^d-1)
private records = 9*W*2^d + 117*(2^d-1).
```

Private records include preparation/reset records. These are physical
allocator reservations, not a proof of the printed `m[...]` namespace's SSA
convention. From an arbitrary incoming record counter, the actual returned
counter advances by exactly the private-record count and remains closed.
The zero-origin endpoint starts that counter at zero.

`Geometry` explicitly separates the address and reusable data-scratch ranges,
the control and segmented destination wires, and public outcome storage. The
destination range and control lie below `dataEnd`; public outcomes begin at
`cb >= dataEnd` and end below `D`. Private ancillas and records then occupy
the admitted regions above `D`, with the syndrome wire at `M < dim`.
These are explicit sufficient conditions, not a claim that every caller's
current requirements already imply them.

The recursive step reuses the accepted Toffoli prefix, middle CX, cleanup
suffix, and complete leaf-loop packets. The first child's public outcomes
occupy the first postorder interval; the second child's outcomes occupy the
next interval; the cleanup writes the last outcome. Source write-support
proofs establish that later components preserve earlier guards. Frame
corrections remain part of each accepted local block's complete semantics.

Two reusable compiler interfaces make this assembly possible:

- `AllocatedAs.cursor` extracts closedness and consumption from the real
  allocator and an existing allocation capsule.
- `Packet.splice` inserts a certified continuation into a saved instruction
  spine. Its proved reassociation preserves the complete channel, both
  returned allocator components, and the approximation recurrence.

`QromTargetInduction.actual_with_cursors` exposes the existing child offset
equations. The original `actual` signature is preserved as a wrapper, so
earlier resource and access proofs continue to use the same interface.

## Approximate source specifications

`QromQuantumSpecTransport.compiled_spec` combines the all-depth compiler
certificate with the existing source-specification transport. Its conclusion
includes the actual source execution, actual saved-target interpretation, a
zero compiler-error bound, and a reusable implication from a proved source
specification to the automatically transformed quantum specification:

```
SpecErrorEmission.block compiler continuity source
target error = compiler error + continuity * source error.
```

The retained source error can be nonzero. Zero local lowering error does not
erase it. The generated packet supplies a finite resource-map continuity
bound; the written continuity expression must dominate the effective bound
used by the existing guard-erasure theorem. Fresh-input, postcondition wire
support, guard avoidance, and expression/budget checks remain explicit
`GuardErasedSpec.Inputs` obligations. They contain no target quantum
correctness assumption. They have not been discharged for every parsed
corpus specification in this milestone.

`QromQuantumFamily.correct` supplies a fully admitted contiguous layout for
every natural depth and width, including zero width. Its physical capacities
are chosen from the reservations above, and its input arrays are arbitrary.
This establishes a usable family of instances rather than relying only on
abstract admission premises.

## Remaining integration

Automatic dispatch of this recursive semantic certificate through all
Examples/Shor callers, parsed full-program source-spec application, and
written continuity ceilings still need integration. No new `.qppm` file is
marked fully verified here. Corpus-wide zero-origin private SSA/access and
capacity admission, and the remaining saved resource/outcome rows, remain
separate work. Quantum compiler correctness does not silently discharge those
columns or prove the source algorithm.

The aggregate is `RecursiveQuantumCompilation`; isolated build, source
provenance, declaration verification, and audit-test evidence are stored in
`RecursiveQuantumCompilationEvidence/`.

The final aggregate passed **4,216 build jobs**. All **452 tracked
declarations** were accepted, including **36 new declarations**. All **21
Python audit tests** passed. The source check covers **889 inputs**, including
**873 Lean modules** and **11 stamped readers**, with no hash mismatches,
missing/rejected exports, unresolved paths, or unrecorded dependencies. The
build followed the fresh snapshot; source verification completed at
`2026-09-10T20:13:29Z`.
