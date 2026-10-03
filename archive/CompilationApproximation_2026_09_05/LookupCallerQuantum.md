# Whole-program Lookup quantum compilation

The saved `Examples/Lookup/Lookup.qppm` now has quantum-specification
transport for its recursive segment gadget, coherent wrapper, and root
program at every recursion depth. The authored source quantum theorem and
explicit scalar admission imply the target quantum theorem. The source and
target programs, libraries, and specifications are independently parsed from
the saved files.

This milestone closes the Lookup wrapper/root **quantum** integration gap.
It does not certify every specification column or extend quantum coverage
to all other Examples/Shor programs.

## Direct source-theorem reuse

`LookupWholeProgram.from_source` takes the original source root's
`PendingCompiler.SourceAt` and `Meaning.specTriple` theorem. It concludes
the existing parsed `programTarget` quantum specification for the actual
compiled target interpreter result. The client need not prove a specialized
source algorithm: `LookupOriginalSource.elaboration` and `execution` connect
parameter specialization to the original root execution in the same bound
environment.

`LookupCallerData.compiled_root` checks the actual compilation equality
after parameter substitution. Its source/target wrapper body pins, gadget
lookups, argument lists, and root syntax pins are kernel checked. This
includes the frontend's physical record base `ctlW + 1` for the authored
logical `cb = 0`; the proof does not substitute physical zero for that base.

`LookupSavedCallerSpec.coherent` proves the saved coherent-wrapper quantum
row. `LookupSavedCallerSpec.program` proves the saved root row from a
specialized source theorem, and `LookupWholeProgram.from_source` supplies
the direct original-source convenience interface. All three saved quantum
rows, including the segment row from `QromAllDepthSavedSpec`, now have
all-depth transport.

The root interpretation specializes parameter expressions for the existing
closed-branch scoper. The saved program retains its loops and calls; no
unrolled replacement program is authored or substituted into the file.

## Encapsulation and local frames

`LookupCallerPackets.coherent` reuses `QromAllDepthQuantum.actual` for the
real recursive callee output. It applies `ScopedStructuralCall.guarded_packet`
at the actual source call boundary and the existing target scoper call rule.
The wrapper adds no quantum operation, allocation, or error amplification.

`LookupCallerPackets.program` prepends the root's `X` using the existing
`RetainedFramePacket` theorem. Its target frame is actually applied in the
local interpreter. It consumes no preparation sites or private records;
the returned allocator state of the recursive call is retained. The
sequence proof uses the established resource/error recurrence, including
the source/target amplification factors.

`LookupCallerSpatial` reuses the segment's parsed wire proof for the coherent
and root pre/postconditions. The original amplitude family remains
arbitrary. Input cleanliness, postcondition locality, and exclusion of
temporary outcome guards are proved from scalar placement, without adding
target semantic premises.

## Admitted family and physical capacities

`LookupWholeProgram.family` covers every natural recursion depth `d` and
output width `W`, with arbitrary arrays and amplitudes. Its only remaining
premise is the original source quantum theorem. It supplies the compiler
lookup, fuel, geometry, and physical capacity facts automatically.

The contiguous placement is inherited from `QromQuantumFamily`:

```
address start = 0                 scratch start = d
destination start = 2*d           destination stride = 1
control = 2*d+W                   public records start = control+1
D = control+1+(2^d-1)
sites = 3*W*2^d + 39*(2^d-1)
slots = 9*W*2^d + 117*(2^d-1)
ab = D                           mb = D+sites
M = mb+slots                     dim = M+1
source fuel = 16*d+66             target fuel = 95*d+514
```

Width/depth zero are supported by the compiler theorem. This does not assert
that the source algorithm's authored positive-width/depth requirements hold
in those cases. General placements remain covered by the scalar-admission
endpoint; admission is not inferred from insufficient source-only bounds.

## Approximation and the saved operation row

The actual saved Lookup source row has no approximation annotation, and
its lowering is exact. The exact-source bridge checks that absence before
using the zero-source-error theorem.

`LookupCallerApproximate.program` also supplies whole-program transport for
a proved reannotation of the same source assertions with inherited error.
It connects to the original source execution and retains the generated
formula:

```
target error = compiler error + continuity * source error
```

The parsed spatial obligations are discharged. The remaining `BudgetInputs`
require well-formed real nonnegative expressions and a continuity expression
dominating the packet's resource-map bound times the reset-map factor. A
closed parametric formula for that multiplier remains unfinished. This
result does not silently change a saved exact row into an approximate one
or assume a source error has already been proved.

`LookupProgramResources.saved_row` reuses
`RecursiveQromSavedRows.lookup_program`, with its parameter bindings proved
for the exact environment used by the quantum theorem. It certifies the
actual printed operation bound, its count values, boundedness of all
resource executions, and existence of a finite resource execution. The
root overhead is one frame. Its zero synthesis-error resource field bounds
compilation alone; inherited source approximation is handled by the
separate total-error transformation above.

## Remaining work

Whole-program quantum integration for other Examples and the three Shor
artifacts remains open. Written parametric continuity ceilings,
corpus-wide printable SSA/access and capacity admission, and remaining
resource/outcome columns also remain open. Physical allocation and quantum
correctness are not a proof of all printable resource-handle conventions.
No additional file is marked fully verified across all columns.

For the next milestone, reuse the all-depth packet through callers and
their existing syntax/placement adapters. The Lookup root/wrapper semantic
assembly, original-source bridge, parsed support proof, and same-environment
operation-row binding are now accepted and should not be reopened.

## Validation

Aggregate: `LookupCallerQuantum`. Evidence:
`LookupCallerQuantumEvidence/`.

- 4,244 successful build jobs.
- 504 accepted tracked declarations, including 34 new declarations.
- 21 passing audit tests.
- 919 matching dependency inputs: 901 Lean modules and 14 stamped readers.
- No rejected/missing exports, mismatched hashes, unrecorded target inputs,
  or unresolved literal paths.

Source verification: `2026-09-10T20:55:27Z`.
Manifest SHA:
`79c3cbeb0a0f56c7c760cf8f829727ab808b66e6bf53e7e264c372fb5e116611`.
Build-log SHA:
`4ef6f57b452a5b6c754f8cd49ec38badf2756a6f7cb1618d6c3c78ac0ce7b7f6`.
The full report is `LookupCallerQuantum.validation.json`.
No build remains active in
`C:/Users/yezhu/.codex/scratch/FormalRV-compiler-closure-20260910`.
