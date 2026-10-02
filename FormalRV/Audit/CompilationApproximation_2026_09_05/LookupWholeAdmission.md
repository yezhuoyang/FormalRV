# Whole-program Lookup admission

The saved Lookup root now has a single source-spec endpoint that combines
quantum approximation transport, record freshness and capacity, path-sensitive
access, and the saved retained-operation resource row. The proof works at
every natural recursion depth and width in the established contiguous layout.
The caller supplies the original source quantum theorem only.

## Reusable join

`ScopedExecutionAdmission.admitted` attaches syntax resource certificates to
an already proved successful `ClosedBranchInterpretation.denoteExact` result.
It uses the actual scoper and fresh allocator. Its `Execution` witness pins
the scoped output, allocated circuit and interpreted command together.
Consequently, the resource result cannot describe a different execution from
the quantum result. No new quantum semantics or approximation premise is
introduced by this join.

`Resources` reuses `RecordAllocationCapsule`, `SSAReservation.Within`, and
`AccessSummary.Verified`. It carries the public record interval, zero-origin
ancilla reservations, private slot count including resets, and definite
assignment from an empty initial handle set. The resource-free data-frame
rule preserves these certificates while keeping the frame in the execution.

The execution witness proves physical record writes are distinct and below
the admitted capacity. Its private-shape theorem partitions these writes
into the original public writes and freshly allocated private records.
`Resources.handles` bounds every ancilla/public read as well as creation;
the existing path-sensitive proof includes measured conditionals and frame
updates, and does not make skipped writes available.

`relative_indices`, `Execution.public_indices`, and `Execution.private_indices`
prove distinct zero-origin indices after subtracting explicit placement
offsets, with exact reconstruction of physical addresses. This is a theorem
about the allocator's placed intervals. It is not a claim that all printable
private `m` names are globally unique before fresh allocation.

## Lookup application

`LookupCallerResources` lifts the existing all-depth segment allocation,
public-record, ancilla and access certificates through the actual saved
coherent wrapper and root frame. It checks the wrapper arguments and actual
root scoping; no recursive resource theorem is assumed by a client.

With

```
N = 3*W*2^d + 39*(2^d-1)
privateSlots = 3*N
publicCount = 2^d-1
L = 576^N * 2^(1+privateSlots)
```

the root uses the same `N` ancilla reservation and `privateSlots` capacity as
the segment. Its initial frame adds no fresh handle. Physical placement is
the existing explicit family: data limit, private start = data limit + N,
syndrome wire = private start + privateSlots, dimension = syndrome wire + 1.
Source positive-size requirements remain those of the source specification;
support for zero compiler parameters does not assert those requirements.

`LookupAdmittedProgram.approximate` retains the target allowance
`L * sourceError`. `exact_source` proves the canonical saved exact quantum
row together with admission. Both reuse the previously accepted whole-program
source transport; neither redoes the local or recursive quantum proof.

`LookupAdmittedSavedRows.program` additionally joins the independently read
resource row of `LookupExplicitError.qppm` with that same file's quantum
and admission results. Its inherited allowance is `1/8`, so the written
quantum error remains `L/8`. The operation row has zero synthesis error
because the Lookup lowering is exact; inherited source error is separate.
The operation certificate proves the written values, upper-bound mode,
all retained resource executions, and existence of a finite resource run.

A client obtains all these results by applying one theorem:

```lean
obtain ⟨actual, execution, quantum, operations⟩ :=
  LookupAdmittedSavedRows.program d W F ae sourceProof
```

The `execution` witness contains the concrete scoping/allocation pins and
record-admission facts. `quantum` is the parsed saved approximate quantum
row, and `operations` is the parsed saved retained-operation certificate.

## Scope remaining

This closes the whole-program Lookup join between its quantum theorem and
the existing record/access/capacity and operation certificates. It does not
close whole-program quantum transport for the other Examples or the three
Shor artifacts. Corpus-wide printable SSA, capacity declarations, and other
unconnected specification columns remain separate work. No additional file
is counted as fully verified across every specification column.

Aggregate: `LookupWholeAdmission`. Evidence: `LookupWholeAdmissionEvidence/`.
Verified 2026-09-10 at 21:58 UTC: 4,262 build jobs, 580 accepted tracked
declarations (19 new), 21 passing audit tests, and 939 matching dependency
inputs (920 Lean modules, 17 stamped readers). All 938 target inputs are
recorded; no missing/rejected exports, mismatches or unresolved paths.

Manifest SHA-256:
`217387bd4a48b1ccb075ff7019f410f403138b665705dbffddd61d2dc95c558b`.
Build-log SHA-256:
`37faa6c11a840aa061cfa3f2e729f772c4e7118b52a25b8d50268acf1346cc93`.
