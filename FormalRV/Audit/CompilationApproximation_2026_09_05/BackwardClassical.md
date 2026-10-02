# Descending measurement, local frames, and VM admission

The backward compiler producer now reuses the existing measurement and locally
applied frame certificates. Descending loop bodies may combine private-record
allocating gates, symbolic rotation approximation, public measurement outcomes,
and feedforward. The added leaves do not assume a target quantum theorem.

`GuardedRegionBackward.of_exact_id` derives preservation of earlier private
intervals from an existing exact capsule with an identity resource map. The
measurement, printable single-Z measurement, and retained-frame factories lift
their existing packets through this theorem. Their scalar placement, freshness,
workspace, and capacity requirements remain generated obligations. The backward
frontend selects these leaves and reuses its existing composition rules.

## Same-target compiler and VM theorem

`ClosedProductionFrontend.Generated.correct_with_vm` combines the existing
quantum compiler theorem with actual circuit record admission and the existing
`AccessCapacity.Admitted` interface. It returns the source interpretation, saved
target interpretation, allocated circuit, circuit-record uniqueness and bounds,
VM safety, and the compiler's quantitative lowering bound for the same target.

`Generated.approximate_source_with_vm` transports the assumed-proved source
quantum specification through that same result. It reuses `SpecErrorEmission.block`:

```
target error = compiler bound + continuity bound * source error.
```

The input obligations are explicit: source spec, well-formed error expressions,
fresh input resources, scalar bounds, writer support, generated compiler
conditions, record layout, SSA, definite assignment, and capacities. Target
quantum correctness is a conclusion. This endpoint proves the quantum assertion
column; it does not infer exact outcome probabilities or every retained
classical/resource clause from approximate quantum correctness.

`VMExecution` quantifies over every measurement-choice trace. Reads must follow
a creation on that path, creations must be unique in each VM namespace, and
every accessed handle must lie below its declared capacity. The available-handle
set starts empty. Data qubits remain outside this SSA interface.

`RecordInputs.of_output` allows these checks to use a cached AST with a proved
equality to the generated target. Reusing the existing reflected-data and
sealed-certificate patterns avoids rebuilding the large producer during theorem
application. The cache provides syntax only; the kernel checks its target pin.

## Explicit private names

This regression exposed a distinction between the raw PPM syntax and its fresh
interpreter allocation. The raw H lowering writes `m[0], m[1]` three times. Its
allocated quantum channel can be correct while those emitted names violate the
VM's SSA convention.

`PrivateRecordEmission.materialize` is a small, untrusted syntax producer that
assigns explicit names from zero, retargets private controls, and preserves loop
and branch structure. It reuses existing width and loop-layout calculations.
Unresolved calls must already have been scoped. A result is not a proof:
the compiler certificate must validate its actual allocated circuit, and the
independent SSA/access checks must accept its addresses. The current client
discharges both requirements. This pass is not wired into all corpus emitters,
and no universal renaming-correctness theorem is claimed.

The raw single-iteration writes are proved to be

```
[0, 1, 0, 1, 0, 1]
```

and strict private SSA is proved to reject them. For two descending iterations,
the materialized writes are

```
[6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5].
```

Descending execution uses the upper reserved interval first; the namespace
still starts at zero and does not reuse a handle.

## Parametric clients and regressions

`BackwardClassicalRegression` compiles a descending loop with body
`H(q[n+i]); Rz(q[n+i], k); measure(q[n+i], c[i]); if c[i] then X(q[n+i])`.
The loop count `n` and rotation parameter `k` remain arbitrary. Its quantum
conditions are discharged with one `qppm_solve_closed` invocation. The same
target has proved zero-origin capacities `anc = 3*n`, `m = 6*n`, and `c = n`.

Interpreter placement is explicit: data end `2*n`, ancilla base `2*n`, private
record base `5*n`, and syndrome workspace `14*n`, with `14*n < dim`. The
allocated private interval is `[5*n, 14*n)`: its `9*n` records include `3*n`
preparation-reset records in addition to the `6*n` explicit private outcomes.
These are distinct counts and are not silently identified.

`BackwardClassicalTransport` proves compiler correctness, quantum source-spec
transport, and zero-trip behavior. `BackwardPrintedClassical` reuses the existing
`DJTransport.measNorm` normalization and proves the same admission and source-spec
transport for the printable single-Z form. These clients use explicit syntax;
this milestone does not introduce an additional parsed `.prog`/`.qppm` pair.

Negative tests prove rejection of raw private-name reuse, repeated public
outcomes, a frame whose outcome was written only conditionally, and insufficient
public capacity. They do not grant conditional writes as unconditional definitions.

## Scope and evidence

This milestone adds no fully verified corpus program. All-depth Lookup quantum
certificate construction, whole-program Examples/Shor semantics, corpus-wide
private-name materialization and SSA/capacity admission, and remaining saved
resource-row proofs are still unfinished. Existing source-error and local-frame
conventions are retained.

Validation evidence is recorded in `BackwardClassicalEvidence/`, using the
`BackwardClassical` aggregate, a fresh dependency snapshot, and the existing
checked-export validator.

The final aggregate passed **4,191 jobs**. All **377 tracked declarations** were
accepted, including **36 added in this milestone**. The **21 Python tests** passed.
All **864 inputs** match the checkout and isolated snapshot, including **848 Lean
modules** and **11 stamped file readers**. There are no missing/rejected exports,
unrecorded dependencies, unresolved paths, or hash mismatches. The final build
follows the snapshot and includes the proof-only certificate-sealing change to
the earlier `BackwardProductionRegression` client.

The canonical report is
`BackwardClassicalEvidence/BackwardClassical.validation.json`; the adjacent source
manifest, source check, build log, exit status, and Python test log record its inputs.
