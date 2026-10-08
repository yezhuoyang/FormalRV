# Scheduling: loops, calls and resource bounds

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

These small schedules let you check the arithmetic before running the VM: count
live qubits, mark each operation's time interval, and add demands that overlap.
The machine is an artificial test machine, not a paper's hardware estimate.
All commands below run from the repository root. Code blocks contain actual
SysProg fragments with Python highlighting; linked files supply the full machine
and contracts. SysProg ranges such as `ancilla[0:1]` include both endpoints.

## 1. Gate slots and bounded loops

[parallel_gates](parallel_gates.sysprog) has four resident data qubits, 100 ns
single-qubit gates and two gate slots:

```python
@0 ns    H data[0]
@0 ns    H data[1]
@100 ns  H data[2]
@100 ns  H data[3]
```

There are two waves of two gates: **4 peak qubits, 200 ns**. In
[gate_capacity](gate_capacity.sysprog), one slot forces four waves at 0, 100,
200 and 300 ns: **4 peak qubits, 400 ns**. The four gates require 400 gate-slot
nanoseconds. Dividing by two slots gives a lower bound, attained by the first schedule:

```math
T\ge\frac{4\times100}{2}=200\ \mathrm{ns}.
```

The saved [bounded_loop](bounded_loop.sysprog) fixture contains the same expanded
four-gate schedule. It records a finite-loop scheduling result; it contains no
retained loop. Its saved total is 200 ns. The current generator retains the
counter-dependent loop at 400 ns, so auditing the saved file and regenerating it
are different checks.

For a loop that remains visible, [nested_calls](../SystemAudit/nested_calls.sysprog)
repeats a 100 ns `pulse` on the **same** data qubit:

```python
for 2 <= i < 4 every 200 ns:
  for 5 <= j < 7 every 100 ns:
    @0 ns  call pulse(0)
```

Each loop has two trips. Periods shift from the lower bound, giving starts
**0, 100, 200, 300 ns**, not 900 ns from multiplying the written indices.
Four successive uses of one qubit give **1 peak qubit, 400 ns, 4 operations**.
The [empty-loop control](../SystemAudit/empty_loop.sysprog) uses bounds 5 to 3:
zero trips, zero runtime, but its declared resident data qubit still counts.

```sh
python -m ftq_vm.sysprog FormalRV/Examples/SystemScheduling/parallel_gates.sysprog
python -m ftq_vm.sysprog FormalRV/Examples/SystemScheduling/bounded_loop.sysprog
python -m ftq_vm.sysprog FormalRV/Examples/SystemAudit/nested_calls.sysprog
```

## 2. Concurrent services and decoder contention

[parallel_readout](parallel_readout.sysprog) measures two resident qubits, then
decodes each result. Measurement lasts 300 ns; decoding lasts 2,000 ns:

```python
@0 ns    measure basis=Z data[0] -> c[0]
@0 ns    measure basis=Z data[1] -> c[1]
@300 ns  c[0] -> decode_syndrome rounds=1
@300 ns  c[1] -> decode_syndrome rounds=1
```

With two decoders, both jobs finish at **300 + 2,000 = 2,300 ns**, using
**2 peak qubits**. With one decoder, [decoder_capacity](decoder_capacity.sysprog)
starts the second decode at 2,300 ns and finishes at **4,300 ns**. The measured
qubits remain allocated: completing a measurement is not a release.

Each measurement writes one bit over 300 ns. The model rounds each reserved rate
up: **ceil(1,000 / 300) = 4 bits/µs**, or **8 bits/µs** for the concurrent pair.
Each decoder reads one bit over 2,000 ns, reserving **1 bit/µs** after rounding.
Capacity must cover these overlapping reservations, not just average traffic.

**Negative check:** reduce `decoders: 2` to `decoders: 1` in the parallel schedule
without moving either job. Demand is still two, so the VM rejects it with
`SERVICE_CAPACITY`. Reducing classical bandwidth to 7 bits/µs similarly rejects
the simultaneous measurements. The existing test makes temporary variants and
cleans them up; it does not edit the fixtures:

```sh
python -m ftq_vm.sysprog FormalRV/Examples/SystemScheduling/decoder_capacity.sysprog
python -m unittest ftq_vm.test_scheduling_audit.SchedulingAuditTests.test_every_capacity_is_load_bearing
```

## 3. Retained calls and private memory

In [disjoint_calls](disjoint_calls.sysprog), `pulse` has a 1,000 ns span and
reserves one gate slot for that span, including its internal idle interval:

```python
gadget pulse[data: 1, ancilla: 0, c: 0, syndrome: 0](q) spans 1000 ns:
  @0 ns    H data[q]
  @900 ns  H data[q]
```

Two calls on data[0] and data[1] can start at zero. Their reservations require
two gate slots and finish at **1,000 ns**. Two calls on data[0] in
[shared_call_exclusion](shared_call_exclusion.sysprog) must occupy separate
whole-call intervals, so they finish at **2,000 ns**. The idle gap does not let
a caller borrow the callee's qubit.

[private_calls](private_calls.sysprog) instead calls a gadget that requests two
private ancillas, prepares them for 1,000 ns, applies a 100 ns H, and releases both:

```python
@0 ns     request_ancilla count=2 ancilla[base:base + 1]
@1000 ns  H ancilla[base]
@1100 ns  release_ancilla count=2 ancilla[base:base + 1]
```

| Saved schedule | Call starts (ns) | Peak qubits | Finish (ns) |
|---|---|---:|---:|
| [disjoint_calls](disjoint_calls.sysprog) | 0, 0 | 2 borrowed | 1,000 |
| [shared_call_exclusion](shared_call_exclusion.sysprog) | 0, 1,000 | 1 borrowed | 2,000 |
| [private_calls](private_calls.sysprog) | 0, 0 | 2 + 2 private | 1,100 |
| [private_call_capacity](private_call_capacity.sysprog) | 0, 1,100 | 2 private | 2,200 |

For the last row, only two physical slots exist: the second call must wait for
the first release. Private storage is reserved for the call's span; its physical
live interval can be shorter in other gadgets. The
[call-memory example](../CallMemory/README.md) isolates that difference.

```sh
python -m ftq_vm.sysprog FormalRV/Examples/SystemScheduling/private_calls.sysprog
python -m ftq_vm.sysprog FormalRV/Examples/SystemScheduling/private_call_capacity.sysprog
python -m unittest ftq_vm.test_scheduling_audit.SchedulingAuditTests.test_callee_idle_gap_remains_exclusive
```

## 4. Returned storage and caller cleanup

[returned_preparation](returned_preparation.sysprog) prepares one ancilla in a
1,000 ns call and transfers it to the caller. Its contract includes
`returned_ancilla_qubits: 1 total`; the gadget does not release the output.
The caller uses and releases two returned outputs:

```python
@0 ns     call prepareReturn(0)
@0 ns     call prepareReturn(1)
@1000 ns  H ancilla[0]
@1000 ns  H ancilla[1]
@1100 ns  release_ancilla count=1 ancilla[0]
@1100 ns  release_ancilla count=1 ancilla[1]
```

Two preparations overlap, followed by two overlapping H gates: **2 peak qubits,
1,100 ns**. Returning from a call changes ownership, not physical occupancy.
With only one slot, [returned_capacity](returned_capacity.sysprog) cannot start
its second call at 1,000 ns: the first output is still live during H. It starts
after the caller releases at 1,100 ns and finishes at **2,200 ns**, with
**1 peak qubit**. The existing negative control starts it early and checks
`QUBIT_CAPACITY`, required 2 versus capacity 1.

The preparation → H dependency gives a **1,000 + 100 = 1,100 ns lower bound**
for every legal retiming of the first fixture's operations. Its feasible schedule
attains that bound. The one-slot fixture has a checked 2,200 ns upper schedule;
this suite does not prove its matching capacity-dependent lower bound.

```sh
python -m ftq_vm.sysprog FormalRV/Examples/SystemScheduling/returned_preparation.sysprog
python -m ftq_vm.sysprog FormalRV/Examples/SystemScheduling/returned_capacity.sysprog
python -m unittest ftq_vm.test_scheduling_audit.ReturnedScheduleTests
```

## Upper bounds, lower bounds and proof scope

A passing replay establishes that **this schedule** fits its declared machine
and budget. A lower bound must apply to **every admitted retiming** of the same
work. It does not exclude a different quantum algorithm or a different instruction
implementation. A printed `runtime` field is an upper budget, not a lower-bound premise.

[Proofs.lean](Proofs.lean) reads the saved programs, checks resource admission,
and proves exact observations without using VM results as premises. Eight
fixtures have matching runtime lower bounds: `parallel_gates`, `gate_capacity`,
`dependency_chain`, `parallel_routing`, `bounded_loop`, `compiled_prepare_two`,
`returned_preparation` and `returned_magic`. No matching lower bound is claimed
for the other eighteen.

The [causal rules](../../QParamSpecSys/LowerBounds/CausalLowerBounds.lean) derive
finish-before-use from the lifetime interpreter. The
[source-retiming rules](../../QParamSpecSys/LowerBounds/SourceScheduleBounds.lean)
keep occurrence identities and the order on shared quantum/classical streams
while allowing independent operations to move. Service-work inequalities give
separate capacity bounds. [ParametricLoop.lean](ParametricLoop.lean) proves a
same-qubit loop needs at least `n × gate1q_ns` for every natural `n`, independently
of its printed period, including zero trips and zero period. This is a different
loop from the distinct-qubit `bounded_loop` fixture.

## Saved fixture catalog

[expected.json](expected.json) records these hand totals for the saved bytes.
They are reproducible with the independent Python VM. The
[compiler regression](../../../compiler/test/resource_schedule.ml) constructs
related inputs; changes to its current policy need not regenerate the same
listings, as the bounded-loop example illustrates.

<details>
<summary>All 26 saved schedules and their arithmetic</summary>

| Example | Peak qubits | Completion (ns) | Hand calculation |
|---|---:|---:|---|
| parallel_gates | 4 | 200 | Four 100 ns gates, two gate slots |
| gate_capacity | 4 | 400 | The same gates, one slot |
| dependency_chain | 2 | 200 | Two successive uses of data[0], alongside data[1] |
| parallel_preparation | 4 | 1100 | Two disjoint two-qubit preparations, then parallel H gates |
| preparation_bandwidth | 4 | 2100 | Preparation bandwidth 2 qubits/us serializes the requests |
| live_qubit_capacity | 2 | 2200 | The second request waits for explicit release |
| parallel_routing | 4 | 1200 | Two routes in parallel, followed by two CNOTs |
| routing_bandwidth | 4 | 2200 | Routing capacity admits only one two-qubit route at a time |
| parallel_readout | 2 | 2300 | Parallel 300 ns measurements and 2000 ns decodes |
| decoder_capacity | 2 | 4300 | One decoder serializes the two jobs |
| classical_bandwidth | 2 | 2600 | Both measurements finish by 600 ns, then parallel decodes |
| parallel_magic | 6 | 6000 | Prepare two outputs; run two factories with two workspace qubits each |
| factory_capacity | 4 | 11000 | One factory slot; release its workspace before the next job |
| disjoint_calls | 2 | 1000 | Two independent, retained 1000 ns calls |
| shared_call_exclusion | 1 | 2000 | The same borrowed qubit requires disjoint whole-call intervals |
| private_calls | 4 | 1100 | Two calls, each with two private ancillas |
| private_call_capacity | 2 | 2200 | Only one private call frame fits |
| returned_preparation | 2 | 1100 | Two returned ancillas, then parallel H gates and explicit caller release |
| returned_capacity | 1 | 2200 | One physical slot; a returned output stays live until caller release |
| returned_magic | 6 | 6100 | Two factories release workspace and transfer outputs, then parallel H gates |
| recycled_private_parallel | 2 | 2000 | Two calls reuse one private slot each |
| recycled_private_capacity | 1 | 4000 | One slot still serializes the whole calls |
| nested_recycled_private | 2 | 4000 | Recursive one-slot summaries |
| bounded_loop | 4 | 200 | Four constant loop trips on distinct qubits, two gate slots |
| compiled_prepare_two | 2 | 1100 | QEC allocation/preparation lowered through Rules2; both H gates overlap |
| compiled_prepare_five | 5 | 1300 | QEC preparation, then three rounds of at most two H gates |


</details>

The `compiled_prepare_two` and `compiled_prepare_five` fixtures record actual
physical lowering of QEC preparation, loop expansion and release insertion.
Their `.qec` and `.machine` siblings record the test inputs and assumptions.
They originate from constructed QEC ASTs, so these tests alone do not establish
correctness of the production text parser.

## Scheduler design and remaining limits

The [scheduler](../../../compiler/lib/legacy_r2/resource_schedule.ml) tries
critical-path, source-order and duration priorities and selects the shortest
candidate. Dependencies, live qubits and six service capacities constrain
placement. A release can enable an allocation at the same timestamp. Retained
calls hold their footprints and complete service profiles over their spans;
unsupported regions retain their input schedule with diagnostics. In particular,
counter-dependent or symbolic loops need not be flattened. A witness does not
silently specialize a symbolic source, and three scheduling heuristics do not
prove global optimality.

Private capacity uses a recursively summarized peak, while exclusion keeps the
union of private identities. Thus [recycled_private_parallel](recycled_private_parallel.sysprog)
uses two physical slots for two calls that each allocate two identities at
different times. [recycled_private_capacity](recycled_private_capacity.sysprog)
serializes them with one slot; [nested_recycled_private](nested_recycled_private.sysprog)
checks nested summaries. Returned outputs stay live until caller release;
nested transfers propagate, and releasing a borrowed input is refused.

Lean admission checks expanded primitive execution together with source-call
ownership, return, memory and service certificates. VM replay independently
checks named gadget budgets and transfers. A complete compositional refinement
of physical ownership/protocol state and universal quantum correctness of the
OCaml scheduling pass remain separate obligations. These fixtures establish
modeled resources and protocols, not stabilizer correctness or fault tolerance.
General symbolic scheduling, runtime branches, positive idle-maintenance and
complete DJ/Shor certificates are outside this suite's completed claims.

## Reproduce the complete saved audit

```sh
python -m unittest ftq_vm.test_scheduling_audit
python -m ftq_vm.audit --suite SystemScheduling --lean --report compiler/_scratch/resource-review/SCHEDULER_RESOURCE_AUDIT.json
```

The first command checks all 26 VM/hand pairs and negative controls. The second
also elaborates Lean certificates afresh, including the eight lower bounds and
the parametric loop proof, and hashes inputs before and after verification to
reject a changing snapshot. Use fresh elaboration after editing program inputs:
Lake alone does not track external `.sysprog` dependencies. These checks do not
rerun any full-paper audit.
