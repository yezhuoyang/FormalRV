# Work out a system program's resources by hand

[Project overview](../../../README.md) · [Examples guide](../README.md) · [VM and syscalls](../../../ftq_vm/README.md)

These small, saved programs expose the costs of preparation, routing, measurement,
decoding, factories, and concurrent jobs. They use **illustrative machine
assumptions**, not estimates for a paper or hardware device.

Each example below shows real SysProg syntax and its authored resource contract.
The excerpts omit the common machine header; run the linked complete fixture.
Python highlighting is used for readability; SysProg is its own language.

## The common machine

| Capacity | Assumption |
|---|---:|
| Physical qubits | 8 |
| Simultaneous gates / decoders / factories | 2 / 2 / 2 |
| Classical bandwidth | 32 bits/us |
| Routing bandwidth | 4 qubits/us |
| Ancilla preparation bandwidth | 10 qubits/us |

| Operation | Duration |
|---|---:|
| One-qubit gate / two-qubit gate | 100 / 200 ns |
| Measurement | 300 ns |
| Ancilla preparation / routing | 1000 / 1000 ns |
| Decoding / magic request | 2000 / 5000 ns |
| Frame update | 50 ns |
| Release | 0 ns |

Timestamps are absolute. A range such as `ancilla[0:2]` includes both endpoints:
it names **three** qubits. Declared data qubits are resident at entry. Ancillas
count from allocation until release, including time spent preparing or waiting.

The VM rounds each request's bandwidth upward:
`rate = ceil(1000 × transferred items / duration in ns)`.
It adds the rates of overlapping requests and checks them against the machine.
Averages over the whole program cannot establish this condition.

## 1. Preparation, release, and physical reuse

[prepare_release.sysprog](prepare_release.sysprog) prepares three qubits, uses
one, then releases all three:

```python
spec program:
  resource { qubits: 3 total, runtime: 1100 ns }
program[data: 0, ancilla: 3, c: 0, syndrome: 0]:
  @0 ns  request_ancilla  count=3  ancilla[0:2]
  @1000 ns  H  ancilla[0]
  @1100 ns  release_ancilla  count=3  ancilla[0:2]
```

The preparation requires `3 / 1 us = 3 qubits/us`. All three qubits remain live
while H runs on one of them. Peak space is **3 qubits** and completion is
`1000 + 100 = 1100 ns`. Release adds no duration.

In [reuse.sysprog](reuse.sysprog), two batches share physical capacity:

```python
spec program:
  resource { qubits: 4 total, runtime: 2000 ns }
program[data: 0, ancilla: 8, c: 0, syndrome: 0]:
  @0 ns  request_ancilla  count=4  ancilla[0:3]
  @1000 ns  release_ancilla  count=4  ancilla[0:3]
  @1000 ns  request_ancilla  count=4  ancilla[4:7]
  @2000 ns  release_ancilla  count=4  ancilla[4:7]
```

Release precedes the next allocation at the shared boundary. The eight virtual
identities therefore need **4 physical qubits / 2000 ns**. Releasing a qubit frees
capacity; its old identity remains retired.

**Try a failure:** move the first example's H to 999 ns: `QUBIT_BUSY`.
In the reuse example, replace the second batch's `ancilla[4:7]` by
`ancilla[0:3]` in both lines: `SSA_REALLOCATION`.

From the repository root:

```sh
python -m ftq_vm.sysprog FormalRV/Examples/SystemAudit/prepare_release.sysprog
python -m ftq_vm.sysprog FormalRV/Examples/SystemAudit/reuse.sysprog
```

## 2. Routing, measurement, decoding, and feedback

[gates_decode_frame.sysprog](gates_decode_frame.sysprog) contains a complete
dependency chain:

```python
spec program:
  resource { qubits: 2 total, runtime: 3650 ns }
program[data: 2, ancilla: 0, c: 1, syndrome: 0]:
  @0 ns  H  data[0]
  @0 ns  S  data[1]
  @100 ns  route  data[0:1]
  @1100 ns  CNOT  data[0], data[1]
  @1300 ns  measure  basis=Z  data[1]  -> c[0]
  @1600 ns  c[0] -> decode_syndrome  rounds=1
  @3600 ns  c[0] -> pauli_frame_update  X data[0]
```

H and S overlap, so their combined elapsed time is 100 ns. The rest of the chain
waits for completed inputs:

| Interval | What becomes ready at its end |
|---|---|
| 0–100 ns | Both one-qubit gates |
| 100–1100 ns | Route for the two-qubit gate |
| 1100–1300 ns | CNOT |
| 1300–1600 ns | Raw measurement record `c[0]` |
| 1600–3600 ns | Decoded record |
| 3600–3650 ns | Conditional X frame update |

Thus `100 + 1000 + 200 + 300 + 2000 + 50 = 3650 ns`, with **2 resident qubits**.
Measurement does not deallocate its data qubit.

Routing two qubits over 1000 ns needs 2 qubits/us. The measurement writes one bit
over 300 ns, requiring `ceil(1000/300) = 4 bits/us`. The frame reads that bit over
50 ns, requiring **20 bits/us**. Decoding and feedback therefore have resource
costs as well as readiness obligations.

| Change to a copy | Why the VM rejects it |
|---|---|
| Remove the route | `ROUTE_REQUIRED`: CNOT lacks a completed route |
| Decode at 1599 ns | `RECORD_NOT_READY`: measurement is unfinished |
| Update the frame at 3599 ns | `DECODE_REQUIRED`: decoding is unfinished |

```sh
python -m ftq_vm.sysprog FormalRV/Examples/SystemAudit/gates_decode_frame.sysprog
```

Expected: `final_time=3650 ns, peak_qubits=2, reserved_peak_qubits=2, operations=7`.

### Compute a classical parity

A parity combines classical records without allocating another qubit. This is an
**illustrative body fragment**, not an extra saved fixture. Assume `c[0]` and
`c[1]` are decoded by 2300 ns, `c[2]` is a fresh declared output, and frame latency
is 50 ns. Increase classical bandwidth to at least **60 bits/us**; the common
32-bits/us machine above is insufficient.

```python
@2300 ns  c[0:1] -> parity bits=2 ⊕ v < 2 . (c[v] ∧ 1) -> c[2]
```

The intended Boolean result is `c[2] = c[0] XOR c[1]`:

| `c[0]` | `c[1]` | `c[2]` |
|---|---|---|
| 0 | 0 | 0 |
| 0 | 1 | 1 |
| 1 | 0 | 1 |
| 1 | 1 | 0 |

The request transfers **two inputs plus one output**:
`ceil(3 × 1000 / 50) = 60 bits/us` during 2300–2350 ns.
The new record is ready at **2350 ns**, with no added qubits, gate slots, or decoder
slots. The resource VM checks traffic and readiness; the truth table states the
operation's Boolean meaning, not a quantum-state simulation.

**Try a failure:** 59 bits/us gives `SERVICE_CAPACITY`. Starting at 2299 ns while
decoding is unfinished gives `DECODE_REQUIRED` in the literal Python VM.

The existing [native parity tests](../../../ftq_vm/test_ocaml_record_parity.py)
exercise three inputs plus one output—`4 × 1000 / 50 = 80 bits/us`—and an
insufficient-bandwidth control. With the [native VM prerequisites](../../../ftq_vm/README.md):

```sh
python -m unittest ftq_vm.test_ocaml_record_parity
```

## 3. A factory needs workspace as well as output

[factory.sysprog](factory.sysprog) supplies an explicit implementation contract:

```python
spec factory:
  resource { output_qubits: 1 total, workspace_qubits: 2 total, latency: 5000 ns, gates: 1 total, decoders: 1 total, classical_data_bandwidth: 1 bits/us, qubit_routing_bandwidth: 1 qubits/us }
spec program:
  resource { qubits: 4 total, runtime: 6000 ns }
program[data: 1, ancilla: 3, c: 0, syndrome: 0]:
  @0 ns  request_ancilla  count=1  ancilla[0]
  @1000 ns  ancilla[0] request_magic  state=|T>  with ancilla[1:2]
  @1000 ns  H  data[0]
  @6000 ns  release_ancilla  count=2  ancilla[1:2]
  @6000 ns  release_ancilla  count=1  ancilla[0]
```

The output qubit is prepared first. The magic request acquires two additional
workspace qubits and holds them through production. During that interval:

- Space is `1 data + 1 output + 2 workspace = 4 qubits`.
- Completion is `1000 + 5000 = 6000 ns`.
- The factory reserves one factory slot and its stated internal services.
  Its one gate slot plus the overlapping H require **two gate slots**.
- Output and workspace both need explicit release.

The machine's magic duration and factory latency are both 5000 ns in this
fixture. The contract is an illustrative accounting assumption; it does not prove
that the factory produces a sufficiently accurate magic state.

**Try a failure:** change `with ancilla[1:2]` to `with ancilla[1]`:
`FACTORY_WORKSPACE`. Removing the workspace release gives `ANCILLA_LEAK`.
Reducing the machine to one gate slot gives `SERVICE_CAPACITY` even though only
one ordinary gate is printed.

```sh
python -m ftq_vm.sysprog FormalRV/Examples/SystemAudit/factory.sysprog
```

Expected: `final_time=6000 ns, peak_qubits=4, reserved_peak_qubits=4, operations=5`.

## 4. Overlap determines demand

[overlap_preparation.sysprog](overlap_preparation.sysprog) starts the second
preparation before the first finishes:

```python
spec program:
  resource { qubits: 7 total, runtime: 1500 ns }
program[data: 0, ancilla: 7, c: 0, syndrome: 0]:
  @0 ns  request_ancilla  count=4  ancilla[0:3]
  @500 ns  request_ancilla  count=3  ancilla[4:6]
  @1000 ns  release_ancilla  count=4  ancilla[0:3]
  @1500 ns  release_ancilla  count=3  ancilla[4:6]
```

From 500 to 1000 ns, both preparations are active: **7 live qubits** and
`4 + 3 = 7 qubits/us` of preparation bandwidth. The program finishes at **1500 ns**.

**Try a failure:** reduce `ancilla_bandwidth` from 10 to 6 qubits/us.
The VM reports `SERVICE_CAPACITY`, with required 7 and capacity 6.
The whole-program average, `7 / 1.5 ≈ 4.67 qubits/us`, would miss this overload.

```sh
python -m ftq_vm.sysprog FormalRV/Examples/SystemAudit/overlap_preparation.sysprog
```

The same rule applies to other concurrent services:

| Saved fixture | Hand calculation | Result | Rejected machine change |
|---|---|---|---|
| [parallel_routes](parallel_routes.sysprog) | Two two-qubit routes need `2 + 2 = 4 qubits/us`; parallel gates add 200 ns | 4 qubits / 1200 ns | Routing bandwidth 4 → 3 |
| [parallel_decoders](parallel_decoders.sysprog) | Two 300 ns measurements, then two concurrent 2000 ns decodes | 2 qubits / 2300 ns | Decoder slots 2 → 1 |
| [parallel_factories](parallel_factories.sysprog) | Two outputs plus two workspaces of size two; two concurrent 5000 ns jobs after preparation | 6 qubits / 6000 ns | Factory slots 2 → 1 |

For example, the complete operation body of `parallel_decoders` is:

```python
spec program:
  resource { qubits: 2 total, runtime: 2300 ns }
program[data: 2, ancilla: 0, c: 0, syndrome: 2]:
  @0 ns  measure  basis=X  data[0]  -> syndrome[0]
  @0 ns  measure  basis=Z  data[1]  -> syndrome[1]
  @300 ns  syndrome[0] -> decode_syndrome  rounds=1
  @300 ns  syndrome[1] -> decode_syndrome  rounds=1
```

Each measurement reserves `ceil(1000/300) = 4 bits/us`, so their overlap needs
**8 bits/us**. Reducing classical bandwidth to 7 also fails, even with enough
decoder slots. Each completed syndrome is decoded before return.

```sh
python -m ftq_vm.sysprog FormalRV/Examples/SystemAudit/parallel_routes.sysprog
python -m ftq_vm.sysprog FormalRV/Examples/SystemAudit/parallel_decoders.sysprog
python -m ftq_vm.sysprog FormalRV/Examples/SystemAudit/parallel_factories.sysprog
```

## What is checked, and what is not

The independent Python VM reads the actual program, derives durations and service
demand, tracks allocation and record readiness, and checks the authored bounds.
It does not accept the hand calculations or a compiler's printed census as proof.

[expected.json](expected.json) records all 14 hand-calculated observations.
[Proofs.lean](Proofs.lean) constructs the corresponding Lean resource certificates
from these files; the VM supplies no premise to those proofs. It also proves
separate lower bounds for independently admitted retimings of the same instruction
multiset. For the factory example, its loose **2-qubit / 5000 ns** lower bounds
do not turn the observed **4-qubit / 6000 ns** schedule into an optimality result.

From the repository root:

```sh
python -m unittest ftq_vm.test_sysprog
lake build FormalRV.Examples.SystemAudit.Proofs
```

The [VM regression tests](../../../ftq_vm/test_sysprog.py) exercise early use,
missing routes/decoders/releases, insufficient capacity, and contract errors.
Saved or previously passing checks must be rerun after input changes.

These results concern the modeled resource and protocol conditions. They do not
prove quantum-state evolution, noisy decoding, factory fidelity, universal
compiler correctness, or a complete paper resource claim. The former
`LowerBoundScopeControls.lean` is retired; it is not current proof evidence.
See [bound semantics](BOUND_SEMANTICS.md) for the distinction between a feasible
schedule and a claim about all schedules, and [public calls](../PublicFrames/README.md)
for private-memory reservations across gadget boundaries.
