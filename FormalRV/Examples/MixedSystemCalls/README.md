# Nested calls and loops mixed with caller system calls

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These are hand-authored resource/protocol workloads. They exercise the existing system semantics;
they do not claim a particular logical algorithm, T-injection implementation, or error-rate guarantee.
Every file declares its machine, factory, gadget, and program specifications with explicit units.

## Program structure

The outer program loop calls `checkedPair` on `data[0]`. That gadget has its own two-iteration
loop: call `probe`, consume its decoded syndrome in a frame update, then apply H. Each `probe`
allocates a named ancilla, routes it, executes CNOT and measurement, releases it, and decodes.

While `checkedPair` runs, the caller prepares a magic output on separate ancillas, runs a factory,
releases its workspace, routes and measures the output with `data[1]`, releases the output,
decodes the classical record, and updates the frame. The caller subsequently routes `data[0]`
and `data[1]` and executes CNOT after the gadget has returned. The next outer iteration uses
fresh virtual names and the same two data qubits.

The first iteration of `mixed_two.sysprog` is:

| Time (ns) | Gadget on data[0] | Caller activity |
|---|---|---|
| 0–1000 | First probe ancilla preparation | Magic output ancilla preparation |
| 1000–6000 | Probe, decode, frame, H; second probe begins at 5350 | Magic production; two workspace qubits held |
| 6000 | Gadget continues | Explicit workspace release |
| 6000–7000 | Gadget continues | Route data[1] and magic output |
| 7000–7200 | Gadget continues | CNOT |
| 7200–8200 | Gadget continues | Measure magic output into c[0] |
| 8200 | Gadget continues | Explicit magic output release |
| 8200–10200 | Gadget continues | Decode c[0] |
| 10200–10250 | Gadget continues | Frame update on data[1] |
| 10700 | `checkedPair` returns | Route both data qubits until 11700 |
| 11700–11900 | Returned | CNOT on both data qubits |
| 11900 | Next outer iteration starts | Next outer iteration starts |

One probe takes `1000 + 1000 + 200 + 1000 + 2000 = 5200 ns`. Its caller adds a
50 ns frame update and a 100 ns H, giving 5350 ns per inner iteration and 10700 ns
per `checkedPair` call. Routing and CNOT after return add 1200 ns.

## Concrete upper bounds and independent lower bounds

| File | Outer iterations | Peak qubits | Concrete completion | Required classical bandwidth | Universal time floor |
|---|---:|---:|---:|---:|---:|
| `mixed_two.sysprog` | 2 | 6 | 23800 ns | 40 bits/us | 10000 ns |
| `mixed_three.sysprog` | 3 | 6 | 35700 ns | 40 bits/us | 15000 ns |
| `bandwidth_tradeoff.sysprog` | 2 | 6 | 23900 ns | 21 bits/us | 10000 ns |

The third program moves the caller's frame update from 10200 ns to 10700 ns in each
iteration. This is a **500 ns shift**, but only **50 ns extends the iteration**, because
the original schedule already waited for the gadget's 10700 ns return before joining.
The join route consequently starts at 10750 ns, and the outer period becomes 11950 ns.

All three programs have a universal **5-qubit lower bound**. Their two data qubits are
never released, and every magic request simultaneously needs its output qubit and two
workspace qubits. The concrete overlapping schedule additionally holds one probe ancilla,
giving six. Ten or fifteen virtual ancilla names across the outer loop do not mean that
all those qubits are simultaneously allocated. Only the two data qubits remain at completion.

The time floors come from one non-pipelined factory slot and 5000 ns of factory work
per outer iteration. They quantify over every independently admitted schedule with the
same instruction multiset. Neither emitted timestamps, loop periods, nor runtime upper
specifications are lower-bound premises. These floors are not claimed to be tight.

## Machine constraints and encapsulation

| Resource | Machine capacity | Why it is needed |
|---|---:|---|
| Physical qubits | 6 total | Two data, one probe ancilla, one magic output, two workspace |
| Factory jobs | 1 total | One 5000 ns production job at a time |
| Gate service | 2 total | Gadget reservation plus factory or caller gates |
| Decoder service | 2 total | Gadget reservation plus factory or caller decoding |
| Classical bandwidth | 40 or 21 bits/us | Whole-call frame-update reservation plus caller traffic |
| Routing bandwidth | 4 qubits/us | Gadget reserves two; caller routes two |
| Ancilla preparation bandwidth | 2 qubits/us | Gadget reservation plus caller preparation/workspace |

The primitive latencies are 100 ns (1q), 200 ns (2q), 1000 ns (measurement, preparation,
and routing), 2000 ns (decoding), 5000 ns (magic production), and 50 ns (frame update).

Each operation reserves `ceil(payload * 1000 / duration_ns)` bandwidth over its half-open
service interval. A frame update reading one bit in 50 ns therefore needs 20 bits/us.
`checkedPair` reserves this maximum over its entire 10700 ns span. In the fast schedule,
the caller's frame update overlaps that reservation, requiring 40 bits/us even though
the actual primitive traffic peaks at only 21 bits/us. Inspecting the callee's internal
idle gaps to admit the caller at a lower bandwidth would break encapsulation.

The slower schedule puts the caller frame update after gadget return. Its maximum is
then 20 bits/us for the gadget plus 1 bit/us of caller/factory traffic, so 21 bits/us
is sufficient. Quantum data ownership remains exclusive for the full call span too.

Factory slot occupancy ends at production completion. Physical workspace does **not**
disappear automatically: the explicit two-qubit release returns it. The magic output
is released separately after its measurement completes.

## Proof and audit

`Proofs.lean` reads the actual three files through the canonical certificate command.
Each `complete_certificate` retains physical admission, the authored budget, source
completion, whole-call ownership, and recursive service/memory reservations. It proves
the exact hand observations, all service constraints at every time, final releases,
and both universal lower bounds. These examples use the existing expanded source
checker; they do not claim automatic construction of a modular mixed-event proof plan.

`PersistentFootprint.lean` adds three reusable rules over the existing lifetime semantics.
Persistent inputs remain live, all occupied operands/workspace are live at their instruction,
and retiming cannot remove their simultaneous storage requirement. No new interpreter or
custom axiom is introduced. The VM is independent evidence, never a Lean proof premise.

Ten invalid controls exercise early return-boundary access, a use inside the callee's
internal idle gap, sharing its data, frame use before decode completion, early or omitted
workspace release, and insufficient classical/routing/ancilla bandwidth or qubit capacity.
`Controls.lean` uses the machine binding, completion, ownership, service, physical, and
program-budget checks, and also requires a valid program to be accepted.

From the repository root:

```text
python -m ftq_vm run-sysprog FormalRV/Examples/MixedSystemCalls/mixed_two.sysprog --json
python -m ftq_vm.audit_mixed_calls --lean --report compiler/_scratch/resource-review/MIXED_CALLS_AUDIT.json
```

The audit checks hand expectations, fresh Lean elaboration and cleanliness gates,
the independent VM, negative controls, Python regressions, and before/after hashes
of the local proof import closure and source inputs.

`MIXED_CALLS_AUDIT.json` is PASS at this checkpoint: three positive files, ten invalid
controls, 44 clean example/control declarations, three generic storage-floor rules,
and 130 Python tests. All 270 recorded input hashes were rechecked after the run.
Recheck those hashes before relying on the report after further edits.

## Check this example

The local [Proofs.lean](Proofs.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.MixedSystemCalls.Proofs
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
