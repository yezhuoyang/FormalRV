# FTQ-VM: independently audit the printed schedule

FTQ-VM answers: **can this physical schedule fit this declared machine?** It
reads `.sysprog` directly and recomputes storage, service demand and completion.
It does not trust the compiler's resource totals or simulate quantum amplitudes.

```mermaid
flowchart LR
  P["Program + machine + contracts"] --> R["Independent parser"]
  R --> L["Allocation / ownership ledger"]
  R --> S["Time and service reservations"]
  L --> V["Admit or report a violated constraint"]
  S --> V
```

## Run a real, small audit

From the repository root, Python's standard library is enough for the detailed Python VM
(a test oracle; [which result admits](#choose-the-evidence-you-need)):

```powershell
python3 -m ftq_vm run-sysprog FormalRV/Examples/SystemAudit/factory.sysprog --json
python3 -m unittest ftq_vm.test_sysprog
```

The factory example has **4 peak physical qubits** and finishes at **6,000 ns**:
one resident data qubit, one prepared output and two factory workspace qubits.
The workspace is explicitly released; a completed factory job does not free it.

For large programs with retained loops and calls:

```powershell
python3 -m ftq_vm run-symbolic FormalRV/Examples/SystemAudit/factory.sysprog --json
```

The launcher builds the independent OCaml engine with Dune and Zarith. See
[setup and symbolic limits](SYMBOLIC_OCAML.md). No compiler or Lean library is
linked into this engine. Python records hashes of the program, executable and
external inputs. A stage folder is read through the shared stage reader.

## Choose the evidence you need

**Which result admits.** The OCaml VM (`run-symbolic`, `ocaml/resource_vm.ml`) is the evaluator of
record: paper verdicts and point folders take its output only. The Python VM (`run-sysprog`,
`sysprog.py`) and the analyses built on it (`guard_paths` and the other Python audits) are test
oracles: a `PASS` from them is a comparison result, not an admission, and they are to be retired
once the rules only they check are ported to the OCaml VM (owner decisions of 2026-10-10 and
2026-10-11; [evaluator inventory](../docs/maintenance/EVALUATOR_INVENTORY_2026-10-11.md)).

| Path | How it works | What a pass establishes |
|---|---|---|
| `run-sysprog` (Python VM, oracle) | Separate Python parser and bounded operation expansion | Detailed physical resource/protocol checks for supported concrete programs: lifetime, routing, records, decode readiness, services and call reservations |
| `run-symbolic` (OCaml VM, evaluator of record) | OCaml interval arithmetic and compositional loop/call summaries | `RESOURCE_VALIDATED`: resource upper admission of the printed schedule under its declared model |
| `python3 -m ftq_vm.guard_paths FILE.sysprog` (Python, oracle) | Bounded enumeration of retained guard paths | Resource admission on every explored potential path, with fixed interfaces |

The native engine does **not** establish route-before-gate causality, classical
record SSA, the full protocol interface, quantum correctness, fault tolerance or
schedule-independent lower bounds. Its record timing checks are narrower than
complete classical causality. The detailed Python executor rejects retained
runtime guards; use the dedicated bounded path auditor for those small cases.
A `RESOURCE_BOUND` result from `--bounds-only` is conditional and reports
`full_resource_validation: false`.

## Watching a long run

A paper listing can take hours. `FORMALRV_VM_PROGRESS_EVERY=S` writes one line to stderr every S
CPU seconds, and a last line at exit:

```text
PROGRESS statements 21976/36198 (60.7%) frames ~68.2% cpu=17s  program > @36437 1/1 > zhRecycled > @36331 4/5 > for m 0/1 > ...
PROGRESS done statements 33006/36198 cpu=50s
```

- **statements**: the listing's statements the walk has reached at least once, of all of them.
  It only grows. It ends below 100%, because alternatives that are never walked are not reached.
- **frames**: an estimate over the walk's frontier, mixed-radix from the outermost frame: a body's
  node (`@line k/n`), a loop's trips before the region being walked (`for v k/n`), and a gadget's
  walk (its name). It assumes the nodes of a body, and the trips of a loop, cost alike, and it
  restarts a frame when a region is walked again after a split. It shows position, not a
  forecast.
- The frontier lists the outermost 8 frames and the innermost 6.

The line is diagnostics only: nothing the walk computes reads it. `vm_equiv`'s `progress`
configuration (the line at every tick) gives the same verdicts as the VM without it, and
`ocaml/test/progress_lines.ml` checks the verdict byte for byte with and without the line. The older
switches stay: `FORMALRV_VM_PROGRESS=1` (a counter line every 5,000,000 nodes) and
`FORMALRV_VM_DIAG=FILE` with `FORMALRV_VM_DIAG_EVERY=S` (the walk stack and counters, rewritten to
FILE).

## The resource model

Time is an integer number of **nanoseconds**. An operation reserves resources
on a half-open interval $`[s,s+D)`$, so a service ending at $`t`$ is available to the
next operation at $`t`$. Explicit allocation/release actions at the same time keep
source order: allocating before releasing can raise the memory peak.

For $`N`$ items transferred or prepared in $`D`$ ns, the reserved rate is

```math
r(N,D)=\left\lceil\frac{1000N}{D}\right\rceil\quad\text{items/µs}.
```

The six service axes are gate slots, factory slots, decoder slots, classical
bits/µs, routed qubits/µs and prepared ancillas/µs. Overlapping reservations add.
Physical qubits use a separate live-allocation ledger. An ancilla register's
width is its address space, **not** the simultaneous number of physical qubits.
Releasing storage permits capacity reuse; it does not permit reusing a retired
allocation identity.

Let $`A(t)`$ contain the reservations that have started but not yet finished
at time $`t`$. For every time and service capacity $`C_j`$, the checker requires

```math
\sum_{i\in A(t)} r_{ij}\le C_j.
```

For finite intervals it suffices to inspect event boundaries, processing service
ends before starts. The Lean service layer proves the corresponding sweep rule.
The independent executable implements its own checks; its report is not a Lean
proof or a premise supplied to one.

## Instruction and system-call reference

The following are **body fragments**, not standalone programs. They need the
machine, register declarations, contracts and earlier preparation/readout shown
in the linked complete examples. `ancilla[0:2]` is inclusive: three qubits.
Fences use Python highlighting for readability; these are SysProg instructions.

Let $`G_1,G_2,M,A,R,D,F,U`$ denote the declared 1-qubit, 2-qubit, measurement,
reset/preparation, routing, decoder, magic and frame-update latencies.
All named quantum operands must be live and available; physical storage remains
charged until release. Explicit record reads/writes add classical traffic.

| Instruction | Duration | Reservation or state change |
|---|---|---|
| `H`, `S`, `Sdg`, `X`, `Z` | $`G_1`$ | One gate slot; exclusive named qubit |
| `CNOT`, `CZ`, `CY` | $`G_2`$ | One gate slot; two exclusive named qubits; detailed VM requires a completed route |
| `measure basis=X` / `basis=Z` | $`M`$ | Exclusive qubit; output record and its classical traffic; no gate-slot charge in this model |
| `request_ancilla count=N` | $`A`$ | Allocate N explicit identities; preparation rate $`r(N,A)`$; ready at completion |
| `release_ancilla count=N` | 0 | Release exactly those live allocations; retire their identities |
| `route` | $`R`$ | Exclusive operands and routing rate $`r(N,R)`$ |
| `decode_syndrome rounds=k` | $`D`$ normally | One decoder; input classical traffic; marks records decoded at completion |
| `request_magic state=... with ...` | $`F`$ | One factory slot, explicit workspace, preparation bandwidth and factory-declared internal services |
| `pauli_frame_update` | $`U`$ | Exclusive named operands; record traffic for the conditional form |
| `parity bits=N` | $`U`$ | N input bits plus one output bit of classical traffic; creates a ready parity record |

`rounds=k` records the positive round count; it does not simply multiply the
fixed decoder latency. The sized and streamed forms below have separate rules.
Opaque `idle_extract` and `ppm_rotate` are refused: expand them into an explicit
physical implementation instead of assigning them zero cost.

### Prepare, use, release

From [prepare_release.sysprog](../FormalRV/Examples/SystemAudit/prepare_release.sysprog):

```python
@0 ns     request_ancilla count=3 ancilla[0:2]
@1000 ns  H ancilla[0]
@1100 ns  release_ancilla count=3 ancilla[0:2]
```

With `reset_ns=1000`, this needs 3 qubits and 3 qubits/µs during preparation.
Moving H to 999 ns violates readiness. Releasing all three at 1100 ns returns
the storage; their virtual names cannot be allocated again.

### Route, gate, measure, decode, correct

Illustrative body fragment with two resident data qubits; latencies are
$`R=1000,G_2=200,M=300,D=2000,U=50`$ ns:

```python
@0 ns     route data[0:1]
@1000 ns  CNOT data[0], data[1]
@1200 ns  measure basis=Z data[1] -> c[0]
@1500 ns  c[0] -> decode_syndrome rounds=1
@3500 ns  c[0] -> pauli_frame_update X data[0]
```

Routing reserves 2 qubits/µs. The measurement writes at 1500 ns; the decoded
result is usable at 3500 ns. The frame update reads one bit over 50 ns, reserving
20 bits/µs. A machine with only 10 bits/µs must reject that last operation.
The model charges conservative interval reservations, not average throughput.

### Compute a parity

With both records already decoded:

```python
@3500 ns  c[0:1] -> parity bits=2 ⊕ v < 2 . (c[v] ∧ 1) -> c[2]
```

At a 50 ns frame latency, two inputs plus one output reserve 60 bits/µs.
The native engine understands supported parity families and selected masks;
unsupported or too-large forms cannot be assumed to have precise read sets.
See the [record scheduling examples](../FormalRV/Examples/RecordScheduling/README.md).

### Produce a magic state

From the complete factory example above:

```python
@0 ns     request_ancilla count=1 ancilla[0]
@1000 ns  ancilla[0] request_magic state=|T> with ancilla[1:2]
@6000 ns  release_ancilla count=2 ancilla[1:2]
@6000 ns  release_ancilla count=1 ancilla[0]
```

The output is prepared first. The magic request acquires workspace and occupies
one factory slot over production, adding the factory's gate, decoder and
bandwidth reservations. The factory implementation and its error guarantees
are authored assumptions, not derived from a `request_magic` opcode.

Both engines support T and CCZ requests. The native engine also accepts
`|AutoCCZ>` with a mandatory `spec factory_autoccz`; CCZ selects
`spec factory_ccz` when present, otherwise `spec factory`. An accepted request
does not prove magic-state consumption provenance or distillation fidelity.

### Larger decoder inputs and ongoing maintenance

```python
@5000 ns  c[0:7] -> decode_syndrome rounds=4 input_ns=1000 ns
```

With decoder latency 2000 ns, this completes at 8000 ns. It reserves one decoder
and $`r(8,1000)=8`$ bits/µs throughout the 3000 ns job. Transfer time cannot be
hidden inside an undersized compute interval.

The native extension `decode_syndrome ... streamed window_ns=W ns` reserves
its decoder service from the beginning of the arrival window through completion;
it does not charge that record transfer again at decode. Optional decoder
throughput can require multiple decoders. `request_ancilla ... patch` and its
matching release charge whole maintained blocks under `spec maintenance`,
including helper qubits and services while live. Resident data is maintained
for the run when that contract is present. These are explicit model contracts,
not automatically inferred syndrome circuits. See
[streaming maintenance](../FormalRV/Examples/StreamingMaintenance/README.md) and
[native format details](SYMBOLIC_OCAML.md).

## Calls and loops: why summaries matter

A call must fit its declared span, qubit budget and service envelope. Borrowed
inputs are counted once; private storage and returned outputs remain explicit.
The detailed Python path locks the full call footprint for its span. The native
path can use proved-by-analysis first/last-use windows for borrowed intervals,
falling back to the full call when a window cannot be resolved. These are
different admission policies, not interchangeable certificates.

Supported loops are summarized without expanding every trip. The native engine
checks affine address regions, lifetime boundaries, overlaps and repeated
record timing, with exact big integers for large scalar values. Unsupported
shapes and exhausted limits refuse. A parameter witness checks that instance;
a bounded-table result covers only its explicitly reported table domain.

## Reproducibility and trust boundary

Keep the program, machine, contracts, parameter inputs, compiler receipt and
VM result together. A successful run applies to those exact inputs. Changing
a machine capacity is a new assumption, not a repair to the paper's estimate.
The VM checks the supplied workload; a missing paper routine can still be
missing from an otherwise valid schedule.

Useful focused checks:

```powershell
python3 -m unittest ftq_vm.test_sysprog
dune runtest --root ftq_vm/ocaml
```

The literal engine, native engine, negative controls and Lean certificates give
different evidence. Agreement is valuable but does not prove the executables
bug-free. A scheduled upper bound is also not a lower bound excluding a better
schedule; that requires a separate unavoidable-work or dependency argument.
