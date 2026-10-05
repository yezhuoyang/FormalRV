# Paper inputs for QEC → SysProg

The selected papers are Cain–Xu 2026 (`Library/2603.28627`), Gidney 2025
(`Library/2505.15917`), and Gidney–Ekerå 2021 (`Library/1905.09749`).
`profiles.json` records architecture requirements read from their local TeX sources.
It is not a complete machine declaration or a resource certificate.

Run `python scripts/vm_audits/audit_paper_architectures.py --output
FormalRV/Audit/Resource/PaperInputs/readiness.json` from the repository root. Exit 1 means
the paper compilation inputs are not ready. The report hashes the actual inputs,
checks source anchors, inventories QEC declarations and reuses the independent VM
parser to identify current SysProg admission failures.

## Selected architectures

| Profile | Codes and capacity from the paper | Remaining implementation input |
|---|---|---|
| Cain–Xu RSA space-efficient | LP24 memory, BB18 processor/factory, d=7 cultivation; 11,033 physical qubits | Heterogeneous surgery and a shared batch factory |
| Cain–Xu RSA time-efficient | P=1160, assumed 30% rate and distance 20; approximately 102,000 qubits | Concrete code blocks and high-rate PPM implementations |
| Gidney 2025 RSA-2048 | d=25 hot surface patches, yoked cold storage; six factories; one-million-qubit budget | Cold-storage/yoke protocols and explicit service assumptions |
| Gidney–Ekerå 2021 RSA-2048 | d=27 computation and d=15 first-level factories at the optimized point; approximately 20 million qubits | Exact estimator layout and explicit service assumptions |

Cain–Xu has two profiles, not two different papers. Its 9,739-qubit medium-memory
architecture is not the LP24 RSA-2048 space-efficient point. The 97-day architecture
uses the earlier Gidney–Ekerå arithmetic with carry-lookahead addition; its rate-based
physical estimate does not specify concrete code block sizes. The incomplete `90_...qec`
and `91_...qec` architecture exercises have been deleted. Actual LP24 and BB18
extraction inputs are in `components/CainXu2026Codes`; the reusable BB18 declaration
is in `FormalRV/QEC/Codes/BB18.qec`. Missing protocols must not be replaced with
distance-3 surface code.

## Machine interpretation

The papers' stabilizer periods (1 ms for Cain–Xu, 1 us for the other two) are targets
to derive from physical schedules. They must not be emitted as primitive `cycle_ns`.
The 10 us classical reaction time is an end-to-end target, not a measurement of decoder
latency alone. Gate/decoder slot counts, the three bandwidths and the decomposition
into primitive latencies require additional, explicitly labelled assumptions.

Five Cain–Xu factory blocks do not mean five independent factory jobs. The ten CCZ
outputs of the concrete factory share three encoded output blocks. P=1160 is logical
CCZ parallelism, not a physical gate or decoder capacity. With two cultivation batches,
the nominal P=1160 production duration is 240 reference code cycles, not 120.
The factory's freed blocks and cultivation qubits must be explicitly returned before
their operation-zone reuse. No `factory_tiles` machine field is used.

`scripts/vm_audits/paper_factory_reference.py` evaluates the original GE2021 estimator's two
layout functions at distances 27/15, 1 us stabilizer period, 10 us reaction time and
two 1024-bit runway pieces. It obtains 28 independent CCZ factories, a 13-by-7 logical
patch footprint per factory (142,688 physical qubits) and a nominal 135,000 ns period.
The report hashes the original estimator and records its function locations. This
does not yet provide a timed distillation implementation or bound stochastic retries.

The LP/BB distances stated as upper bounds are not proved lower bounds on protection.
The paper's extrapolated noise performance and retry assumptions remain separate from
deterministic SysProg resource admission. Likewise, an expected factoring time is not
a hard upper bound on one attempt or on every sequence of retries.

## Current boundary and next compiler work

The legacy `80_`, `70_`, and `60_` QEC/SysProg files and their provisional machine
inputs have been deleted. They used distance-3 surface-code surrogates, not the
selected paper architectures. Readiness tools now report the missing complete
physical implementations explicitly. The paper algorithm `.prog` and `.qppm`
sources are retained; their presence does not establish physical admission.
The original OCaml production driver consumes QPPM and constructs QEC internally.
The new `compiler/bin/qec_sys.ml` entry point reads a strict QEC text fragment directly,
requires machine and system-contract files, and invokes the same R2 lowering. Actual
paper-distance extraction components and its precise supported boundary are documented
in [components/README.md](components/README.md). Heterogeneous paper code families,
their physical protocols and complete canonical text reconstruction remain open.
Unsupported high-rate surgery remains an explicit refusal.

The first complete paper input now entering this text path is
[GE2021/program.qec](GE2021/program.qec), regenerated from its existing arithmetic
QPPM at distance 27. The reader reconstructs its canonical product surgery and
logical ancilla/state/rotation syntax. [GE2021/README.md](GE2021/README.md) records
the direct-compiler/VM audit, missing arithmetic contracts and the concrete encoded
preparation bandwidth mismatch. This does not supersede the NOT_READY status of
the missing full-paper SysProg implementations or establish a paper resource theorem.

Before a full paper resource theorem, every selected gadget must have an independently
proved local contract and an admitted implementation. Start with the actual paper's
extraction, memory/processor transfer and factory interfaces, then compose its caller.
Use the existing VM and canonical Lean resource certificates throughout.

The obsolete scratch regeneration of `CainXu2026.qppm` using provisional inputs was
stopped after the task changed to direct QEC compilation. It produced no accepted
fresh SysProg. This is not recorded as a compiler refusal or a successful compilation.

Validation on 2026-09-12: the four paper-input tests pass, including changed-source
anchor rejection and the original estimator geometry check. Together with the five
mixed-ordering VM controls, the focused run passes nine tests. `readiness.json`
intentionally reports NOT_READY and the current missing gadget contracts; the audit
returns exit 1 rather than claiming compilation or resource admission.
