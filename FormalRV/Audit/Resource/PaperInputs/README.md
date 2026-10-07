# Machines and physical components

[Audit guide](../../README.md) · [GE2021](../../GidneyEkera2021/README.md) · [Gidney2025](../../Gidney2025/README.md) · [Cain–Xu](../../CainXu2026/README.md)

This catalog records paper architecture inputs and reusable physical components. **A code extraction test is not a complete factoring run.** For current whole-program status, use the paper guides above; older readiness reports here describe their saved inputs.

| Paper point | Architecture to preserve | Main modeling boundary |
|---|---|---|
| GE2021 RSA-2048 | Distance-27 computation, distance-15 first-level factories, about 20 M qubits | Explicit service rates, scheduling and success/retry assumptions |
| Gidney2025 RSA-2048 | Distance-25 hot patches, yoked cold storage, six factories, 1 M qubits | Full hot/cold protocols and resource admission |
| Cain–Xu small RSA | LP24 memory, BB18 processing/factories, distance-7 cultivation, 11,033 qubits | Complete heterogeneous transfers and batch supply |
| Cain–Xu time-efficient RSA | P = 1,160, rate-based code premise, about 102,000 qubits | Concrete high-rate surgery and code realization |

## Why explicit machine inputs matter

A “1 µs cycle” does not specify gates, routing, readout, reset or decoder throughput. Those must be declared individually. Likewise, 1,160 logical CCZ states are not 1,160 physical qubits or a decoder-capacity limit.

For example, two components may each fit a machine separately but exceed its decoder limit when overlapped. Full-program checking must include resident blocks, maintenance, output lifetimes and factory workspace at the same time.

| Start here | Contents |
|---|---|
| [Physical components](components/README.md) | Extraction circuits, machines and recorded VM checks |
| [LP24 / BB18](components/CainXu2026Codes/README.md) | Actual code constructions and their protection limits |
| [GE2021 input history](GE2021/README.md) | Dated preparation, capacity and execution-input investigations |
| [Architecture profiles](profiles.json) | Source-backed roles and parameters, not complete machine certificates |
| [Earlier resource-status report](OCAML_RESOURCE_STATUS.md) | Historical component/protocol scope |

## Reproduce a catalog check

From the repository root:

```powershell
python scripts/vm_audits/audit_paper_architectures.py --output compiler/_scratch/paper-readiness-20261007.json
python scripts/vm_audits/audit_cainxu_code_blocks.py --help
```

The architecture checker returns a failure status when its selected compilation inputs are incomplete. That result concerns the catalog's exact inputs, not every later paper-root candidate. Inspect each audit tool's options before regenerating evidence.

Noise thresholds, protection distances and stochastic retries remain separate from deterministic resource validation. In particular, an expected factoring time is not a hard deadline for every attempt.
