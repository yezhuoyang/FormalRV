# GE2021: component inputs and historical checks

[Current paper guide](../../../GidneyEkera2021/README.md) · [Current resource findings](../../../GidneyEkera2021/Resource/README.md) · [Machine catalog](../README.md)

This folder contains distance-27 preparation inputs and **component-level investigations from successive source revisions**. For the later full-program schedule and its qualified VM admission, use the current resource guide above.

| Investigation | What it establishes | Reproduction |
|---|---|---|
| [RSA-width readout](ResourceScale/README.md) | A readout component at the intended register scale | Commands and hashes in its guide |
| [Dense-layout capacity](FullDataCapacity/README.md) | A necessary space failure of an earlier layout | Historical source-linked audit |
| [Execution readiness](ExecutionReadiness/README.md) | Earlier source-contract/input conflicts and initial-data refusal | Saved input audit |
| [Workspace reuse](WorkspaceReuse/README.md) | Explicit machine and budgets for a repair candidate | Saved inputs and compilation report |

An old failure diagnoses its exact source/layout. It is not a failure of every later candidate or a refutation of the paper.

## Example: prepare a block without exceeding bandwidth

One distance-27 block needs 729 physical qubits. The [component machine](../components/GE2021Surface27/input.machine) allows **20 prepared qubits/µs** and a **400 ns reset**. Preparing all 729 in one request would exceed that service rate.

Instead, the allocation is divided into batches:

```math
b=\left\lfloor20\cdot\frac{400}{1000}\right\rfloor=8,\qquad
k=\left\lceil\frac{729}{8}\right\rceil=92,\qquad
T=k\cdot400=36{,}800\ \mathrm{ns}.
```

There are 91 eight-qubit batches and one final qubit. Every allocated identity remains live until release; batching fixes bandwidth without pretending the block is ready early.

The [allocation example](../../../../Examples/AncillaPreparation/README.md) records this 36,800 ns schedule and a 36,450 ns work/capacity floor. It tests **physical allocation only**. Preparing a particular encoded quantum state still needs its gate circuit and semantic proof.

## Continue from the component

| Example | Next obligation |
|---|---|
| [Encoded preparation](../../../../Examples/GE2021Preparation/README.md) | Construct the encoded state after allocation |
| [Shared preparation](../../../../Examples/GE2021PreparationShared/README.md) | Reuse extraction and compose its caller |
| [Distance-27 round](../../../../Examples/GE2021Round/README.md) | Check the actual extraction helper |
| [Readout](../../../../Examples/GE2021Readout/README.md) | Compose extraction, decoding and logical readout |

Follow each example's current proof index and `AUDIT.json` files. A historical certificate for one component does not establish the complete paper gadget, factory or factoring run.

## Reproduce current work

The [surface-component guide](../components/README.md#reproduce) gives a small, read-only replay with a hand calculation. For a fresh full-program candidate, after building the compiler, run from the repository root:

```powershell
python scripts/regenerate_paper_listings.py --papers GE2021 --out compiler/_scratch/readme-ge2021-20261007
```

That command uses the **paper-root** QEC and current machine/contracts, not this catalog's older experiment. It may take substantial time and memory. The [historical full-program recipe](../../../GidneyEkera2021/Resource/Reports/GAP_AND_SENSITIVITY_2026_10_02.md#9-reproducing) identifies the inputs and compiler snapshot behind the reported 16.30-day candidate.

<details>
<summary>Historical text-reader regressions and provenance</summary>

[QEC_INPUT_AUDIT.json](QEC_INPUT_AUDIT.json), dated September 15, records direct-reader tests, input/compiler/VM hashes and the following small canonical-surgery regressions:

| Code | Decoder latency | Recorded finish | Peak qubits |
|---|---:|---:|---:|
| Surface d=3 | 700 / 1,900 ns | 260,050 / 262,450 ns | 35 |
| Steane | 700 / 1,900 ns | 205,150 / 207,550 ns | 29 |
| Five-qubit | 700 / 1,900 ns | 146,050 / 148,450 ns | 23 |

These test the text-compilation path, not a substitute GE2021 workload. Two decoding jobs explain the 2,400 ns difference in each pair. The recorded controls also reduced machine capacities and checked that compiler errors preserve an existing output.

The [older input-audit script](../../../../../scripts/vm_audits/audit_ge2021_qec_input.py) is tied to a **33-gadget snapshot**. The catalog's `program.qec` currently contains **45 gadgets**, read through the shared stage reader. Running that script on today's input fails its snapshot assumptions; it is not a current reproduction command.

Later preparation records replaced the September source with straddled/partial exponent windows, per-bit inverse-QFT readout, Ekerå offset reduction, shared address workspace and record-parity unlookup. The [generation report](../../Reports/GENERATION_STATUS.json) and paper resource reports retain their own dates and hashes. A source or compiler change requires a new check; an old `PASS` does not transfer automatically.

</details>
