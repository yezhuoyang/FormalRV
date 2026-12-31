# Cain–Xu: full-program inputs and provenance

[System resources](../README.md) · [Gap guide](../../README.md)

The paper-root stages contain the whole Shor program, with the decoded lookup and one address zone for every lookup window. The inputs below are the ones a compile of it reads; the listing they give is installed as `CainXu2026.sysprog/` ([system resources](../README.md) has the compile, the VM's verdict and the digests).

## Generate a fresh candidate

From the repository root after building the compiler:

```powershell
python3 scripts/regenerate_paper_listings.py --papers CainXu2026 --dump --out compiler/_scratch/readme-cainxu-20261007
```

The script reads the installed QEC stage, current machine, system contracts and paper-point inputs. It saves the candidate, checker logs and optional dump under scratch and does not install them. With the environment below it gives the installed listing byte for byte; [`../../Tools/Reproduce/reproduce.sh`](../../Tools/Reproduce/reproduce.sh) runs it, compares the result with `CainXu2026.sysprog/` and runs the VM by pieces.

On a machine with about 16 GB free, set the compiler's heap budget first; the script passes its environment to the compiler. Without it the compile is stopped for memory, although its data fit. The installed listing was compiled with the compiler's own allocation check off, which changes no byte of the listing and saves time and memory:

```powershell
$env:FORMALRV_HEAP_BUDGET_MB = 8500
$env:SYSC_C5 = "off"
```

The budget is what the 32 GB development machine needed; a machine with more memory needs none.

| Stage | md5 of the joined text (LF) |
|---|---|
| `CainXu2026.qppm` | `fe4056ef881c3e63d5d2e3d7c235ca2d` |
| `CainXu2026.qec` | `e98613270e3ccba258ae2e9b57f0d62b` |
| `CainXu2026.sysprog` | `a9731c027573a4318c53add9d0e317c4` (on [`../Standard/`](../Standard/README.md), the machine and contracts of the seven-audit standard; this folder's machine and contracts are those before it) |

| Input | Meaning |
|---|---|
| [Machine](CainXu2026.machine) | Explicit latencies and permissive capacities; not a proved paper machine |
| [System contracts](CainXu2026.sysspec) | Compiler admission budgets and factory declarations |
| [Paper point](CainXu2026.paper_point.inputs) | Parameter/input instance used for this lane |
| [Semantic point check](../../../Semantic/Validation/PaperPointRequires.lean) | The source's requirements at its certified witness |

## How the lower stages were generated

`CainXu2026.qppm` is the rule-based compilation of the source (`prog_passes write CainXu2026`; the Lean module
`Semantic/Compilation/ArtifactIsTheCompilation.lean` pins it to the pass chain). `CainXu2026.qec` is its lowering
to LP24, run from the repository root:

```text
prepare_qec FormalRV/Audit/CainXu2026/CainXu2026.qppm --code LP24 --distance 24
  --codes-from FormalRV/Audit/Resource/PaperInputs/components/CainXu2026Codes/LP24/extraction.qec --requires
  --opt synth-rotations --opt grid-layers --opt fuse-cx --opt fuse-cz --opt fuse-ccz --opt fuse-toffoli
  --opt dead-port-read --opt fuse-cx-pair --opt reset-read --opt fuse-hcxh --opt autoccz --opt fuse-fanout
```

Stages are folders read through `scripts/program_sources.py`; joining or splitting by hand, or reading only a
stage header, does not reproduce the complete program. The system contracts hold one entry per lookup gadget
(`decodedQROMSegCoh` and its five parts) with the same permissive budget line as the other gadgets.

## Factory contracts (2026-10-07, our decision: "as consistent as possible with the paper")

`spec factory_ccz` follows the paper's time-efficient architecture (P = 1,160), re-derived here from its inputs:

| Field | Value | Source |
|---|---|---|
| `factories` (machine) | 1,160 | P states distilled and consumed at once (`main.tex:753, 780`) |
| `latency` | 240,000,000 ns | one batch = 8 x 15 x n_batch = 240 code cycles at n_batch = 2 (`:763, :780`), 1 ms per cycle (`:177, :226`) |
| `workspace_qubits` | 46 per state | five factory blocks of P logical qubits at rate 30 % (`:774, :776`), N = n + floor((n - k)/2) = 5,220 each (`:270`), plus P / n_batch = 580 cultivation patches of 73 qubits (`:614, :626, :776`): 68,440 qubits = 59.0 per state; the three output blocks (13.5 per state) excluded because the output is charged separately below |
| `output_qubits` | 15,834 (OURS) | three LP24 blocks: our `.qec` layout puts the CCZ output in LP24 blocks; the paper keeps it in factory-code blocks (13.5 per state) and teleports it with one ZZ layer (`:763`). An overcharge of ours until R1 lays the output in a factory-code family |

Labels: with 1,160 independently started slots the VM may stagger production and overlap it with consumption; the
paper produces a new batch only when the previous one is consumed (`:770`), so this model favours the paper slightly.
The T-state `spec factory` (IQFT rotation synthesis) has no counterpart in the paper, which charges Toffolis only
(`:194, :211`): it stays, labelled OURS. Gates, decoders and bandwidths of both factory specs are not stated by the
paper (OURS).
