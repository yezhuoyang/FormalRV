# Cain–Xu: full-program inputs and provenance

[System milestone](../README.md) · [Gap guide](../../README.md)

The paper-root stages contain the whole Shor program. **Fresh generation and exact historical replay are different tasks.** M6 used the machine and contracts saved with M6; the `Full/` inputs have since changed.

## Generate a fresh candidate

From the repository root after building the compiler:

```powershell
python scripts/regenerate_paper_listings.py --papers CainXu2026 --dump --out compiler/_scratch/readme-cainxu-20261007
```

The script reads the installed QEC stage, current machine, system contracts and paper-point inputs. It saves the candidate, checker logs and optional dump under scratch and does not install them. It uses current pass options, including options added after M6. A successful compile still needs independent VM replay.

| Input | Meaning |
|---|---|
| [Machine](CainXu2026.machine) | Explicit latencies and permissive capacities; not a proved paper machine |
| [System contracts](CainXu2026.sysspec) | Compiler admission budgets and factory declarations |
| [Paper point](CainXu2026.paper_point.inputs) | Parameter/input instance used for this lane |
| [Semantic point check](../../../Semantic/Validation/PaperPointRequires.lean) | The source's requirements at its certified witness |

## Revisit M6

The [M6 directory](../Milestones/M6_s2_sccx_all) contains its saved machine and contracts, compiler revision/dirty-tree record, listing hash, logs and span calculations. Its recorded joined listing hash is `588bc66b09360f11254b4f6d14009578`; the saved point calculation is 571,649.725 days. Neither is a fresh replay in this documentation update.

The [QEC command record](../Milestones/M5_s2_sccx_all/r1_command.txt) includes fused fanout. The old October 4 recipe omitted it because shared-block families were then unsupported; that refusal is superseded. Current stages are read through `scripts/program_sources.py`; joining/splitting by hand or reading only a stage header does not reproduce the complete program.

M6's permissive capacities and open allocation checks prevent treating compilation as finite-machine validation. In particular, its factory contract differs from the current one below.

## Factory contracts (2026-10-07, owner decision: "as consistent as possible with the paper")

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
paper (OURS). Listings up to M6 used the earlier contract (latency 1,000 ns, workspace 257); M6's machine and
system spec are kept in `../Milestones/M6_s2_sccx_all/`.
