# CainXu2026: inputs and provenance of the full-program stages

[System index](../README.md)

`FormalRV/Audit/CainXu2026/CainXu2026.qec` is the whole program `CainXu2026.qppm`, compiled by the canonical
compiler; nothing is pruned or reduced.

## `.qppm → .qec` (installed 2026-10-04)

```
python scripts/program_sources.py join FormalRV/Audit/CainXu2026/CainXu2026.qppm CainXu2026.qppm
compiler/_build/default/bin/prepare_qec.exe CainXu2026.qppm --code LP24 --distance 24 \
  --codes-from FormalRV/Audit/Resource/PaperInputs/components/CainXu2026Codes/LP24/extraction.qec --requires \
  --opt synth-rotations --opt grid-layers --opt fuse-cx --opt fuse-cz --opt fuse-ccz \
  --opt fuse-toffoli --opt dead-port-read --opt fuse-cx-pair --opt reset-read --opt fuse-hcxh --opt autoccz \
  -o CainXu2026.qec
python scripts/program_sources.py split CainXu2026.qec FormalRV/Audit/CainXu2026/CainXu2026.qec
```

- Compiler: working tree at `03d76a3f`. Joined stage: 12,348,115 bytes, md5 `cd44247853e4b7307b8ddd1d872d1615`.
- The `--opt` list is GE2021's `.qec` list (owner decision 2026-10-04) minus two passes, both limitations of
  our compiler on a code with many logical qubits per block, not properties of the paper:
  - `pipeline-carry`: `prepare_qec` refuses it on this program,
    `Spacelike_chain.Unsupported("the box has no logical read to clone")`;
  - `fuse-fanout`: `prepare_qec` accepts it, but the staged `.qec → .sysprog` compiler then refuses the result,
    "`cPrepMasked`: a family member names the symbolic logical index `(rv_database + qecParam8 + rv_fan18)%1480`".
    The fused family is `X[LogicalAncilla[0][0]] * Π_i X[LogicData[(base+i)/1480][(base+i)%1480]]` over consecutive
    logicals, so several members lie in one LP24 block, while the staged compiler's family merges assume distinct
    blocks (the `blocks=distinct` side condition, the concurrent cat ladders, C2's family simulation). Lifting the
    refusal alone would be unsound; support needs sequential ladders within a block and C2 instances with shared
    blocks. Conservative for the audit: unfused fan-outs cost more time, never less.
- The previous stage (2026-10-02, `--opt synth-rotations` only, md5 `2991f93ee3f8d2c95c35a5978b0b6178`) lowered
  every CX and Toffoli as separate rotations; its compiled listing's declared runtime at the paper point was
  2.9 × 10⁸ days. It was replaced, not installed further.

## `.qec → .sysprog`

`python scripts/regenerate_paper_listings.py --papers CainXu2026 --dump`: the staged compiler with GE2021's pass set
plus `adaptive-pitch,independent-trips`, background maintenance, `--point CainXu2026.paper_point.inputs`.

| File | What |
|---|---|
| `CainXu2026.machine` | the machine (unlimited capacities, 1 ms cycle class latencies); no paper claim |
| `CainXu2026.sysspec` | loose admission contracts for every gadget and the program; not claims |
| `CainXu2026.paper_point.inputs` | the Lean-proved RSA-2048 point (`Semantic/Validation/PaperPointRequires.lean`, evaluated) |
| `final_compile_run*`, `staged_compile_*`, `replay_*` | logs of every full compile and replay, kept as evidence |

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
