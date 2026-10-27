# The yoked outer-check workspace charged: 1,051,000 qubits, batch decodes

No longer the current point: [`../Counterfactual_q1051k_stream/`](../Counterfactual_q1051k_stream/README.md)
compiles this `.qec` with streamed decodes (16.11 d, the same peak). This folder's cold `.qec` and
`gadgets.sysspec` remain its inputs.

This is [`../PaperMachine_q1M/`](../PaperMachine_q1M/README.md) with the yoked code's outer-check workspace
charged. The outer checks of a yoked surface code are measured by lattice surgery through "an extra row and
column of workspace surface code patches" (arXiv 2312.04522 l.355–371). The paper's 430 qubits per logical
includes that workspace. `PaperMachine_q1M` measured each outer check on one ancilla, with no workspace
([gap study §3.3](../../Reports/GAP_ATTRIBUTION.md#33-the-cold-code-under-counts-its-outer-checks)). This point
charges it.

**Result (installed VM `9dabe3ba`, 2026-10-10).** The program no longer fits the paper's machine.
- **At 1,000,000 qubits the staged compiler refuses** before any ancilla is requested: "the data register
  (504158 qubits) and the measure qubits of its maintained blocks (502385) are 1006543 qubits, above the
  machine's 1000000".
- **At 1,051,000 qubits** (`paper_q1051k.machine`, every other field the paper's) the listing is
  **validated: 1,645,788,084,223,391 ns = 19.05 d, 1,050,388 peak qubits**, one factory at a time.

That is 50,388 qubits (5.0%) over the paper's one million.

| Region | Paper (l.1166–1174) | This point | Change |
|---|---:|---:|---:|
| cold storage | 1,280 × 430 = 550,400 | 7 × (34,969 + 34,775) = 488,208 | −62,192 |
| hot storage | 131 × 1,352 = 177,112 | 415 × 1,249 = 518,335 | +341,223 |
| compute: factories, workspace, cold accesses | 170,352 | 43,845 | −126,507 |
| **total** | **897,864** | **1,050,388** | **+152,524** |

The excess over one million is ours (A). It is the hot-register layout of the gap study's section 4: three
blocks per arithmetic bit, every register kept live for the whole run. Cold storage and the compute peak are
both below the paper's.

| Service | VM reservation | Machine limit |
|---|---:|---:|
| Decoders | 632 | 1,550 |
| Classical data, bits/µs | 824,430 | 922,272 |
| Qubit routing, qubits/µs | 121,680 | 121,680 |
| Parallel gates | 314,325 | 461,136 |
| Ancilla supply, qubits/µs | 1,327,100 | 1,844,544 |
| Factories | 1 | 6 |

## The workspace

`yoked_ws.qec` is `scripts/generators/make_yoked_code.py 11 16 OUT --workspace`. It is
`YokedSurface2D_d11_w16_ws` [[34969,194,44]]:
- the 256 code patches as before;
- 2W + 1 = 33 workspace patches after them, whose 3,960 surface checks join the `inner` phase;
- each workspace patch's logical Z joins the `outer` phase. That fixes the patch, so k = 194 and the distance
  are unchanged.

`scripts/artifact_checks/check_code_catalog.py` passes it: 34,775 checks of rank n − k, 194 logical pairs.

Per instance this adds 33 × (121 + 120) + 33 = 7,986 qubits: 55,902 for the seven. The outer checks keep
their one-ancilla extraction. A cold access still runs the whole block's round, now 34,742 checks instead of
30,782, which adds 0.18 d against `PaperMachine_q1M` (gap study §2.8).

## Status of the figures

As at `PaperMachine_q1M`.
- **Compile.** The staged compiler at `47b7ac81`, with `peel-first`, `program-room` and `keep-routes`. Every
  staged checker passed: C2 0 unverified (36,023 helper checks, 206 merges); C5 38,013 separations, 0 not
  proved; C6 1,057,088 trip pairs examined, 29 loops not compared, 92 left to the VM, 0 not proved.
- **VM.** Installed VM `9dabe3ba`, in measured-services mode, table arguments abstracted.
- **Proof.** The `.prog` stage is proved as at `PaperMachine_q1M`. The `.qppm` → `.qec` chain still lacks its
  `when !` / `|AutoCCZ>` rules.

## Files

| File | What it is | md5 (LF) |
|---|---|---|
| `yoked_ws.qec/` | the cold code with its workspace | `7bdbb581f2f46e8568ff822e97eec657` |
| `gidney2025.layout` | `PaperMachine_q1M`'s layout with the cold family on `YokedSurface2D_d11_w16_ws` | `c1f25960…` |
| `Gidney2025.qec/` | the cold `.qec` from the committed `.qppm` (`8e43c2fc…`) | `2d9b659a63a07e4996400e226c6ce285` |
| `Gidney2025.sysprog/` | the listing as compiled, for 1,051,000 qubits | `bba179cedc3b2715c8278fdc51d5cfe2` |
| `paper_q1051k.machine` | `../Paper/paper.machine` with `qubits` 1,051,000 | `ea34e0dc…` |
| `gadgets.sysspec` | `Tools/Staged/make_paper_machine.py`'s loose system specification (the same as `PaperMachine_q1M`'s) | `cb8b7d5d…` |
| `vm_ws_q1051k_9dabe3ba.json` | the installed VM's verdict: `RESOURCE_VALIDATED` | |

`spec.args` and `execution.inputs` are `../PaperMachine_q1M/`'s. Read stage folders only through
`python3 scripts/program_sources.py join DIR OUT`.

## Reproducing

From the repository root, with `Q=FormalRV/Audit/Gidney2025/Resource/Inputs/PaperMachine_q1M` and
`F=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1051k_ws`. Use LF-exact inputs.

1. **The cold `.qec`** (about 2 min).

       prepare_qec <(join FormalRV/Audit/Gidney2025/Gidney2025.qppm) --code surface --distance 25 \
         --layout $F/gidney2025.layout --codes-from <(join $F/yoked_ws.qec) $(cat $Q/spec.args) \
         --opt synth-rotations --opt fuse-toffoli --opt fuse-ccz --opt fuse-hcxh --opt fuse-cx-pair \
         --opt fuse-cx --opt fuse-cz --opt dead-port-read --opt stream-z --opt fuse-fanout --requires -o cold.qec

2. **The listing** (about 4.5 min at `47b7ac81`), with the 4 GiB-stack copy of the staged compiler, run
   inside the repository:

       qec_sys_staged cold.qec --machine $F/paper_q1051k.machine --system-spec $F/gadgets.sysspec \
         --maintenance background --point $Q/execution.inputs -o g25.sysprog --opt <PaperMachine_q1M's list>

   With `$Q/paper.machine` (1,000,000 qubits) the same command gives the refusal quoted above.

3. **The VM verdict** (about 9.5 min):

       FORMALRV_VM_ACTUAL_SERVICES=1 FORMALRV_VM_STRUCTURE_LIMIT=4000000000 FORMALRV_VM_ABSTRACT_TABLE_ARGS=1 \
         resource_vm.exe g25.sysprog --json --validate-resources --inputs $Q/execution.inputs

**Listing.** The compiled listing `Gidney2025.sysprog/` was removed on 2026-10-26: it is compiled output, regenerable from this folder's inputs with the compiler and options above, and it is in git at `e4d8062db`. The verdict JSON beside it is kept.
