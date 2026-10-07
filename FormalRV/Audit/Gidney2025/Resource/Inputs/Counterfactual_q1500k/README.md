# Counterfactual machine: the paper machine with 1,500,000 qubits (provisional)

The cold, fused Gidney2025 program on the paper's machine with one change: `qubits` 1,500,000 instead of
1,000,000. Every service capacity is the paper's. On the resource VM with all soundness fixes of 2026-10-06
installed, the listing is **validated: 57.17 days, 1,324,152 peak qubits.**

**Status: provisional.**
- **Compiler pass.** The `.qec` was produced by the fan-out fusion pass (`fuse-fanout`, part A of
  `compiler/_scratch/multi-target-merge-20261005/DESIGN.md`). That pass is not installed in the
  compiler, and its Lean proof is open in two places.
  - The empty selection: a fused site whose table bits select no target.
  - The link of the fan-out leaf into the main soundness induction.
  - The owner decided (2026-10-07) to close both with a guarded block and then recompile; that recompile
    replaces this point.
- **Figures.** The VM ran in measured-services mode with abstract table arguments, so every figure is an
  upper bound over the listed table ranges, not the figure of one supplied table.
- **Compiler version.** The listing was compiled by the staged compiler at `c0eb276e`. Later compiler
  fixes (F59–F62) were not applied to it.

## Results (VM `a10cb1c0`: H, I and R installed)

| Listing | Staged options beyond the base list | VM verdict | Runtime | Peak qubits |
|---|---|---|---|---|
| fan5 | `fan-ladders`, `derive-decoders` | refused: `classical_data_bandwidth` reservation 939,534 > 922,272 bits/µs | | |
| fan6 | + `reserve-maintenance` | validated | 5,057,972,532,387,336 ns (58.54 d) | 1,324,152 |
| **fan7** | + `local-rounds` | **validated** | **4,939,112,097,804,232 ns (57.17 d)** | **1,324,152** |

fan6 and fan7 reserve the same services. Limits are those of the paper machine.

| Service | Reserved | Limit |
|---|---|---|
| Decoders | 716 | 1,550 |
| Classical data bandwidth (bits/µs) | 907,062 | 922,272 |
| Qubit routing bandwidth (qubits/µs) | 121,680 | 121,680 |
| Factories | 2 | 6 |
| Max parallel gates | 371,243 | 461,136 |

Decode delay, derived by the compiler and accepted by the VM:
- **Hot surface blocks:** one decoder per 9 rounds; the oldest round is 20.6 µs old when its decode ends.
- **Cold `YokedSurface2D_d11_w16` blocks:** 22 decoders per 6 rounds; the oldest round is 319 µs old.

## Files

| File | What it is | md5 of the joined text |
|---|---|---|
| `Gidney2025.sysprog/` | the fan7 listing as compiled | `1e0d99bd05ac3599d0bec8b399224ee8` |
| `paper_q1500k.machine` | `Paper/paper.machine` with `qubits` 1,500,000 | `9d3149239477…` |
| `vm_a10cb1c0_fan5.json`, `_fan6.json`, `_fan7.json` | the VM reports of the three listings | |

The fan5 and fan6 listings are not committed. They are the same compile with fewer options:
- fan5 md5 `6567294379291be704b9e2bb3f1d87c1`;
- fan6 md5 `f00ca598cc3d7003af0070ad22dc4d24`.

The other inputs are byte-identical to those in [`../Counterfactual_q3M_cdb/`](../Counterfactual_q3M_cdb/README.md) and are
used from there:
- the cold `.qec` (`Gidney2025_cold_fan.qec/`, md5 `55b293af…`);
- `yoked.qec/`, `gidney2025.sym.layout`, `spec.args`;
- `gadgets.sysspec` (md5 `174fddc5…`);
- `execution.cold.inputs` (md5 `8afdae63…`).

Read the stage folders only through the shared readers (`python scripts/program_sources.py join DIR OUT`).

## Reproducing

From the repository root, with `C=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q3M_cdb` and
`F=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1500k`.

**1. The cold `.qec`.** Not reproducible with the committed compiler; see `../Counterfactual_q3M_cdb/README.md`.

**2. The listing.** Use the staged compiler at `c0eb276e`. It needs a large stack: use the 4 GiB-stack copy
that `scripts/regenerate_paper_listings.py` (`big_stack_copy`) makes. The run takes about 10 h and 2.6 GB.

    python scripts/program_sources.py join $C/Gidney2025_cold_fan.qec cold.qec
    qec_sys_staged cold.qec --machine $F/paper_q1500k.machine --system-spec $C/gadgets.sysspec \
      -o Gidney2025.sysprog --maintenance background --point $C/execution.cold.inputs \
      --opt pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,actual-services,layered-rounds,pack-loops,late-items,min-arms,presence-split,dyadic-clocks,fan-ladders,derive-decoders,reserve-maintenance,local-rounds

**3. The VM verdict.** Use the resource VM at `a10cb1c0`. The run takes about 13 min and 4.2 GB.

    python scripts/program_sources.py join $F/Gidney2025.sysprog g25.sysprog
    FORMALRV_VM_ACTUAL_SERVICES=1 FORMALRV_VM_STRUCTURE_LIMIT=4000000000 FORMALRV_VM_ABSTRACT_TABLE_ARGS=1 \
      ftq_vm/ocaml/_build/default/resource_vm.exe g25.sysprog --json --validate-resources \
      --inputs $C/execution.cold.inputs
