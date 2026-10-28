# Counterfactual machine: the paper machine with 1,500,000 qubits (record-parity phaseups)

**Superseded 2026-10-09 by [`../Counterfactual_q1500k_accx/`](../Counterfactual_q1500k_accx/README.md)**: the same program with AutoCCZ corrections, transversal port readouts and `peel-first`, 19.21 d.

This is the cold Gidney2025 program compiled from the committed `.qppm` after the phaseup rewrite: each
phaseup is one record-parity grid instead of one masked pass per measured output bit
([design](../../../../../../docs/design/GIDNEY2025_PHASEUP_PARITY.md)). It replaces
[`../Counterfactual_q1500k_sccx/`](../Counterfactual_q1500k_sccx/README.md), which was compiled from the
`.qppm` before the rewrite.

**Result (installed VM `9dabe3ba`, 2026-10-09).** On the paper machine with `qubits` 1,500,000 and every other
service limit the paper's, the listing as compiled is **validated: 2,455,618,125,564,004 ns = 28.42 d,
1,116,399 peak qubits**. The S-CCX point is 39.64 d on the same machine and compiler passes. The rewrite
saves 11.22 d (28.3%), with the same peak and every service reservation unchanged:

| Service | VM reservation | Machine limit |
|---|---:|---:|
| Decoders | 716 | 1,550 |
| Classical data, bits/µs | 907,062 | 922,272 |
| Qubit routing, qubits/µs | 121,680 | 121,680 |
| Parallel gates | 371,243 | 461,136 |
| Ancilla supply, qubits/µs | 1,545,984 | 1,844,544 |
| Factories | 2 | 6 |

On the paper's own 1,000,000 qubits the layout cannot fit: its maintained baseline is 1,070,545 qubits
([Resource README](../../README.md#how-the-program-fits-the-paper-machine)).

## What changed against the S-CCX point

- **Program.** At the four phaseup sites (`gUnloop3Step` twice, `gLoop4Step` twice, `gUnloop3`, and
  `tailAfterPrimes` once per window), `for b < W: when c[rb + b]: maskedPhaseFlips(…)` became one grid. Each
  `CZ(lo + mL, hi + mH)` of the grid is guarded by the parity of the records whose table bit is set. The
  flips are diagonal and commute, so the phase is the same. The uncalled `maskedPhaseFlips` is deleted.
- **Counts.** `N_T` is unchanged (878,807,443). One prime prices 133,578 Cliffords, down from 183,963. The
  Lean resource ledger and the semantic proofs are repaired for the new program; the targeted build of
  `FormalRV.Targets.Gidney2025` and `Semantic.Compilation.SpecText` is green.
- **Schedule.** The same compiler passes as the S-CCX point. The phaseup was 616 ms of each 1.49 s
  unloop-3 step ([runtime attribution](../../Reports/RUNTIME_ATTRIBUTION.md)).

## Status of the figures

- **VM.** Installed VM `9dabe3ba` (source sha1 `f6c2b2bf…`), in measured-services mode with table arguments
  abstracted, so every figure is an upper bound over the table ranges.
- **Compile.** `prepare_qec` and the staged compiler built from `8940e15c`. Every staged checker passed with 0
  not proved: C2 0 unverified; C5 has 35,124 separations proved; C6 has 878,122 trip pairs examined,
  30 loops not compared and 82 overlapping loops left to the VM, which checked them.
- **Reproduced.** Before installation the inline form was measured from a branch `.qppm` with the compiler
  built from `a1fea066` (cold `.qec` `017c300a`, listing `ecab4714`). Both files equal the ones here under
  one consistent renaming of the specialised loop names (`qecSpecialN`; 65 and 53 names renamed). No other
  character differs, and the VM's figures are identical to the nanosecond.
- **Not covered.** The staged `.qec` → `.sysprog` scheduler has no end-to-end Lean theorem. The OCaml VM does
  not independently require a completed route before each inter-patch gate. Factories are contracts.

## Files

| File | What it is | md5 of the joined text |
|---|---|---|
| `Gidney2025.qec/` | the cold `.qec` from the committed `.qppm` (joined md5 `d4519e19…`) | `713b41c11fdc0b6f96cc6c23d9e268fc` |
| `Gidney2025.sysprog/` | the listing as compiled, for 1,500,000 qubits | `f807fadace73bb098507632a2475ec01` |
| `paper_q1500k.machine` | the compiler's machine: `Paper/paper.machine` with `qubits` 1,500,000 (as in the S-CCX point) | |
| `vm_parity_q1500k_9dabe3ba.json` | the installed VM's verdict on the listing as compiled: `RESOURCE_VALIDATED` | |

The other inputs are those of [`../Counterfactual_q3M_cdb/`](../Counterfactual_q3M_cdb/README.md):
- `yoked.qec/`, `gidney2025.sym.layout`, `spec.args`;
- `gadgets.sysspec` (md5 `174fddc5…`). Its `maskedPhaseFlips` contract is unused: the cold `.qec` has no
  such gadget;
- `execution.cold.inputs` (md5 `8afdae63…`).

Read stage folders only through `python3 scripts/program_sources.py join DIR OUT`.

## Reproducing

From the repository root, with `C=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q3M_cdb` and
`F=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1500k_parity`. Use LF-exact inputs (for example
`git -c core.autocrlf=false archive`); a CRLF checkout changes the joined md5s.

1. **The cold `.qec`** (about 2 min).

       prepare_qec <(join FormalRV/Audit/Gidney2025/Gidney2025.qppm) --code surface --distance 25 \
         --layout $C/gidney2025.sym.layout --codes-from <(join $C/yoked.qec) $(cat $C/spec.args) \
         --opt synth-rotations --opt fuse-toffoli --opt fuse-ccz --opt fuse-hcxh --opt fuse-cx-pair \
         --opt fuse-cx --opt fuse-cz --opt dead-port-read --opt stream-z --opt fuse-fanout --requires -o cold.qec

2. **The listing** (40 min). Use the staged compiler as its 4 GiB-stack copy
   (`scripts/regenerate_paper_listings.py`, `big_stack_copy`), and run it with the working directory inside
   the repository, which is where it finds `nexpr_canon`.

       qec_sys_staged cold.qec --machine $F/paper_q1500k.machine --system-spec $C/gadgets.sysspec \
         --maintenance background --point $C/execution.cold.inputs -o g25.sysprog --opt pack-calls,unroll-small,\
       pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,actual-services,\
       layered-rounds,pack-loops,late-items,min-arms,presence-split,dyadic-clocks,fan-ladders,derive-decoders,\
       reserve-maintenance,local-rounds

3. **The VM verdict** (about 6.5 min, about 5 GB). Use a VM built from `9dabe3ba` or later; a build from
   before the skip-arm fix (`e19f4c95`) refuses this listing at 1,563,631 peak qubits.

       FORMALRV_VM_ACTUAL_SERVICES=1 FORMALRV_VM_STRUCTURE_LIMIT=4000000000 FORMALRV_VM_ABSTRACT_TABLE_ARGS=1 \
         resource_vm.exe g25.sysprog --json --validate-resources --inputs $C/execution.cold.inputs

**Listing.** The compiled listing `Gidney2025.sysprog/` was removed on 2026-10-26: it is compiled output, regenerable from this folder's inputs with the compiler and options above, and it is in git at `e4d8062db`. The verdict JSON beside it is kept.
