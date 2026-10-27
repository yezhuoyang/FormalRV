# Counterfactual machine: the paper machine with 1,500,000 qubits (S-CCX program)

**Superseded 2026-10-09 by [`../Counterfactual_q1500k_parity/`](../Counterfactual_q1500k_parity/README.md)**, the program with one record-parity grid per phaseup: 28.42 d, the same peak and services.

This is the cold Gidney2025 program compiled from the committed S-CCX `.qppm` (`1c8b66b3`, each Toffoli
window through one plain `|CCZ>`). It replaces [`../Counterfactual_q2M/`](../Counterfactual_q2M/README.md)
(fan8), which was compiled from the `.qppm` before the switch.

**Result (installed VM `9dabe3ba`, 2026-10-09).** On the paper machine with `qubits` 1,500,000 and every other
service limit the paper's, the listing as compiled is **validated: 3,424,616,790,293,988 ns = 39.64 d,
1,116,399 peak qubits**.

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

## History of this point

- **First listing (2026-10-09, `7b0ca742`): 57.17 d.** The staged compiler built from `b4835e7f` clocked each
  power-product level loop at its longest trip. Listing md5 `b2cbb2bcab2ec1d3db1203417d0fdc56`.
- **Current listing (2026-10-09): 39.64 d.** The same cold `.qec`, recompiled after `dyadic-clocks` learned to
  telescope a level loop whose trip time is a power of two in the index (`b95781ca`). Peak qubits and every
  service reservation are unchanged. The saving, 17.53 d, is most of the 20.31 d of idle uniform level steps
  that item 1 of the [runtime attribution](../../Reports/RUNTIME_ATTRIBUTION.md) located; a telescoped step is
  slightly longer than the exact level sum.

## How it relates to fan8

The S-CCX switch moved the one-`|CCZ>`-per-Toffoli choice from the `.qec` pass `fuse-toffoli` into the verified
`.prog` → `.qppm` chain. Downstream nothing physical changes:

- **`.qec`.** Normalise every number and sort the lines, and the `.qec` equals fan8's (`b9fe374c`) up to the
  order of the conjuncts in 16 `requires` lines.
- **First listing.** The same normalisation made the first listing equal fan8's (`c10687d4`); 352 lines
  differed textually, in ancilla numbering. Under the installed VM every figure was identical to fan8's.

The Lean side of the switch is confirmed: `lake build FormalRV.Targets.Gidney2025` plus
`Semantic.Compilation.SpecText` is green (5,410 jobs, 2026-10-09).

## Status of the figures

- **VM.** Installed VM `9dabe3ba` (source sha1 `f6c2b2bf…`), in measured-services mode with table arguments
  abstracted, so every figure is an upper bound over the table ranges.
- **Compile.** The staged compiler built from `a1fea066`: `compiler/lib/qec_to_sys/sysc_schedule.ml` as installed
  in `b95781ca`, every other compiler source as of `4e24243d`. Every staged checker passed with 0 not proved:
  C2 0 unverified; C5 has 35,062 separations proved; C6 has 855,958 trip pairs examined, 36 loops not
  compared and 82 overlapping loops left to the VM, which checked them.
- **Not covered.** The staged `.qec` → `.sysprog` scheduler has no end-to-end Lean theorem. The OCaml VM does
  not independently require a completed route before each inter-patch gate. Factories are contracts.

## Files

| File | What it is | md5 of the joined text |
|---|---|---|
| `Gidney2025.qec/` | the cold `.qec` from the S-CCX `.qppm` | `518addb46936ffd776d5d9e870059a39` |
| `Gidney2025.sysprog/` | the listing as compiled, for 1,500,000 qubits | `b20aaa3597e969ca1d609e5066988f50` |
| `paper_q1500k.machine` | the compiler's machine: `Paper/paper.machine` with `qubits` 1,500,000 | |
| `vm_sccx_q1500k_9dabe3ba.json` | the installed VM's verdict on the listing as compiled: `RESOURCE_VALIDATED` | |

The other inputs are those of [`../Counterfactual_q3M_cdb/`](../Counterfactual_q3M_cdb/README.md):
- `yoked.qec/`, `gidney2025.sym.layout`, `spec.args`;
- `gadgets.sysspec` (md5 `174fddc5…`);
- `execution.cold.inputs` (md5 `8afdae63…`).

Read stage folders only through `python3 scripts/program_sources.py join DIR OUT`.

## Reproducing

From the repository root, with `C=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q3M_cdb` and
`F=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1500k_sccx`. Use LF-exact inputs (for example
`git -c core.autocrlf=false archive`); a CRLF checkout changes the joined md5s.

1. **The cold `.qec`** (about 5 min). This recipe also reproduces fan8's `b9fe374c` byte for byte from the
   pre-switch `.qppm`.

       prepare_qec FormalRV/Audit/Gidney2025/Gidney2025.qppm --code surface --distance 25 \
         --layout $C/gidney2025.sym.layout --codes-from <(join $C/yoked.qec) $(cat $C/spec.args) \
         --opt synth-rotations --opt fuse-toffoli --opt fuse-ccz --opt fuse-hcxh --opt fuse-cx-pair \
         --opt fuse-cx --opt fuse-cz --opt dead-port-read --opt stream-z --opt fuse-fanout --requires -o cold.qec

2. **The listing** (37 min). Use the staged compiler as its 4 GiB-stack copy
   (`scripts/regenerate_paper_listings.py`, `big_stack_copy`), and run it with the working directory inside
   the repository, which is where it finds `nexpr_canon`.

       qec_sys_staged cold.qec --machine $F/paper_q1500k.machine --system-spec $C/gadgets.sysspec \
         --maintenance background --point $C/execution.cold.inputs -o g25.sysprog --opt pack-calls,unroll-small,\
       pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,actual-services,\
       layered-rounds,pack-loops,late-items,min-arms,presence-split,dyadic-clocks,fan-ladders,derive-decoders,\
       reserve-maintenance,local-rounds

3. **The VM verdict** (about 6 min, about 5 GB):

       FORMALRV_VM_ACTUAL_SERVICES=1 FORMALRV_VM_STRUCTURE_LIMIT=4000000000 FORMALRV_VM_ABSTRACT_TABLE_ARGS=1 \
         resource_vm.exe g25.sysprog --json --validate-resources --inputs $C/execution.cold.inputs

**Listing.** The compiled listing `Gidney2025.sysprog/` was removed on 2026-10-26: it is compiled output, regenerable from this folder's inputs with the compiler and options above, and it is in git at `e4d8062db`. The verdict JSON beside it is kept.
