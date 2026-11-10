# Counterfactual machine: the paper machine with 2,000,000 qubits (verified pass chain)

**Superseded 2026-10-09 by [`../Counterfactual_q1500k_sccx/`](../Counterfactual_q1500k_sccx/README.md)**, the same schedule compiled from the S-CCX `.qppm`, with identical VM figures.

This is the cold Gidney2025 program with fused lookups, compiled with the `fuse-fanout` pass. That pass is now
installed in the compiler (`d1b6545a`), and its Lean proof is complete:
- stage 1, `b1601828`: the printed fan merge in the `.qec` model and the fused block;
- stage 2, `3907f365`: the rule in the layout judgement and the main soundness theorem.

It replaces the provisional point `Counterfactual_q1500k`, whose `.qec` came from the pass before it was
proved.

**Result (installed VM `9dabe3ba`, 2026-10-09).** The listing as compiled, on the paper machine with `qubits`
1,500,000 and every service limit the paper's, is **validated: 4,939,112,097,804,232 ns = 57.17 d, 1,116,399
peak qubits**. With `qubits` 2,000,000 the figures are the same.

The first verdicts of 2026-10-08 (VM `ff89f6cb`) gave 1,602,223 peak qubits, refused at 1,500,000. That bound
was the VM closing each guard into a frame; see "Attributed" below.

## How it differs from the provisional fan7 result

The guard. A fused fan-out block now runs only when its table bits select a target. Without the guard, an
empty selection would run the block on no target, which the Lean theorem does not cover.

The compiler prints the guard as a `case` whose selector reads `Tanf`, a table known to the VM only by its
bounds. The VM charges that case's one reachable arm as taken.

| | fan7 (provisional) | fan8 (this point) |
|---|---|---|
| Runtime | 57.17 d | 57.17 d (identical to the ns) |
| Services (716 decoders, 2 factories, routing at its limit) | | identical |
| VM peak-qubit bound | 1,324,152 | 1,602,223 |

**Open item.** The peak bound rises by 278,071 qubits, while the schedule and every service are identical.
This has not been attributed yet. It is either an over-approximation of the VM on the guarded blocks, or a
change of the staged compiler between the two compiles (`c0eb276e` → `432e1c2d`). Until it is explained,
1,602,223 is the reported bound.

**Attributed 2026-10-08, fixed 2026-10-09** ([ledger](../../Reports/FAITHFULNESS_LEDGER.md#findings-added-2026-10-08-toffoli-count-attributed-formalrv-cd)): the installed VM gives fan7 its old figures exactly, so the staged compiler did not move the bound. The rise is the VM closing each two-arm guard (`1:` block, `0: skip`) into a frame. A VM rule that walks such an arm in place, installed as `9dabe3ba` (design: `docs/design/VM_CROSS_TRIP_IDENTITY_SOUNDNESS.md`, addendum 2026-10-09), validates this same listing at 1,116,399 peak qubits, with runtime and services unchanged. fan7 gives the same 1,116,399 under it.

## Status of the figures

- **VM.** Rerun 2026-11-09 on the VM of record `0a2ebfcc` (and on `3e1d8ee4` on 2026-11-06, on `070b95d3` on 2026-11-03, on `4323ff7e` on 2026-11-02), by step 3 below with `--provenance`: the same figures, 4,939,112,097,804,232 ns and 1,116,399 peak qubits, at both qubit counts. Its `source_record_reads` is "not shown written", at most 1,053,513,097 bits. Verdicts before: the installed VM `9dabe3ba` (source sha1 `f6c2b2bf…`). The first verdicts came from
  sha1 `ff89f6cb…`, the VM before fix A3 and the bounded-case rule were installed. Both runs used
  measured-services mode with table arguments abstracted, so every figure is an upper bound over the table
  ranges.
- **Compile.** The staged compiler at `432e1c2d` compiled the listing. Every staged checker passed with 0 not
  proved; C6 trips has 82 overlapping loops not compared either way, and the VM checked them.

## Files

| File | What it is | md5 of the joined text |
|---|---|---|
| `Gidney2025.qec/` | the cold `.qec`, guarded fan-out, from the tree compiler | `b9fe374cc2ef9dcca8cfb86de1877dba` |
| `Gidney2025.sysprog/` | the listing as compiled, for 1,500,000 qubits | `c10687d496b3e70544744f5c63d166c9` |
| `paper_q1500k.machine` | the compiler's machine: `Paper/paper.machine` with `qubits` 1,500,000 | |
| `paper_q2M.machine` | the same with `qubits` 2,000,000 | |
| `vm_fan8_q1500k_9dabe3ba.json` | installed VM on the listing as compiled: `RESOURCE_VALIDATED`, 57.17 d, 1,116,399 peak qubits | |
| `vm_fan8_q2M_9dabe3ba.json` | installed VM with `qubits` set to 2,000,000: the same figures | edited text `05876f968ec51bcc1e3c5bc4ad0b515c` |
| `vm_fan8_q1500k_0a2ebfcc.json` | the VM of record `0a2ebfcc` (2026-11-09, with `--provenance`) on the listing as compiled: the same figures, 163 CPU-s, 5.0 GB | |
| `vm_fan8_q2M_0a2ebfcc.json` | the VM of record with `qubits` set to 2,000,000: the same figures | edited text `05876f968ec51bcc1e3c5bc4ad0b515c` |
| `vm_fan8_q1500k.json` | first verdict (VM `ff89f6cb`) on the listing as compiled: `CAPACITY_NOT_ADMITTED`, peak qubits 1,602,223 > 1,500,000 | |
| `vm_fan8_q2M.json` | first verdict (VM `ff89f6cb`) with `qubits` 2,000,000: `RESOURCE_VALIDATED`, 1,602,223 peak qubits | edited text `05876f968ec51bcc1e3c5bc4ad0b515c` |

The other inputs are those of [`../Counterfactual_q3M_cdb/`](../Counterfactual_q3M_cdb/README.md):
- `yoked.qec/`, `gidney2025.sym.layout`, `spec.args`;
- `gadgets.sysspec` (md5 `174fddc5…`);
- `execution.cold.inputs` (md5 `8afdae63…`).

Read stage folders only through `python3 scripts/program_sources.py join DIR OUT`.

## Reproducing

From the repository root, with `C=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q3M_cdb` and
`F=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q2M`.

1. **The cold `.qec`.** Use the compiler at `d1b6545a` or later; the output is byte-identical to `$F/Gidney2025.qec`.

       prepare_qec FormalRV/Audit/Gidney2025/Gidney2025.qppm --code surface --distance 25 \
         --layout $C/gidney2025.sym.layout --codes-from <(join $C/yoked.qec) $(cat $C/spec.args) \
         --opt synth-rotations --opt fuse-toffoli --opt fuse-ccz --opt fuse-hcxh --opt fuse-cx-pair \
         --opt fuse-cx --opt fuse-cz --opt dead-port-read --opt stream-z --opt fuse-fanout --requires -o cold.qec

2. **The listing.** Use the staged compiler at `432e1c2d`, as its 4 GiB-stack copy (`regenerate_paper_listings.py`
   `big_stack_copy`). It takes about 10 h.

       qec_sys_staged cold.qec --machine $F/paper_q1500k.machine --system-spec $C/gadgets.sysspec \
         --maintenance background --point $C/execution.cold.inputs -o g25.sysprog --opt pack-calls,unroll-small,\
       pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,actual-services,\
       layered-rounds,pack-loops,late-items,min-arms,presence-split,dyadic-clocks,fan-ladders,derive-decoders,\
       reserve-maintenance,local-rounds

3. **The VM verdicts.** Join `$F/Gidney2025.sysprog`. For the 2,000,000 point, replace `qubits: 1500000 total` by
   `qubits: 2000000 total` in its machine line and check the md5 above. Then run:

       FORMALRV_VM_ACTUAL_SERVICES=1 FORMALRV_VM_STRUCTURE_LIMIT=4000000000 FORMALRV_VM_ABSTRACT_TABLE_ARGS=1 \
         resource_vm.exe g25.sysprog --json --validate-resources --inputs $C/execution.cold.inputs
