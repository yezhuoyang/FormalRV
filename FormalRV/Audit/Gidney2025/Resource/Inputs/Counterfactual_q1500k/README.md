# Gidney2025 · 1.5M-qubit replay (2026-10-07, provisional)

> **Superseded (2026-10-08)** by [`../Counterfactual_q2M/`](../Counterfactual_q2M/README.md): the same program from the now installed and proved
> `fuse-fanout` pass, with the guard. Kept for the history of the figures; its `.qec` came from the pass before the proof.

[Resource guide](../../README.md) · [Paper machine](../Paper/README.md) · [Earlier experiment](../Counterfactual_q3M_cdb/README.md)

The cold, fused Gidney2025 program on the paper's machine with one change: `qubits` 1,500,000 instead of
1,000,000. Every service capacity is unchanged from the audit’s paper-comparison machine (including derived engineering fields). On the resource VM at `a10cb1c0`, including its H/I/R fixes, the saved verdict is **`RESOURCE_VALIDATED`: 57.17 days, 1,324,152 peak qubits.**

**Status: provisional.**

- **Later VM findings.** This `a10cb1c0` result predates the case-arm timing fix `067ead42` and additional record-causality findings. The [cross-paper investigation](../../../../GidneyEkera2021/Resource/Reports/GAP_AND_SENSITIVITY_2026_10_02.md#1-summary) identifies affected case shapes in all three papers. This listing needs a new replay after the fixes; reproducing the historical verdict below is not that revalidation.
- **Compiler pass.** The `.qec` was produced by the fan-out fusion pass (`fuse-fanout`, part A of
  `compiler/_scratch/multi-target-merge-20261005/DESIGN.md`). At the recorded run, that pass was not installed in the committed compiler and its Lean proof had two open points:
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
| `paper_q1500k.machine` | `Paper/paper.machine` with `qubits` 1,500,000 | `9d3149239477711c1a032f05da19d980` |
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

Read the stage folders only through the shared readers (`python -X utf8 scripts/program_sources.py join DIR OUT`).

## Inspect the saved evidence first

The [fan7 JSON](vm_a10cb1c0_fan7.json) records the machine, verdict, table envelopes, services, decoder batches and scope. The MD5 values above were rechecked against the shared reader’s joined text on 2026-10-07. A later VM or compiler may produce a different result.

## Reproduce the VM verdict from the stored listing

Bash commands below run from the repository root, with Python, Git, OCaml, Dune and Zarith available (see the [VM setup](../../../../../../ftq_vm/README.md)). They keep all generated output in scratch and build the historical VM, not the current one.

```sh
C=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q3M_cdb
F=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1500k
work=compiler/_scratch/g25-replay-a10cb1c0
mkdir -p "$work"
git archive a10cb1c0 ftq_vm/ocaml | tar -x -C "$work"
dune build --root "$work/ftq_vm/ocaml" ./resource_vm.exe
python -X utf8 scripts/program_sources.py join "$F/Gidney2025.sysprog" "$work/g25.sysprog"
FORMALRV_VM_ACTUAL_SERVICES=1 FORMALRV_VM_STRUCTURE_LIMIT=4000000000 FORMALRV_VM_ABSTRACT_TABLE_ARGS=1 \
  "$work/ftq_vm/ocaml/_build/default/resource_vm.exe" "$work/g25.sysprog" \
  --json --validate-resources --inputs "$C/execution.cold.inputs" > "$work/verdict.json"
```

Expected: `RESOURCE_VALIDATED`, runtime `4939112097804232` ns, peak `1324152` qubits. The recorded run took about 13 minutes and 4.2 GB. This reproduces the saved historical resource verdict; it does not prove the provisional fusion pass or factory internals. The OCaml VM also lacks the independent route-before-gate obligation described in the [audit gaps](../../../README.md#gaps-assumptions-and-differences). Remove the replay scratch directory when finished.

## Regeneration provenance and limits

The full source-to-listing pipeline was **not reproducible from the committed compiler at this checkpoint**. The cold `.qec` is retained as an input precisely because the upstream `fuse-fanout` patch was uncommitted. See the [earlier input record](../Counterfactual_q3M_cdb/README.md) for that boundary.

The downstream listing was produced by staged compiler `c0eb276e`. Its recorded command is below; `$C`, `$F` and `$work` are the paths defined above. `QEC_SYS_STAGED` must point to that revision’s built executable. On Windows it needed a 4 GiB-stack copy, as made by `big_stack_copy` in `scripts/regenerate_paper_listings.py`; on Unix, use an adequate stack limit. The recorded run took about 10 hours and 2.6 GB.

```sh
python -X utf8 scripts/program_sources.py join "$C/Gidney2025_cold_fan.qec" "$work/cold.qec"
"$QEC_SYS_STAGED" "$work/cold.qec" --machine "$F/paper_q1500k.machine" \
  --system-spec "$C/gadgets.sysspec" -o "$work/Gidney2025.sysprog" \
  --maintenance background --point "$C/execution.cold.inputs" \
  --opt pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,actual-services,layered-rounds,pack-loops,late-items,min-arms,presence-split,dyadic-clocks,fan-ladders,derive-decoders,reserve-maintenance,local-rounds
```

The fan5/fan6 reports are preserved comparisons, but their listings were not retained. Reproducing those cases requires recompilation with the corresponding option lists; the direct replay above is fan7 only.

**Listing.** The compiled listing `Gidney2025.sysprog/` was removed on 2026-10-26: it is compiled output, regenerable from this folder's inputs with the compiler and options above, and it is in git at `e4d8062db`. The verdict JSON beside it is kept.
