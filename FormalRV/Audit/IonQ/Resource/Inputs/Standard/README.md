# IonQ 2026: the program on the paper's device, on a machine of the seven-audit standard

[Machine inputs](../README.md) · [Instance](../Instance/README.md) · [Resource findings](../../README.md) · [Paper guide](../../../README.md)

State on 1 December 2026: the whole program lowers to an encoded listing (`.qec`) on this layout. The system
stage (`qec_sys_staged`) passes its checks up to the syscall stage and then needs more memory than a 24 GB
computer has in allocation (P5). No listing, VM verdict or runtime of the paper exists yet. The recipe below
is the run to repeat on a larger computer.

## The layout

[`IonQ.layout`](IonQ.layout) (md5 `204e569c5d5d876abb561d421147cd5e`): the program's 1,506 wires on Q102 blocks `[[102, 22, 9]]`, the paper's lanes
(owner decision D1 B, 24 November 2026, [design note](../../../../../../docs/design/CAT_STATE_BLOCKS_PROPOSAL.md)):
registers interleaved bit by bit, four bits of each of the five lane-L registers a block (20 logical qubits),
the 21st and 22nd logical qubits of a block its holes, through which a product on three blocks is relayed.

| Family | Wires | Lane, slots | Blocks |
|---|---|---|---:|
| `X` | `[0, 257)` | L, 0–3 | 65 |
| `Ylo`, `Yhi` | `[257, 515)`, `[515, 603)` | L, 4–7; H, 0–9 | 65; 9 |
| `Ulo`, `Uhi` | `[603, 861)`, `[861, 949)` | L, 8–11; H, 10–19 | 65; 9 |
| `F` | `[949, 955)` | own block, 6 a block | 1 |
| `C` | `[955, 1213)` | L, 12–15 | 65 |
| `T` | `[1213, 1469)` | L, 16–19 | 64 |
| `I` | `[1469, 1506)` | own blocks, 20 a block | 2 |

Lane L is 65 blocks and lane H 9, with `F` and `I` 77 data blocks; the paper has 69 memory blocks.

## The machine

[`IonQ.machine`](IonQ.machine) (md5 `691d8bcdbfb8507fa63ff117b0067ae6`).

| Field | Value | Source |
|---|---:|---|
| `gate1q_ns`, `gate2q_ns`, `measure_ns`, `reset_ns` | 200,000 ns | the paper: one parallel operation cycle (POC), `τ_POC = 200 µs` (Appendix "Architecture resource totals", "Runtime") |
| `route_latency_ns` | 421,400 ns | computed (owner decision E, 16 November 2026): the seven transports of a Q102 syndrome-extraction cycle take 14.75 POC by the Walking Cat paper's transport rule, `14.75 · 200 µs / 7` |
| `magic_state_latency_ns`, `spec factory_ccz` latency | 111,150,000 ns | the paper: the Eastinthillation factory's average depth per accepted state, 555.75 POC (Table `tab:ccz-factory-summary`) |
| `factories` | 4 | the paper: four factories for a continuous stream |
| `spec factory_ccz` | 319 workspace qubits, 306 output qubits | the paper's footprint of one factory; the output is three Q102 port blocks (102 data qubits each), the compiler's port model, where the paper holds the state in one Q66 block. `gates`, `decoders` and bandwidths are ours (half its qubits, one decoder) |
| `spec factory` | 319 workspace qubits, 2,400,000 ns, 102 output qubits | the paper: the `T` states of the Fourier readout come from the C6 factories of the Eastinthillation factory (Sec. `sec:t-state-factory-conversion`), a pair in `T_dist^(0) = 12` POC; here one state a request |
| `decoder_latency_ns` | 846,200 ns | literature: the mean reaction time of the Walking Cat paper's streaming decoder on Q102 at `p = 10^-4` (arXiv:2604.19481, Table `tab:time_stats_summary_1e-4`; 99.9th percentile 1.652 ms); the IonQ paper states no decoder time |
| `decoder_bandwidth` | 1 bit/µs | computed from the same table: 102 syndrome bits in a mean 396.9 µs a cycle is 0.26 bits/µs, rounded up to the machine's unit |
| `pauli_frame_update_ns` | 40 ns | the standard's shared value |
| `decoder_window_rounds` | 10 | the standard's window |
| `spec premise.clifford_frame` | 40 ns, no workspace | the paper's claim (Sec. `sec:idle-frame-clearing`): a Clifford gate within a block is tracked in the block's frame, and its clearing by logical CliNR runs while the block is idle, without extending the critical path. A verdict that uses it is conditional on it. The four CliNR blocks (828 qubits) are not in the listing |
| `qubits` 400,000, `decoders` 2,000, `max_parallel_gates` 1,000,000, the three bandwidths 10,000,000 | open | not the paper's: room for the first run. The standard sets each to the paper's board, raised to the program's peak, which the VM measures; they are to be lowered to those values after the first verdict |

A factory is a service contract: its interior is not compiled, and its output error is not an input of the run.

## The run

Everything is run from the repository root. The run needs OCaml (opam switch with dune, Zarith) and Lean
(`lake`): the staged compiler calls the Lean normaliser `nexpr_canon`.

```sh
dune build --root compiler ./bin/prepare_qec.exe ./bin/qec_sys_staged.exe
dune build --root ftq_vm/ocaml ./resource_vm.exe
lake exe cache get && lake build nexpr_canon

I=FormalRV/Audit/IonQ/Resource/Inputs
OUT=compiler/_scratch/ionq-system-$(date +%Y%m%d)    # disposable output, never committed
mkdir -p $OUT
```

**1. The encoded listing** (on a 24 GB computer: 9–10 min, 5 GB; a listing of about 124 MB, 330 gadgets,
85,868 cat-state measurements):

```sh
FORMALRV_KEEP_RECORDS=C FORMALRV_SPLIT_MAX_COPIES=512 \
compiler/_build/default/bin/prepare_qec.exe FormalRV/Audit/IonQ/IonQ.qppm \
  --code Q102 --distance 9 --layout $I/Standard/IonQ.layout --codes-from $I/IonQCodes.codes \
  $(cat $I/Instance/spec.args) --requires --closed-program --point $I/Instance/secp256k1.inputs \
  --opt clone-by-value --opt literal-choices --opt shape-copies --opt site-bounds --opt split-conditions \
  --opt block-frames --opt fuse-cx --opt fuse-cz --opt synth-rotations --opt cat-measure \
  -o $OUT/IonQ.qec
```

`FORMALRV_KEEP_RECORDS=C` keeps the source register of the records from the program's start (a record read
across a loop's exit is refused otherwise); `FORMALRV_SPLIT_MAX_COPIES=512` raises the budget of the copies
`split-conditions` writes (the program needs 270). `FORMALRV_PROFILE=1` prints a line `REFUSED gadget: why` for
every gadget the lowering refuses.

**2. The system listing:**

```sh
OCAMLRUNPARAM=b,o=40 SYSC_C5=off SYSC_PROFILE=1 SYSC_P5_STATS=1 SYSC_P6_CACHE=$OUT/p6cache \
compiler/_build/default/bin/qec_sys_staged.exe $OUT/IonQ.qec \
  --machine $I/Standard/IonQ.machine --maintenance background --point $I/Instance/secp256k1.inputs \
  --opt pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,actual-services,layered-rounds,pack-loops,late-items,min-arms,presence-split,dyadic-clocks,fan-ladders,derive-decoders,reserve-maintenance,local-rounds,peel-first,program-room,stream-decodes,prompt-releases,heavy-route,cell-decode,late-prep,wide-loops,guard-windows,derive-contracts,normal-keys,wide-powers,premise=clifford_frame \
  --report $OUT/report.json -o $OUT/IonQ.sysprog 2> $OUT/staged.log
```

The option list is the other audits' standard list with three changes: `frame-order` is left out (its check
C4c does not prove the order of 12 frames of the GCD's records), `normal-keys` is added (the schedule's keys
`160 ∸ (2+q)` and `158 ∸ q` are one key only in normal form), and `wide-powers` keeps `2^256 − K` as written
where a 64-bit fold would overflow. `premise=clifford_frame` charges each `frame clifford` statement (8,770
of them) to the premise of the machine. `SYSC_C5=off` skips the allocation check C5 (owner, 2 December 2026, to
be taken up again): C5 only reports, it refuses nothing, and on IonQ its prover ran for hours on one unit;
the report then says the check was skipped. `SYSC_PROFILE=1` prints each phase's time; `SYSC_P5_STATS=1`
prints a line for every unit of P5 and K5 and the sizes of the compiler's caches; `SYSC_P6_CACHE` lets a rerun
of the same command resume the schedule (P6). On a computer of 24 GB, `FORMALRV_HEAP_BUDGET_MB=11000` keeps the
heap near the live data (it forces full collections, and compacts when they leave the heap above the budget; it
changes no output). `SYSC_MEMPROF=FILE` writes every
ten minutes what holds the memory, by the code that allocated it.

The staged compiler of 3 December 2026 (`docs/design/QEC_TO_SYS_PASSES.md`, "Shared folds and bounded identity
memos") on a 24 GB computer, with `SYSC_C5=off` and a heap budget of 11,000 MB: P1 to K4 in about 30 minutes
(`peel-first` 25 of them), allocation (P5) in 228 s with a heap of 9.4 GB, K5 in 243 s, the instance boxes (C1,
`derive-contracts`) in 2,381 s, then the schedule (P6). P6 went through 50 of the 335 units within an 18 GB
footprint, the largest kind among them: `iqPfStep` (140,858 operations) in 1,472 s, `iqHsDigit__d_v4` (348,412)
in 3,472 s, `iqHsDigit__d_v6` and `__d_v10` in about 5,100 s each, the first two `iqLocalAdd` copies in 3,115 and
4,144 s. The run was stopped there (owner, 3 December 2026), after 23,170 s of P6. Live data stays near 11.6 GB
between units, just above that budget, so the budget's full collections and compactions took 20,418 s of the
run: on this computer P6 would take about a day more. A computer of 64 GB or more needs no budget. Before these
changes the compile was stopped in P5, at 19.4 GB after two hours and at 22 GB after eleven. Watch the process's
memory footprint (`top -o mem` on macOS, not RSS).

**3. The VM:**

```sh
OCAMLRUNPARAM=s=8M,o=60 FORMALRV_VM_STRUCTURE_LIMIT=4000000000 FORMALRV_VM_ABSTRACT_TABLE_ARGS=1 \
ftq_vm/ocaml/_build/default/resource_vm.exe $OUT/IonQ.sysprog --json --validate-resources --require-specs \
  --provenance --machine $I/Standard/IonQ.machine > $OUT/vm.json
```

A verdict `RESOURCE_VALIDATED` gives the runtime of one run and the program's peaks. Then the open
capacities of the machine are lowered to those peaks (and the board's values where they are higher), and
steps 2 and 3 repeated; that verdict is the System row. The success bound Λ and its Lean theorem follow from
that listing.

## What the run does not decide

- The syndrome round is the compiler's generic one (owner decision D2 A): for Q102 18 layers of gates and one
  route, 4.02 ms; the paper's cycle of 27 POC (5.4 ms) is reported, not checked.
- A cat-state measurement runs the code's nine cycles (decision D3 A); the paper's mean of 5.46 cycles under its
  stopping rule is a premise of its average runtime, not of this listing.
- A product of a block conjugated by its Clifford frame is charged at the cat declaration's weight 30, the
  Walking Cat paper's bound, a premise (`catmeasure ... via frame`).
