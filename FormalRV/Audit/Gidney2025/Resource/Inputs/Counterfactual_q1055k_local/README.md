# Data rounds without routes: 1,055,000 qubits

No longer the current point: [`../Counterfactual_q1056k_ancilla_local/`](../Counterfactual_q1056k_ancilla_local/README.md) runs the
logical-ancilla blocks' rounds without routes too (14.69 d on 1,056,000 qubits, peak 1,055,525). This
folder's cold `.qec` and `spec.args` are that point's.

This is [`../Counterfactual_q1051k_stream/`](../Counterfactual_q1051k_stream/README.md) with the hot data
blocks' extraction rounds taken as local to their block, so their gates request no route (owner decision
2026-10-10, "Adopt").
- **Why it was not so before.** A round on one planar patch needs no route (the staged option `local-rounds`),
  but only where the compiler's round-block check proves that the round call names exactly one block of the
  hot family. The cold `.qec` did not state where a placed gadget's register ends, so the check could not
  bound `rv_database + base + 3*q` below the family's end, and the data round helper kept every route.
- **What changed.** `prepare_qec --opt family-extents` writes that end into the `.qec` as a `requires`
  conjunct of each placed gadget (26 gadgets; nothing else in the file changes), and the round-block check
  now uses it ([ledger, 2026-10-10](../../Reports/FAITHFULNESS_LEDGER.md), "Data rounds proved local"). All
  183 calls of the data round helper are proved, so `keep-routes` names the logical-ancilla round helper
  only.
- **What it costs.** Rounds that no longer queue for the routing service overlap more: 3,826 more qubits
  are live at the peak. The machine is raised from 1,051,000 to 1,055,000 qubits; every other field is the
  stream point's.

**Result (VM at `33982b32`, re-recorded 2026-10-11 on the repaired program).** On 1,055,000 qubits
(`local_q1055k.machine`) the listing as compiled is **validated: 1,329,924,602,133,029 ns = 15.39 d,
1,054,214 peak qubits**, one factory at a time, 1,124 decoders at the peak. That is 5.4% over the paper's
one million qubits (the stream point: 5.0%).

**The program under it changed on 2026-10-11.** The repair of soundness finding S2 (`47f17067`) gave the
program a modular accumulator and one window table, and the RSA-2048 instance 21,696 primes where it had
21,640 ([`../Instance/`](../Instance/README.md)). This point is compiled from that program at that instance.
On the program before the repair the same recipe gave 1,326,484,148,796,855 ns = 15.35 d and the same peak
(listing `b93a846d`, cold `.qec` `c2fe0a9d`, installed 2026-10-10 at `f49fc044`): the 0.04 d are the 56
more primes. The rows of the stream point below, and every earlier point's figures, are of the program
before the repair.

| | Runtime | One prime | Peak qubits | Machine |
|---|---:|---:|---:|---:|
| the stream point (both surface round helpers routed; the program before the repair) | 16.11 d | 64.30 s | 1,050,388 | 1,051,000 |
| this recipe on the program before the repair | 15.35 d | 61.29 s | 1,054,214 | 1,055,000 |
| this point (data rounds without routes, the repaired program) | **15.39 d** | 61.29 s | **1,054,214** | 1,055,000 |

Compiled for 1,051,000 qubits, the same recipe gave (before the repair) a listing the VM refuses: its peak
reservation is 1,054,214 (gap study §6).

| Service | VM reservation | Machine limit |
|---|---:|---:|
| Decoders | 1,124 | 1,550 |
| Classical data, bits/µs | 872,406 | 922,272 |
| Qubit routing, qubits/µs | 121,680 | 121,680 |
| Parallel gates | 321,794 | 461,136 |
| Ancilla supply, qubits/µs | 1,382,120 | 1,844,544 |
| Factories | 1 | 6 |

The routing service is still at its limit: the logical-ancilla round helper keeps its routes. The check does
not prove 18 of its calls ([gap study §6](../../Reports/GAP_ATTRIBUTION.md#6-counterfactual-measurements)):
14 in `powerProductRelease` and 4 in `tailAfterPrimes`, where two calls are not proved apart. A helper keeps
every route when one of its calls is not proved. (Before the compiler fix `e794b997` there were 28 more, in
`gidneyCompare`, whose blocks were printed without the `patch` tag.) One prime now spends 26.4 s of its
61.3 s in lookups. Since the compiler `5e6ae851` the check proves those 18 calls: that is the point after this
one.

## Status of the figures

- **Cold `.qec`.** `prepare_qec` at `464181a4` on the committed `.qppm` of the repaired program (joined LF md5 `a099114f`),
  with the stream point's recipe, `--opt family-extents` and this folder's `spec.args` (`maskBits=28`).
- **Compile.** The staged compiler at `7a7f335c` (first recorded at `464181a4`; see the re-recordings below),
  at the instance `../Instance/rsa2048.inputs`, with
  `peel-first`, `program-room`, `stream-decodes` and `keep-routes=surfaceRoundLogicalAncilla__Surface`, in
  one pass. Every staged checker passed: C2 0 unverified
  (36,023 helper checks, 206 merges); C5 38,013 separations, 0 not proved; C6 1,203,085 trip pairs examined, 29 loops not compared, 92 left to the VM, 0 not proved; the round-block check: 183 data calls inside
  the hot family's extent, 0 not proved.
- **VM.** The resource VM at `33982b32`, at the same instance file, in measured-services mode, table
  arguments abstracted.
- **Re-recorded 2026-10-11 for soundness finding S11 (compiler fix `e794b997`).** The allocation pass printed an
  encoded block of a copied loop body (`peel-first`, `presence-split`) without `patch`: 10 of this listing's
  100 requests of 625-qubit blocks, all in `gidneyCompare`. The VM charges a `patch` request as a maintained
  block while it is live and did not charge these. The listing compiled with the fix (`38bf0667`) is the one
  recorded here before (`e6f8a2ca`) with `patch` added to those 10 requests and their 10 releases; every time
  and the compile report are the same. The verdict is `RESOURCE_VALIDATED` with the same runtime, peak qubits
  and service reservations; of its other fields only the block-time totals moved (`block_ns` and
  `block_rounds`, overall and for the surface code: +0.0012%).
- **Re-recorded 2026-10-11 for soundness finding S15 (compiler fix `7a7f335c`).** A guarded block is decided by
  the classical read of its selector, printed just before it (`SEL -> pauli_frame_update`, 40 ns on this
  machine). The scheduler did not make a guard wait for that read: in the listing recorded before
  (`38bf0667`) the body of 101 of the 106 guards started before the read ended, by up to 664,088 ns. With
  the fix every guard starts at or after its read's end (`4d780dc3`).
  - The listing differs in 2,504 of its 361,770 lines: 2,478 start times, 14 loop periods and 12 spans,
    and nothing else. The compile report differs in the count of trip pairs (1,203,090 to 1,203,085).
  - The verdict is `RESOURCE_VALIDATED` at 1,329,924,602,133,029 ns: 8.11 s more per shot (+0.00061%; it
    was 1,329,916,489,866,629 ns), still 15.39 d. The peak of 1,054,214 qubits and the six service
    reservations are the same. Of its other fields the block-time and qubit-time totals rise by 0.0006%
    and the record count of the classical-memory breakdown falls by 1.
  - One prime is 61,292,175,971 ns (61,291,802,211 ns before).
- **What the carried conjuncts rest on.** The layout pass's proof, made when it places a gadget in a family,
  that each call site's footprint lies inside the family; the lower end was already carried on the same
  ground. An independent evaluation at the instance (`check_qec_requires`, default limit) finds no
  conjunct false: of the 272 carried upper ends, 114 hold at every call it enumerates and 158 are not
  decidable there (their gadget has more than 1,000,000 distinct calls).
- **Streamed decodes.** As at the stream point: a decode's window is its rounds times the shortest
  round-helper span, and the VM checks only that the window lies inside the decode's frame.
- **Proof.** The `.prog` stage is proved under `Assumption2 u` (the paper's Assumption 2 on the ideal masked
  state, not proved) and `SuccessMargin u` (numeric, proved at the RSA-2048 point); the readout gap is proved
  ([soundness audit, S2](../../../../../../docs/maintenance/SOUNDNESS_AUDIT_2026-10-10.md)); the `.qppm` →
  `.qec` chain still lacks its `when !` / `|AutoCCZ>` rules (in progress; the Lean `.qec` language reads both
  since `c580304d`).

## Files

| File | What it is | md5 (LF) |
|---|---|---|
| `local_q1055k.machine` | `../Counterfactual_q1051k_stream/stream_q1051k.machine` with `qubits` 1,055,000 | `79d159d9675e0c1917baad403838afea` |
| `spec.args` | `../PaperMachine_q1M/spec.args` with `maskBits=28` | |
| `Gidney2025.qec/` | the cold `.qec` with the placed gadgets' upper ends (`family-extents`) | `d425578f2e72c5e219ae3a0fddfc8349` |
| `Gidney2025.sysprog/` | the listing as compiled | `4d780dc3104f7054ef93cbfaeaecc332` |
| `vm_local_q1055k_33982b32.json` | the VM's verdict: `RESOURCE_VALIDATED` | |

`yoked_ws.qec/`, `gidney2025.layout` and `gadgets.sysspec` are `../Counterfactual_q1051k_ws/`'s; the instance
is `../Instance/rsa2048.inputs` (md5 `93f5c785d4855f9e91f16c7be37bebf7`), for the compile's `--point` and the
VM's `--inputs` alike. Read stage folders only through
`python3 scripts/program_sources.py join DIR OUT`.

## Reproducing

From the repository root, with `N=FormalRV/Audit/Gidney2025/Resource/Inputs/Instance/rsa2048.inputs`,
`W=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1051k_ws` and
`F=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1055k_local`. Use LF-exact inputs.

1. **The cold `.qec`** (about 2 min): the command of `Counterfactual_q1051k_ws`, step 1, with one more option.

       prepare_qec <(join FormalRV/Audit/Gidney2025/Gidney2025.qppm) --code surface --distance 25 \
         --layout $W/gidney2025.layout --codes-from <(join $W/yoked_ws.qec) $(cat $F/spec.args) \
         --opt synth-rotations --opt fuse-toffoli --opt fuse-ccz --opt fuse-hcxh --opt fuse-cx-pair \
         --opt fuse-cx --opt fuse-cz --opt dead-port-read --opt stream-z --opt fuse-fanout \
         --opt family-extents --requires -o cold.qec

2. **The listing** (about 3.5 min), with the 4 GiB-stack copy of the staged compiler, run inside the
   repository. The option list is `PaperMachine_q1M`'s with `stream-decodes`, and `keep-routes` naming one
   helper:

       qec_sys_staged cold.qec --machine $F/local_q1055k.machine --system-spec $W/gadgets.sysspec \
         --maintenance background --point $N -o g25.sysprog \
         --opt <PaperMachine_q1M's list up to program-room>,stream-decodes,keep-routes=surfaceRoundLogicalAncilla__Surface

   `SYSC_L2B_ALL=1` prints every round call the round-block check does not prove.

3. **The VM verdict** (about 4.5 min):

       FORMALRV_VM_ACTUAL_SERVICES=1 FORMALRV_VM_STRUCTURE_LIMIT=4000000000 FORMALRV_VM_ABSTRACT_TABLE_ARGS=1 \
         resource_vm.exe g25.sysprog --json --validate-resources --inputs $N

**Listing.** The compiled listing `Gidney2025.sysprog/` was removed on 2026-10-26: it is compiled output, regenerable from this folder's inputs with the compiler and options above, and it is in git at `e4d8062db`. The verdict JSON beside it is kept.
