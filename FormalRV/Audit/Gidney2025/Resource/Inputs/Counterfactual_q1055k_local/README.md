# Data rounds without routes: 1,055,000 qubits (current point)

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

**Result (VM at `33982b32`, 2026-10-10).** On 1,055,000 qubits (`local_q1055k.machine`) the listing as
compiled is **validated: 1,326,484,148,796,855 ns = 15.35 d, 1,054,214 peak qubits**, one factory at a time,
1,124 decoders at the peak. That is 5.4% over the paper's one million qubits (the stream point: 5.0%).

| | Runtime | One prime | Peak qubits | Machine |
|---|---:|---:|---:|---:|
| the stream point (both surface round helpers routed) | 16.11 d | 64.30 s | 1,050,388 | 1,051,000 |
| this point (data rounds without routes) | **15.35 d** | 61.29 s | **1,054,214** | 1,055,000 |

Compiled for 1,051,000 qubits, the same recipe gives a listing the VM refuses: its peak reservation is
1,054,214 (gap study §6).

| Service | VM reservation | Machine limit |
|---|---:|---:|
| Decoders | 1,124 | 1,550 |
| Classical data, bits/µs | 872,406 | 922,272 |
| Qubit routing, qubits/µs | 121,680 | 121,680 |
| Parallel gates | 321,794 | 461,136 |
| Ancilla supply, qubits/µs | 1,382,120 | 1,844,544 |
| Factories | 1 | 6 |

The routing service is still at its limit: the logical-ancilla round helper keeps its routes. The check does
not prove 46 of its calls ([gap study §6](../../Reports/GAP_ATTRIBUTION.md#6-counterfactual-measurements)):
28 in `gidneyCompare`, whose block is requested as plain ancillas without the `patch` tag, and 18 in
`powerProductRelease` and `tailAfterPrimes`, where two calls are not proved apart. A helper keeps every route
when one of its calls is not proved. One prime now spends 26.4 s of its 61.3 s in lookups.

## Status of the figures

- **Cold `.qec`.** `prepare_qec` at `19a582f9` with the stream point's recipe and `--opt family-extents`.
  Against the stream point's cold `.qec` (`2d9b659a`) only `requires` lines differ.
- **Compile.** The staged compiler at `19a582f9`, with `peel-first`, `program-room`, `stream-decodes` and
  `keep-routes=surfaceRoundLogicalAncilla__Surface`, in one pass. Every staged checker passed: C2 0 unverified
  (36,023 helper checks, 206 merges); C5 38,013 separations, 0 not proved; C6 1,203,090 trip pairs proved in
  order, 29 loops not compared, 92 left to the VM, 0 not proved; the round-block check: 183 data calls inside
  the hot family's extent, 0 not proved.
- **VM.** The resource VM at `33982b32`, in measured-services mode, table arguments abstracted.
- **What the carried conjuncts rest on.** The layout pass's proof, made when it places a gadget in a family,
  that each call site's footprint lies inside the family; the lower end was already carried on the same
  ground. An independent evaluation at the audit inputs (`check_qec_requires`, default limit) finds no
  conjunct false: of the 272 carried upper ends, 114 hold at every call it enumerates and 158 are not
  decidable there (their gadget has more than 1,000,000 distinct calls).
- **Streamed decodes.** As at the stream point: a decode's window is its rounds times the shortest
  round-helper span, and the VM checks only that the window lies inside the decode's frame.
- **Proof.** As at `Counterfactual_q1051k_ws`: the `.prog` stage is proved; the `.qppm` → `.qec` chain still
  lacks its `when !` / `|AutoCCZ>` rules (in progress; the Lean `.qec` language reads both since `c580304d`).

## Files

| File | What it is | md5 (LF) |
|---|---|---|
| `local_q1055k.machine` | `../Counterfactual_q1051k_stream/stream_q1051k.machine` with `qubits` 1,055,000 | `79d159d9675e0c1917baad403838afea` |
| `Gidney2025.qec/` | the cold `.qec` with the placed gadgets' upper ends (`family-extents`) | `c2fe0a9d6d9109b147d036333d8b018d` |
| `Gidney2025.sysprog/` | the listing as compiled | `b93a846d403d614dd80f8e499395e2bb` |
| `vm_local_q1055k_33982b32.json` | the VM's verdict: `RESOURCE_VALIDATED` | |

`yoked_ws.qec/`, `gidney2025.layout` and `gadgets.sysspec` are `../Counterfactual_q1051k_ws/`'s; `spec.args`
and `execution.inputs` are `../PaperMachine_q1M/`'s. Read stage folders only through
`python scripts/program_sources.py join DIR OUT`.

## Reproducing

From the repository root, with `Q=FormalRV/Audit/Gidney2025/Resource/Inputs/PaperMachine_q1M`,
`W=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1051k_ws` and
`F=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1055k_local`. Use LF-exact inputs.

1. **The cold `.qec`** (about 2 min): the command of `Counterfactual_q1051k_ws`, step 1, with one more option.

       prepare_qec <(join FormalRV/Audit/Gidney2025/Gidney2025.qppm) --code surface --distance 25 \
         --layout $W/gidney2025.layout --codes-from <(join $W/yoked_ws.qec) $(cat $Q/spec.args) \
         --opt synth-rotations --opt fuse-toffoli --opt fuse-ccz --opt fuse-hcxh --opt fuse-cx-pair \
         --opt fuse-cx --opt fuse-cz --opt dead-port-read --opt stream-z --opt fuse-fanout \
         --opt family-extents --requires -o cold.qec

2. **The listing** (about 3.5 min), with the 4 GiB-stack copy of the staged compiler, run inside the
   repository. The option list is `PaperMachine_q1M`'s with `stream-decodes`, and `keep-routes` naming one
   helper:

       qec_sys_staged cold.qec --machine $F/local_q1055k.machine --system-spec $W/gadgets.sysspec \
         --maintenance background --point $Q/execution.inputs -o g25.sysprog \
         --opt <PaperMachine_q1M's list up to program-room>,stream-decodes,keep-routes=surfaceRoundLogicalAncilla__Surface

   `SYSC_L2B_ALL=1` prints every round call the round-block check does not prove.

3. **The VM verdict** (about 4.5 min):

       FORMALRV_VM_ACTUAL_SERVICES=1 FORMALRV_VM_STRUCTURE_LIMIT=4000000000 FORMALRV_VM_ABSTRACT_TABLE_ARGS=1 \
         resource_vm.exe g25.sysprog --json --validate-resources --inputs $Q/execution.inputs
