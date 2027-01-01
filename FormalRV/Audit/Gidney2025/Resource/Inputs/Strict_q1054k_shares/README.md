# Gidney2025 on 1,054,000 qubits: the System row in strict mode

The cold-storage QEC program `Gidney2025.qec/` here, compiled with derived contracts and judged by the VM in
strict mode (`--require-specs`, its default rule), on `local_q1054k.machine`. Since 14 November 2026 the System row of
the runtime hierarchy is the same recipe on the machine of the seven-audit standard, 6.750 days
([`../Standard/`](../Standard/README.md), `../../Reports/HierarchicalRuntime/Gidney2025.system.json`); the results
below are on this folder's machine, the machine before the standard.

**Result (2026-11-02, the instance of 20,980 primes).** The listing at the audit root,
[`../../../Gidney2025.sysprog/`](../../../README.md), recompiled by the recipe below at the 2026-11-02 instance
(feature G25 F02), meets its written program specification:
**586,232,220,930,274 ns = 6.785 days**, peak 1,053,667 qubits on 1,054,000, every gadget, maintenance
and program contract checked (`vm_strict.json`, RESOURCE_VALIDATED, `require_specs: true`; on the VM of
record, source sha1 `0a2ebfcc…`, 2,074 CPU-s and 5.9 GB, rerun 2026-11-09 at `closure/verify-mac` c1fc48bc3; the
same figures on `3e1d8ee4…` on 2026-11-06, on `070b95d3…` on 2026-11-03, on `4323ff7e…` on 2026-11-02 and as the
first run on the BASE7 VM `d83cdcea…`, 1,818 CPU-s, 6.3 GB). The VM of record adds `source_record_reads`: "not shown written", at most
1,021,380,997 bits of source records whose write it cannot show to come first; it refuses none. Listing md5 `bd062f266deb12dc74f139c0925e62a4` (joined, LF); it differs from the
2026-10-20 listing only in three contract lines, the program's (288,807,644 → 280,931,644 qubits, the
compositional bound) and the two maintenance phases' windows. The service reservations are unchanged.

**Result (2026-10-20, the instance of 21,696 primes, now `../Instance/rsa2048_2026-10-10.inputs`).** The
listing then at the audit root met its written program specification: **606,236,849,758,682 ns = 7.017
days**, peak 1,053,667 qubits, listing md5 `c0ff6d637d55c6d8c7f6fd541c38aa7a`.

**What changed (2026-10-20).** The cold `.qec` is lowered from the `.qppm` compiled with `S-ACCX-OPEN`
(`docs/design/CCZ_SELECTION_PASS.md` §8.16): `gidneyFirst`, the first segment of every Gidney adder, takes its
Toffoli through one `|AutoCCZ>` state, as the other three Toffoli windows do, where it took one `|CCZ>` state
and Clifford corrections by merges. Its contract falls from 705,818 to 429,430 ns and its region grows from
26,996 to 34,490 qubits (the nine-site state); the peak and every service reservation are unchanged. The point
before, on the cold `.qec` `c537e62f` of `../Counterfactual_q1054k_guard_windows/`, was 609,553,334,398,122 ns
(7.055 d), with the same peak and reservations.

| Service | VM reservation | Machine limit |
|---|---:|---:|
| Decoders | 1,486 | 1,550 |
| Classical data, bits/µs | 821,354 | 922,272 |
| Qubit routing, qubits/µs | 121,200 | 121,680 |
| Parallel gates | 287,889 | 461,136 |
| Ancilla supply, qubits/µs | 1,188,292 | 1,844,544 |
| Factories | 6 | 6 |

## Recipe

From the repository root, with the compiler and VM of the commit that installs this point; `prepare_qec` built at `57e1e138b`
writes the cold `.qec` byte for byte, the current compiler does not. The cold `.qec`
(joined LF md5 `c14e4090fb29c4d6ec1fa793b4f113f6`, about 5 minutes; `44ca6eba…` before 2026-11-02, when the compiler's carried `requires` began to pair renamed formals in the formals' order: `lookupPP` now carries `cb + 2^a - a - 1 ≤ dim` where it carried `posBase + 3*W ≤ cb`, and the listing is byte-identical) is the recipe of
`../Counterfactual_q1054k_guard_windows/` on the installed `.qppm`, with
`W=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1051k_ws` and
`L=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1055k_local`:

```text
prepare_qec <(join FormalRV/Audit/Gidney2025/Gidney2025.qppm) --code surface --distance 25 \
  --layout $W/gidney2025.layout --codes-from <(join $W/yoked_ws.qec) $(cat $L/spec.args) \
  --opt synth-rotations --opt fuse-toffoli --opt fuse-ccz --opt fuse-hcxh --opt fuse-cx-pair \
  --opt fuse-cx --opt fuse-cz --opt dead-port-read --opt stream-z --opt fuse-fanout \
  --opt family-extents --opt gadget-read --opt reset-read --opt merge-phase --opt placed-requires \
  --requires -o Gidney2025.qec
qec_sys_staged FormalRV/Audit/Gidney2025/Resource/Inputs/Strict_q1054k_shares/Gidney2025.qec \
  --machine FormalRV/Audit/Gidney2025/Resource/Inputs/Strict_q1054k_shares/local_q1054k.machine \
  --maintenance background --point FormalRV/Audit/Gidney2025/Resource/Inputs/Instance/rsa2048.inputs \
  -o Gidney2025.sysprog --report compile.report.json \
  --opt pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,actual-services,layered-rounds,pack-loops,late-items,min-arms,presence-split,dyadic-clocks,fan-ladders,derive-decoders,reserve-maintenance,local-rounds,peel-first,program-room,stream-decodes,prompt-releases,frame-order,heavy-route,cell-decode,late-prep,wide-loops,guard-windows,derive-contracts,maintenance-routing=8000,maintenance-classical=20000
resource_vm Gidney2025.sysprog --json --validate-resources --require-specs --provenance \
  --machine FormalRV/Audit/Gidney2025/Resource/Inputs/Strict_q1054k_shares/local_q1054k.machine \
  --inputs FormalRV/Audit/Gidney2025/Resource/Inputs/Instance/rsa2048.inputs
```

The compile ran with `FORMALRV_HEAP_BUDGET_MB=1600` (on 2026-11-02: 280 s, 2.55 GB; 13 minutes and 2.3 GB on
2026-10-20); the VM with `OCAMLRUNPARAM=s=8M,o=60`, `FORMALRV_VM_STRUCTURE_LIMIT=4000000000` and
`FORMALRV_VM_ABSTRACT_TABLE_ARGS=1` (30 minutes, 6.3 GB; 65 minutes and 5.6 GB on 2026-10-20). The listing is md5
`bd062f266deb12dc74f139c0925e62a4` (joined, LF). The listing is folded into a stage folder with
`scripts/program_sources.py split`; the derived listing prints the machine input it was compiled for in its header.

## What the figures rest on

- **The machine** is the point's machine of record (`../Counterfactual_q1054k_guard_windows/local_q1054k.machine`)
  in canonical form, with the maintenance inputs strict mode requires (`spec inputs.maintenance@…`: the data
  blocks of each code, the outer phase's period and the encoded-ancilla marker). The period is the compiled
  inner round's, 4,444 × 21,325 ns, so it is read from a first compile and then pinned.
- **Derived contracts** (`derive-contracts`): the compiler prints every gadget's, every maintenance phase's and
  the program's contract; the VM checks each against its body. The program contract's `qubits` field is the
  compositional bound over called instances (288,807,644), above the machine; the VM's peak, 1,053,667, is
  checked against the machine's 1,054,000.
- **Rounds inside a patch are unrouted** (our decision 2026-10-04), decided per round helper on tiles
  (`Expand_checks.local_round`, commit `14263282`): the yoked block's inner phase is local, its outer phase is
  routed. The listing's check L2b did not prove that `gQftStage__Cold` names one block in its call of the inner
  helper (`(rv_database + base + k)/194*34969`), so the compile keeps the inner rounds routed, within the share
  below.
- **Per-block maintenance shares** (ours; Gidney et al. state no routing for cold storage):
  `maintenance-routing=8000` and `maintenance-classical=20000` schedule each maintained block's round helpers
  within 8,000 qubits/µs of routing and 20,000 bits/µs of classical data. The seven yoked blocks then reserve
  92,400 qubits/µs of routing (8,000 for the inner round and 5,200 for the outer, a block); their inner round
  takes 21,325 ns, and their outer round 27,250 ns once every 4,444 inner rounds.
  With a routing share of 1,000 the derived listing is 958,803,406,049,497 ns (11.10 d), also validated
  strictly; a larger share leaves the program too little routing.
- **The memory-tails listing** (6.65 d, `../Counterfactual_q1054k_guard_windows/`, at the audit root) was judged in the VM mode
  `--memory-tails`, which strict mode refuses, with authored placeholder contracts and
  `FORMALRV_VM_ACTUAL_SERVICES`; it reserves no routing for the yoked blocks' background rounds, whose inner
  helper routes and whose outer phase joins patches. This point charges them.
