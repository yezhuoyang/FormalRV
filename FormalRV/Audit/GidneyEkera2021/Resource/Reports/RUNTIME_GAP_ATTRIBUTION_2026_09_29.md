# GE2021 runtime gap after scheduling (2026-09-29)

This report asks how much of the distance between our GE2021 schedules and the paper's runtime
comes from our compilers, how much from our machine model or the audit program, and how much is
left for the paper. It builds on the [faithfulness ledger](FAITHFULNESS_LEDGER.md), which
classifies the program and machine choices.

Every figure is at the paper point: RSA-2048, d = 27, w_exp = w_mul = 5, 606 exponent windows,
418 multiplication windows, c_sep = 1024. That gives 2 · 418 · 606 = 506,616 lookup additions.

## Headline

The owner requires every two-qubit gate to be routed (decision of 2026-09-28). The admissible
figures therefore come from the staged chain. R2's figure uses unrouted two-qubit gates
(`--local-checks`, `FORMALRV_STANDARD_ROUND`, `FORMALRV_LOCAL_ENCODER`) and is a comparison figure
only (formalrv-d5, 2026-09-29, recorded in `docs/design/DECLARED_TRIP_CLOCKS.md`).

| Schedule | Runtime | Status |
|---|---|---|
| Paper (`main.tex` 870–888) | about 37 ms per lookup addition; about 7 h (8 h in the title) | estimate |
| **Staged chain**, one-zone source, AutoCCZ, 100 ns routes, layered rounds, paper system machine | **1.100 × 10¹⁶ ns ≈ 127.3 d** (382× the 8 h) | admissible: every gate routed; templates certified by C2; capacities by C6; not VM-admitted (a 3 h run ended without a verdict) |
| Staged chain, same, AutoCCZ, 1,000 ns routes | 1.674 × 10¹⁶ ns ≈ 193.8 d | as above |
| Staged chain, same, plain CCZ, 1,000 ns routes | 2.127 × 10¹⁶ ns ≈ 246.2 d | as above |
| R2 chain, one-zone source, its opt-in rules, **no streamed decoding**, plain CCZ | 1,515,079,068,954,603 ns = 17.54 d (peak 19.43 M qubits) | comparison only: unrouted two-qubit gates; `RESOURCE_VALIDATED` on the paper system machine |
| R2 chain, same, with streamed decoding | identical | comparison only (formalrv-d5) |
| R2 chain with AutoCCZ | 13.95 d on a loose machine | exceeds the paper machine's parallel gates, decoders and classical bandwidth (VM refuses) |

Removing R2's streamed-decode rule (a uniform reaction time, which the owner ruled out) did not
change R2's runtime at all: its decodes are off the critical path.

The two chains answer different questions. R2 shows how far the same construction goes with
unrouted rounds, merged rounds, port-pitch call overlap, magic prefetch and grouped reads. Its
lowering rules are not semantically certified, and a small test found R2 validity defects before
(2026-09-27). The staged chain certifies every emitted template (C2) and system call (C4), and
checks capacity (C6).

## Addendum (2026-09-29 evening): owner decisions and new results

The owner answered two open questions:
- The staged chain keeps every two-qubit gate routed (no route-free local checks), but the
  system's route latency is a tunable machine parameter.
- AutoCCZ is adopted, using general syntax only.

**Route latency** (staged, one-zone source, plain CCZ, placeholder factory contracts):

| Route latency | 1,000 ns | 100 ns | 10 ns | 1 ns |
|---|---|---|---|---|
| Surface round | 2,575 ns | 1,675 ns | 1,585 ns | 1,576 ns |
| Program bound | 246 d | 182 d | 225 d | 1,239 d |

A route's bandwidth demand is qubits ÷ latency, so below about 100 ns the machine's routing
bandwidth (2.83 M qubits/µs) is the limit. We use 100 ns.

**AutoCCZ.** R1's `lower_autoccz` already wrote the delayed-choice fixups with existing
statements: a runtime if/else of readouts (owner-approved negated selectors) and conditional
frames. It is now wired into the Toffoli and CCZ fusions (`--opt autoccz`), and the
`test/fused_cx.exe` regression (sampled trajectories for CCZ, CCX, MAJ, UMA) passes. On the
one-zone source it turns 8 CCZ states into AutoCCZ states and 163 merges into 115. The staged
compiler lowers the if/else to positive guards (C2 certifies all 115 merges), and R2's driver now
reads `spec factory_autoccz`.

**Staged chain, on the paper system machine (R2's factory contracts), one-zone source:**

| Configuration | Spacelike MAJ | Program bound |
|---|---|---|
| plain CCZ, route 1,000 ns | 3.91 ms | 2.127 × 10¹⁶ ns (246.2 d) |
| AutoCCZ, route 1,000 ns | 2.55 ms | 1.674 × 10¹⁶ ns (193.8 d) |
| AutoCCZ, route 100 ns, layered rounds (round 1,175 ns) | 1.68 ms | **1.100 × 10¹⁶ ns (127.3 d)** |

`layered-rounds` (a new general pass) emits a round's ladders step by step. It applies only when a
round's qubits fit one route; on the corpus machines they never do, and the corpus is unchanged.

**R2 with AutoCCZ** (the owner's settings: no local checks, 100 ns routes; and also R2's own local
checks) is refused by the VM: `max_parallel_gates: reservation 10662008 exceeds limit 10365264`.
The AutoCCZ factory contract reserves 120,120 gates, and R2's overlap pitch does not budget for
it. formalrv-d5 reproduced this (20:43): on a loose machine the same R2 schedule is 13.95 d, but
on the paper machine it exceeds three capacities, parallel gates (10.66 M), decoders (14,505) and
classical bandwidth (21.1 M bits/µs). R2 has no capacity-aware scheduling, so 13.95 d is not an
admissible figure. R2's validated figure therefore remains the plain-CCZ one with local checks,
17.54 d, which uses a rule the owner declined for the staged chain. The staged chain schedules
within every capacity (C6).

**VM admission of the staged listing.** Following formalrv-d5's diagnosis of the VM's
loop-private rule and its all-taken guard envelope, three changes were made:
- fan members' workspace is laid out round-major;
- cat layer loops are bounded (`i < min(2^l, m − 2^l)`) instead of guarded;
- record parities with a literal family count declare their exact bit count.
With these the VM runs past every earlier refusal, but it has not reached a verdict. A 3 h run
of the AutoCCZ, 1,000 ns listing (20:33–23:33, peak 3.10 GB) was stopped at its time limit with
no refusal and no admission. The figures above are therefore P6 upper bounds, certified by C2,
C4 and C6, and not yet VM-admitted.

**Updated standing.** Against the paper's 8 h, the staged chain's best bound is 127.3 d (382×).
With AutoCCZ in place, the plain-CCZ fixups are no longer a program deviation. What remains ours
is merged rounds and call overlap on the runway chain (§ "Ours: still open").

## Where the time goes (R2, 17.38 d in modular exponentiation)

This breakdown is of R2's comparison schedule, which uses unrouted two-qubit gates. The admissible
staged schedule is slower in every component, so the ratios to the paper below are the optimistic
ones.

The modular exponentiation's span, split into terms (tool [`r2_span_terms.py`](../Tools/r2_span_terms.py))
and divided by the 506,616 lookup additions:

| Component | R2, per lookup addition | Paper | Ratio |
|---|---|---|---|
| Lookup: 1,023 unary-iteration nodes × 1.20 ms | 1.23 s | 14 ms (d/2 cycles per entry, "double-access hallways", line 870) | 129× (with the leaves below) |
| Lookup leaves: 1,024 × 403 µs, plus 80 ns per leaf per bit | 0.58 s | (included above) | |
| Unlookup phase-up: 2,048 target bits × 358 µs, one bit at a time | 0.73 s | about 1 ms for "the remaining bits" (line 874) | about 700× |
| Runway addition: 2 pieces × 1,061 MAJ steps × 49 µs + 1,061 UMA steps × 52 µs | 0.22 s | 22 ms, reaction limited (line 873) | 10× |
| Everything else | about 0.20 s | | |
| **Total** | **2.96 s** | **37 ms** | **80×** |

## Attribution

### Ours: fixed on 2026-09-29 (staged chain)

Each item below is a general pass or fix in `compiler/lib/sysc_*.ml`, documented in
`docs/design/QEC_TO_SYS_PASSES.md` §4.6a. The corpus stayed at 52 of 66 programs passing both VMs
(64 of 66 on the OCaml VM) throughout. Two small cases got about 1% slower from literal cat checks.

The GE2021 staged upper bound fell from 2.25 × 10¹⁷ ns to 2.07 × 10¹⁶ ns (older source), in order:

| Change | GE2021 bound (ns) | What it removed |
|---|---|---|
| start of day (parity-unlookup source, colour rounds, parallel decode, fan cat checks) | 2.25 × 10¹⁷ | |
| cat checks for family merges | 2.02 × 10¹⁷ | a fan-out ladder from one check qubit |
| member blocks of a family loop move with the index | 9.1 × 10¹⁶ | fan member ladders run in parallel |
| `route-rounds` | 6.1 × 10¹⁶ | a round took 5.6 µs (one route per colour); now 2.6 µs |
| literal-merge cat checks, `round-major` extraction, `trip-clocks` | 4.4 × 10¹⁶ | the IQFT charged all 9.2 M rotation pairs the longest word |
| precise cross-signature dependencies in P6 | (MAJ 3.72 → 3.05 ms) | cat CZs onto a logical-ancilla block were serialized |
| `trip-clocks` for floors by an index-free divisor | 3.32 × 10¹⁶ | IQFT 1.08 × 10¹⁶ → 3.9 × 10¹³ ns (10.7 h) |
| `peel-first` | 2.31 × 10¹⁶ | the MAJ/UMA chains charged every step both the First and the Trip variant |
| long accesses as intervals in P6 | 2.07 × 10¹⁶ | a 35,000-qubit factory workspace blocked every ancilla request for 135 µs |

Earlier the same day: reaction time is derived, never assumed (the streamed-decode shortcut was
withdrawn); unlowered rotations are refused.

### Ours: still open (staged chain, with the evidence that closes them)

Each item is shown feasible by the R2 chain on the same machine, so none of it is the paper's gap:

- **Merged rounds.** A merge's product checks and its parents' checks run as separate rounds:
  27 × 2.5 µs, then 27 × 2.6 µs. R2 runs one merged round of 1.7 µs.
- **Round time (settled).** R2's `--local-checks` with the standard four-layer schedule gives
  1,025 ns without routing. The owner kept every two-qubit gate routed and allowed the route
  latency to be tuned; at 100 ns with `layered-rounds` the staged round is 1,175 ns (addendum).
- **Call overlap on the runway chain.** R2 overlaps consecutive MAJ calls at a 49 µs pitch; the
  staged chain still takes 3.91 ms per step (plain CCZ, 1,000 ns routes). The staged compiler
  computes per-address port windows of a callee and uses them when pipelining loops of calls.
  An option that took blocks under different address signatures not to alias reached only
  3.78 ms, rested on an assumption P6 cannot prove, and was removed at the consolidation. With
  `actual-services` the remaining obstacles are two:
  - record footprints are merged into one run per band, so the carry records' windows cover
    nearly the whole call;
  - the `.qec` syndrome frame and the invented one are disjoint by construction, but P6 does not
    use that.
  Both are fixable in P6.
- **Unlookup phase-up.** R2 runs 2,048 per-bit phase-ups one after another (358 µs each, 25% of
  R2's runtime). Whether they can run in parallel is a scheduling question to settle before this
  term is attributed to anyone.

### Our model (not the paper, not a schedule defect)

- **Routing latency.** The paper system machine charges a 1 µs route. It is an extension
  parameter, which the owner allows to be tuned; the best staged figure uses 100 ns (addendum).
  With local checks R2 does not pay it for stabilizer rounds.
- **Reaction time is derived.** A decode is charged its input transfer at the decoder bandwidth,
  its 10 µs latency, one decoder and queueing: 37–64 µs per merge outcome on this machine. On the
  best schedule this changed nothing, because decodes are off the critical path.

### The audit program (not the paper)

- **Plain CCZ with Clifford fix-ups (resolved 2026-09-29 evening).** Every Toffoli used a plain
  |CCZ⟩ state and up to three conditional fix-up surgeries: 1.44 ms per Toffoli in the staged
  worst-case bound. The paper uses AutoCCZ states (line 774), whose fix-ups are delayed-choice
  measurement bases. R1's `--opt autoccz` now writes them with general syntax, and both chains
  read `spec factory_autoccz` (addendum).

### The paper (candidate genuine gaps)

After the items above, the remaining factor is in how the paper prices logical operations:
- **Lookup: 1.8 s against 14 ms.** The paper charges d/2 surface-code cycles per table entry
  (line 870). A unary-iteration node in our program is an AND (CCZ injection: three merges of d
  rounds) plus CNOT merges, each of at least d rounds and followed by a decode. It is 1.2 ms in the
  best schedule. The paper's "double-access hallways"
  would have to do a node in 13.5 µs, below one merge. The paper gives no circuit that does, so
  this is the largest candidate gap.
- **Addition: 0.22 s against 22 ms.** The paper's reaction-limited adder (line 873) charges one
  reaction time per carry step. Even the spacelike chain has a 49 µs pitch on the best schedule:
  5× the 10 µs, set by the factories (the chain holds all 28) and by the carry's decode and
  teleport.

## Completeness

- Staged chain: C2 certified every GE2021 template (0 unverified, 163 merges, 1,456 check rows).
  The listing is a P6 upper bound at the paper point. A 3 h VM run at the paper point ended
  without a verdict (no refusal); the corpus runs through both VMs. Side conditions reported: distinct
  family members and distinct blocks in extraction bands.
- Attribution: 4 of the 5 lookup-addition components are classified. The unlookup phase-up is
  not; it waits on the scheduling question above.
- Estimated completion of the attribution: about 75%. Open: staged parity with R2 (merged rounds,
  local checks, call overlap), a VM run of a staged listing at the paper point, and the unlookup
  question.

## Reproducing

Inputs, in [`../Inputs/RuntimeGap`](../Inputs/RuntimeGap):
- `paper_route1000.machine` is the paper system machine of the R2 GE2021 runs, byte for byte
  (`compiler/_scratch/ge_cp_repro/full_paper/paper_system.machine`), with its factory contracts,
  including `factory_autoccz`. `paper_route100.machine` is the same with `route_latency_ns: 100`.
- `gadgets.sysspec`: one contract per gadget at the machine's capacities, with qubits and runtime
  unbounded (written by [`make_staged_inputs.py`](../Tools/make_staged_inputs.py)).
- `execution.inputs`: the A.2 paper point (RSA-2048), from the one-zone build.

Source. The one-zone, parity-unlookup `.qppm` is formalrv-3c's GE2021 source switch, staged and not
yet installed. Until it lands, it is at `compiler/_scratch/onezone_parity/out/60_GE2021.qppm`.

Steps (binaries from `compiler/_build/default/bin`):
1. `.qec`: `prepare_qec SOURCE --code surface --distance 27 --opt synth-rotations --opt grid-layers
   --opt fuse-cx --opt fuse-cz --opt fuse-fanout --opt fuse-ccz --opt fuse-toffoli
   --opt dead-port-read --opt fuse-cx-pair --opt reset-read --opt fuse-hcxh --opt pipeline-carry`.
   Add `--opt autoccz` for the AutoCCZ rows.
2. Staged listing: `qec_sys_staged QEC --machine M --system-spec gadgets.sysspec -o OUT
   --maintenance background --opt pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,peel-first,actual-services`.
   Add `,layered-rounds` for the 100 ns row. It takes about 150 s and 2.7 GB.
3. Program bound: `python ../Tools/sysprog_span.py OUT execution.inputs`. For a callee's terms, use
   [`sysprog_span_terms.py`](../Tools/sysprog_span_terms.py) `OUT execution.inputs GADGET`.
4. VM: `resource_vm.exe OUT --json --validate-resources --inputs execution.inputs` with
   `FORMALRV_VM_ACTUAL_SERVICES=1 FORMALRV_VM_STRUCTURE_LIMIT=4000000000`.

R2 (comparison only). The recipe is formalrv-d5's one-zone compile script
(`compiler/_scratch/onezone_parity/grid/compile.py`) with `FORMALRV_STREAM_DECODE` removed. It gives
the same figure as d5's streamed run, recorded in `docs/maintenance/CONSOLIDATION_2026-09-29.md`.
Evaluate terms with [`r2_span_terms.py`](../Tools/r2_span_terms.py) `LISTING execution.inputs GADGET`.
