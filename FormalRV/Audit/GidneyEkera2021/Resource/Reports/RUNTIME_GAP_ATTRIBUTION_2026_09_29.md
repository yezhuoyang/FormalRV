# GE2021 runtime gap after scheduling

This report asks how much of the distance between our GE2021 schedules and the paper's runtime
comes from our compilers, how much from our machine model or the audit program, and how much is
left for the paper. It builds on the [faithfulness ledger](FAITHFULNESS_LEDGER.md), which
classifies the program and machine choices. Last updated 2026-09-30; the history is in git.

Every figure is at the paper point: RSA-2048, d = 27, w_exp = w_mul = 5, 606 exponent windows,
418 multiplication windows, c_sep = 1024. That gives 2 · 418 · 606 = 506,616 lookup additions.

## Result

The admissible figure is **2.068 × 10¹⁵ ns ≈ 23.94 d**. The configuration is the staged chain,
one-zone source, AutoCCZ, 100 ns routes, `layered-rounds`, `pack-loops`, `late-items` and carried
preconditions, on the paper system machine at the A.2 point. That is about 4.08 s per lookup
addition, against the paper's 37 ms. It was 127.3 d on 2026-09-29. Each step is a general pass,
listed in `docs/design/QEC_TO_SYS_PASSES.md` §4.6b–§4.6d. Without `late-items` the figure is
24.74 d. C2 certifies every template (0 unverified), C4 every
system call, and C6 every segment. The corpus is unchanged: 52 of 66 programs pass both VMs, 64 of 66
the OCaml VM.

**VM: not admitted.** The figure is a P6 upper bound certified by C2, C4 and C6. Both remaining
refusals come from VM abstractions, not from a capacity or dependence violation:
- The default listing is refused at the lookup recursion (GADGET_PROFILE_NOT_ADMITTED, routing
  4.90 M). With a symbolic rank, the VM times a step's two sequential child calls by intervals and
  charges their peaks together.
- With `--opt …,recursion-share` (26.74 d) the VM walks past that refusal and the earlier ones
  (STEP_FIT at the cat layers, `cxCascade` routing). It stops at the unlookup grid:
  `maskedPhaseParity` makes a choice on a truncated subtraction in two loop indices, which the VM
  does not split (NONUNIFORM_LOOP).

Admission needs a trip-by-trip fallback in the VM (design doc §4.6c). formalrv-d5 judged the analogous
fallback sound, but VM changes are frozen for now.

## Choices behind the figure

- **Every two-qubit gate is routed** (owner decision, 2026-09-28). The route latency is a tunable
  machine parameter; we use 100 ns. On the plain-CCZ configuration, 1,000 ns gave 246 d, 100 ns
  182 d, 10 ns 225 d and 1 ns 1,239 d. Below about 100 ns the machine's routing bandwidth
  (2.83 M qubits/µs) is the limit, because a route's demand is qubits ÷ latency.
- **AutoCCZ states** (paper line 774), written by R1's `--opt autoccz` with general syntax only
  (owner decision, 2026-09-29). They replace plain |CCZ⟩ states with up to three fix-up surgeries.
- **Reaction time is derived, never assumed.** A decode is charged its input transfer at the decoder
  bandwidth, the 10 µs decoder latency, one decoder and queueing.
- **Carried preconditions** (owner decision, 2026-09-30). `prepare_qec --requires` carries each
  gadget's `.qppm` `requires` into its `.qec`, and the scheduler proves disjointness from them.
- **R2 is a comparison only.** R2 reaches 17.54 d on the same machine with its local checks, which
  leave two-qubit gates unrouted. With AutoCCZ, R2 exceeds the paper machine's parallel gates,
  decoders and classical bandwidth, and the VM refuses it.

## Three levels

| Level | Per lookup addition | Whole program |
|---|---|---|
| Paper (`main.tex` 870–875) | 37 ms: lookup 14 ms, addition 22 ms, the rest about 1 ms | about 5.2 h (8 h in the title) |
| Lower bound of our model, same program, ideal schedule | about 55 ms (below) | about 7.7 h |
| Our admissible schedule | 4.08 s | 23.94 d |

The lower bound charges only what the program and the machine force:
- **Lookup: 1,024 × 27 × 1.175 µs = 32.5 ms.** Each of the 1,024 leaves writes into the same 2,048-bit
  output register through one merge of at least d rounds. Merges on a block are serial in our model.
- **Addition: 2 × 1,061 × 10.1 µs = 21.4 ms.** Each carry step waits for one reaction: the 10 µs decoder
  latency plus the outcome bits at 728 bits/µs. The reaction time is derived, not assumed. For a carry
  outcome it comes out at the paper's value.
- **Unlookup and the window copy:** about 1 ms.

## Paper side: at most 1.4×

- **Double-access hallways (paper, candidate gap).** The paper runs the lookup at d/2 cycles per
  entry, two leaves at once through hallways on both sides of each output row (line 870, layout
  lines 782–788). It describes a layout but gives no circuit for two concurrent merges on one row. Our
  model serializes merges on a block, which doubles the lookup's lower bound (16.2 ms → 32.5 ms). This
  is the only item on the paper's side, 1.4× of the total.
- **Round time (our model).** Our round is 1,175 ns: every two-qubit gate is routed, at 100 ns routes
  (owner decision). The paper's cycle is 1 µs. The difference is 1.175× on the lookup, which is ours to
  own, not the paper's.
- **Reaction (no gap).** The paper's 10 µs reaction (line 873) matches our derived reaction for a
  carry outcome, so the addition's lower bound equals the paper's 22 ms.

## Our side: everything above the lower bound

The headline listing's span splits into exact terms (`sysprog_span_terms.py`). Per lookup addition:

| Component | Ours | Lower bound | What makes up ours |
|---|---|---|---|
| Lookup: 1,023 recursion steps | 0.98 s | 0 (hidden under the leaves) | Each step runs outside its children's leaves, and the exact recursion span (2^r − 1)·T + 2^r·B keeps it there. T = 956 µs: the AND takes 285 µs (a 135 µs wait for the AutoCCZ state, requested when the step starts, then about 150 µs of injection surgery and decoding); about 150 µs of merges between the two children; about 520 µs of merges, resets and measurement-based uncomputation after them. |
| Lookup: leaves' family merge, cat-checked rounds | 0.68 + 0.05 + 0.24 s | 32.5 ms for all leaf writes | Each leaf's fan-out merge measures its (W + 1)-weight product check through a cat state in each of its 27 rounds, 38.9 µs per round. 24.6 µs of that is the cat's 12 doubling layers, each charged the widest layer's period (the VM rule in §4.6c, with a sound VM fallback deferred by formalrv-d5). 8.2 µs is the fan-out to 2,048 members. |
| Lookup: member extraction | 0.57 s | (in the 32.5 ms) | 27 rounds × (7 ns × 2,047 members + 1,175 ns). The 7 ns pitch is the routing bandwidth under the VM's ceil(S/P)·peak charge: 168 overlapping member rounds × 14,570 qubits/µs ≤ 2.83 M. |
| Lookup: leaf fixed part and decode input | 0.40 + 0.08 s | (in the 32.5 ms) | merge preparation, the 27-round decodes' input transfer at the decoder bandwidth, frames |
| Addition: MAJ and UMA chains | 0.22 + 0.54 s | 21.4 ms | A 102.5 µs MAJ pitch (166 µs before `late-items`) and a 257 µs UMA pitch per carry step. Each step requests its AutoCCZ state when it starts and waits 135 µs for it. `late-items` hides that wait in the MAJ step but not in the UMA step. The rest is merges on the carry path. The paper's reaction-limited adder leaves only the classical reaction on that path. |
| Unlookup grid | 0.19 s | about 1 ms | 1,024 cells at 190 µs each |
| Window copy (`geCopyFoldedWindow`) | 2.2 ms per call | 0.03 ms | pipelined since the quotient reasoning (§4.6c); it was about 1.0 s per lookup addition |
| Everything else | about 0.1 s | | phase-up, cat layers of the unlookup, readouts |

Every term of the listing's span falls into one of these rows. 100% of the runtime is attributed:
- to the paper: at most 1.4×, the double-access lookup;
- to our machine model: the 1.175 µs round, owner-approved;
- to our schedule: the rest, about 74× above our model's lower bound, itemized above.

Each schedule item has a named mechanism, and each is shown to be ours by the lower bound. R2 runs the
same construction at a 49 µs adder pitch with prefetched magic and merged rounds, but only as a
comparison, since it leaves two-qubit gates unrouted.

## What is left open (all ours), and why

| Item | Share | Status |
|---|---|---|
| Magic state requested when a step starts | 135 µs of each UMA step and each lookup step | **Partly closed.** `late-items` hides it in the MAJ step (pitch 166 → 102.5 µs, 24.74 → 23.94 d). **Admitted** elsewhere: requesting the state a step ahead would move a `request_magic` out of its gadget, which the encapsulation rule forbids without new syntax. |
| Recursion step outside the leaves | 23% | **Admitted.** It needs the recursion scheduled as a parallel structure without unrolling, a redesign of the exact recursion span. |
| Cat layers at the widest layer's period | 16% | **Admitted.** It needs the VM's trip-by-trip fallback (formalrv-d5: sound, VM frozen). |
| Member extraction at the routing bound | 14% | **Admitted.** It is the VM's ceil(S/P) × peak charge on the machine's routing bandwidth. |
| Separate product and extraction rounds of a merge | inside every merge | **Admitted.** Merged rounds are a new round template that C2 must certify, not a scheduling pass. |

## History

| Date | Bound | Main changes |
|---|---|---|
| 2026-09-29 morning | 2.25 × 10¹⁷ ns | first staged listing |
| 2026-09-29 evening | 127.3 d | route-rounds, trip-clocks, peel-first, AutoCCZ, 100 ns routes, layered rounds |
| 2026-09-30 | 24.74 d | `pack-loops`, carried preconditions, exact recursion span, quotient reasoning, VM-conformance rules |
| 2026-09-30 evening | 23.94 d | `late-items` |

The passes are described in `docs/design/QEC_TO_SYS_PASSES.md` §4.6a–§4.6c.

## Completeness

- **Attribution: 100%.** Every term of the headline listing's span is classified above: the paper's
  side (double-access lookup), our model (the routed round) and our schedule (itemized).
- **Certification.** C2 certified every GE2021 template: 1,456 helper checks and 115 merges,
  0 unverified. C4 checks 67 units and C6 1,097 scheduled segments. Side conditions reported:
  distinct family members, and distinct blocks in extraction bands.
- **VM: not admitted** (see Result). Both remaining refusals come from VM abstractions.
- **Corpus:** 52 of 66 programs pass both VMs, 64 of 66 the OCaml VM, unchanged.

## Reproducing

Inputs, in [`../Inputs/RuntimeGap`](../Inputs/RuntimeGap):
- `paper_route100.machine` is the paper system machine of the R2 GE2021 runs, with its factory
  contracts including `factory_autoccz`, and `route_latency_ns: 100`. `paper_route1000.machine` is
  the same machine with 1,000 ns routes.
- `gadgets.sysspec` has one contract per gadget at the machine's capacities, with qubits and runtime
  unbounded (written by [`make_staged_inputs.py`](../Tools/make_staged_inputs.py)).
- `execution.inputs` is the A.2 paper point (RSA-2048).

Source. The one-zone, parity-unlookup `.qppm` is formalrv-3c's GE2021 source switch, which is staged
and not yet installed. Until it lands it is at `compiler/_scratch/onezone_parity/out/60_GE2021.qppm`.

Steps (binaries from `compiler/_build/default/bin`):
1. `.qec`: `prepare_qec SOURCE --code surface --distance 27 --requires --opt synth-rotations
   --opt grid-layers --opt fuse-cx --opt fuse-cz --opt fuse-fanout --opt fuse-ccz --opt fuse-toffoli
   --opt dead-port-read --opt fuse-cx-pair --opt reset-read --opt fuse-hcxh --opt pipeline-carry
   --opt autoccz`.
2. Listing: `qec_sys_staged QEC --machine paper_route100.machine --system-spec gadgets.sysspec
   -o OUT --maintenance background --opt pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,peel-first,actual-services,layered-rounds,pack-loops,late-items`.
   It takes 10–20 minutes. Without `,late-items` the figure is 24.74 d. Add `,recursion-share` for the
   VM-conformant variant (26.74 d without `late-items`).
3. Program bound: `python ../Tools/sysprog_span.py OUT execution.inputs`. For a callee's terms, use
   [`sysprog_span_terms.py`](../Tools/sysprog_span_terms.py) `OUT execution.inputs GADGET`.
4. VM: `resource_vm.exe OUT --json --validate-resources --inputs execution.inputs` with
   `FORMALRV_VM_ACTUAL_SERVICES=1 FORMALRV_VM_STRUCTURE_LIMIT=4000000000`.

R2 (comparison only). The recipe is formalrv-d5's one-zone compile script
(`compiler/_scratch/onezone_parity/grid/compile.py`) with `FORMALRV_STREAM_DECODE` removed. Evaluate
its terms with [`r2_span_terms.py`](../Tools/r2_span_terms.py) `LISTING execution.inputs GADGET`.
