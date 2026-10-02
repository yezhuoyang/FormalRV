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
system call, and C6 every segment. The corpus stands at 65 of 66 programs passing both VMs
(2026-10-01). The one left is refused by the OCaml VM's footprint hull, not by the compiler.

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

## How the gap divides

Per lookup addition the gap is 4.08 s ÷ 37 ms ≈ 110×. It factors as follows.

| Factor | Size | Whose |
|---|---|---|
| The paper asserts timings whose schedule it never constructs (below) | about 88× | **the paper** |
| Our checker charges every cat-state layer the widest layer's period (the VM's `every_as_step` rule, design doc §4.6c). That costs 0.62 s per lookup addition; with the layers clocked it would be 0.06 s | about 1.18× | ours: the VM's conservative accounting (a sound fallback exists and is deferred) |
| Our machine model's round is 1,175 ns, because every two-qubit gate is routed (owner decision); the paper's cycle is 1 µs | about 1.06× | ours: a modelling choice |

**Why the 88× is the paper's.** An audit compiles what the paper specifies and charges every
operation; it does not owe the paper an optimal schedule. The paper's 37 ms (lines 870–875) rests on
timings it states but does not construct:
- **Lookup at d/2 cycles per entry** (line 870). It depends on "double-access hallways" (layout prose,
  lines 782–788), with no circuit for two concurrent merges on one output row. It also gives no
  schedule for the unary-iteration nodes (the ANDs and their uncomputation), which it charges nothing.
  In the paper's operations, each of the 1,024 leaves writes the 2,048-bit output through a multi-target
  merge whose product check spans every target.
- **Reaction-limited addition** (line 873). It cites the AutoCCZ layouts of Gidney–Fowler 2019, in
  which the CCZ states are ready in advance and the surgery stays off the carry path. No schedule of
  this adder's merges, magic-state supply and routing is given.
- **"Quickly uncomputed"** (line 794): the lookup's measurement-based uncomputation has no schedule.
- **No routing, decoder or classical-bandwidth accounting.** Our machine fills these in with explicit
  parameters, and the member extraction of each leaf is bound by routing bandwidth.

Compiled with a verified scheduler, under every resource the machine declares, those operations take
4.08 s per lookup addition. The paper's 37 ms is therefore unsubstantiated, not refuted. Our model's
lower bound of about 55 ms shows that nothing physical forbids a much faster schedule. Exhibiting
that schedule is the authors' burden. Of the 88×:
- at most 1.4× is the double-access lookup itself (our lower bound with hallways is 39 ms, without
  them 55 ms);
- the rest is scheduling the paper describes in prose only.

**Where the 88× sits in the compiled program** (exact span terms, `sysprog_span_terms.py`, per lookup
addition):

| Component | Compiled | Lower bound | What the compiled schedule must do that the paper does not schedule |
|---|---|---|---|
| Lookup: 1,023 unary-iteration steps | 0.98 s | 0 | Each step's AND waits 135 µs for its AutoCCZ state, then about 150 µs of injection surgery and decoding. About 670 µs of merges and uncomputation follow around the two children. The paper charges the nodes nothing. |
| Lookup: leaves' fan-out merges | 0.68 + 0.05 + 0.24 s | 32.5 ms for all leaf writes | A (W + 1)-weight product check per round through a cat state. Of each 38.9 µs round, 24.6 µs is the cat's layers (0.62 s of this row is our checker's factor above) and 8.2 µs the fan-out to 2,048 targets. |
| Lookup: member extraction | 0.57 s | (in the 32.5 ms) | The 2,048 targets' rounds at a 7 ns pitch, bound by the machine's routing bandwidth (168 concurrent rounds × 14,570 qubits/µs ≤ 2.83 M) |
| Lookup: leaf fixed part and decode input | 0.40 + 0.08 s | (in the 32.5 ms) | merge preparation, the decodes' input transfer at the decoder bandwidth, frames |
| Addition: MAJ and UMA chains | 0.22 + 0.54 s | 21.4 ms | Per carry step, a 102.5 µs MAJ pitch and a 257 µs UMA pitch: each step's AutoCCZ state arrives 135 µs after it starts, and merges sit on the carry path |
| Unlookup grid | 0.19 s | about 1 ms | 1,024 cells at 190 µs |
| Everything else | about 0.1 s | | phase-up, the window copy, readouts |

## Improvements a better compiler could still make (not obligations)

These would narrow the paper's 88×, but none of them is owed by the audit. They are general passes
that are not yet written. Each is too large for this round:
- **Magic state a step ahead.** `late-items` already hides the wait in the MAJ step (166 → 102.5 µs).
  Elsewhere the request would have to move out of its gadget, which the encapsulation rule allows only
  with new explicit syntax.
- **A recursion step overlapping its children.** This needs the recursion scheduled as a parallel
  structure without unrolling.
- **Merged rounds.** This needs a new round template that C2 certifies.

Ours to fix: the checker's cat-layer charge, through the VM fallback that formalrv-d5 judged sound,
with the VM currently frozen.

## History

| Date | Bound | Main changes |
|---|---|---|
| 2026-09-29 morning | 2.25 × 10¹⁷ ns | first staged listing |
| 2026-09-29 evening | 127.3 d | route-rounds, trip-clocks, peel-first, AutoCCZ, 100 ns routes, layered rounds |
| 2026-09-30 | 24.74 d | `pack-loops`, carried preconditions, exact recursion span, quotient reasoning, VM-conformance rules |
| 2026-09-30 evening | 23.94 d | `late-items` |

The passes are described in `docs/design/QEC_TO_SYS_PASSES.md` §4.6a–§4.6c.

## Completeness

- **Attribution: 100%.** Every term of the headline listing's span is classified above:
  - the paper's schedule, which it asserts but does not construct (about 88×);
  - our checker's cat-layer charge (1.18×);
  - our routed round (1.06×).
- **Certification.** C2 certified every GE2021 template: 1,456 helper checks and 115 merges,
  0 unverified. C4 checks 67 units and C6 1,097 scheduled segments. Side conditions reported:
  distinct family members, and distinct blocks in extraction bands.
- **VM: not admitted** (see Result). Both remaining refusals come from VM abstractions.
- **Corpus (2026-10-01): 65 of 66 programs pass both VMs.** Every failure was traced to its cause
  (`docs/design/QEC_TO_SYS_PASSES.md` §4.6e):
  - Ours, fixed. Idle blocks were not maintained (6 cases); `--maintenance explicit` now emits R2's
    rule with R2's decode-job sizes. `cPrepMasked`'s rounds ignored its authored
    `private_qubits: 629`. `GE2021Preparation`'s decodes could not overlap its rounds; the new pass
    `yield-decodes` fixes that, giving 9,746,040 ns against the 9,813,580 budget.
  - The checker's limit. The Python VM's 1 M-operation limit stopped `GE2021Readout` and
    `cPrepMasked`. With the limit raised, they pass.
  - Fixture claims, corrected by their lane with the owner's approval. Five preparation fixtures'
    `runtime_min` counted R2's encoder (ten two-qubit routes). A correct listing with fewer routes
    beat it. The floors are now a property of the program.
  - Not the compiler's: `cPrepConst`. The OCaml VM bounds the strided frame sites by their hull,
    2,161 qubits against the gadget's 81. R2's listing is refused identically, and the Python VM
    passes both. The OCaml VM is frozen.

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
