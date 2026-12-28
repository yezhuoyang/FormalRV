# GE2021: gaps against the paper, and how they move with the machine

Gidney and Ekerå, "How to factor 2048 bit RSA integers in 8 hours using 20 million noisy qubits"
(arXiv 1905.09749; source in `Library/1905.09749/source`). Written 2026-10-02 for the project owner's
review, updated 2026-10-04, and rewritten on 2026-10-07 for two changes: the baseline machine is now the
resource figures behind the paper's title estimate (section 3), and the listing is compiled with generated
per-gadget contracts and checked by the independent VM in its strict default mode (section 2). Figures of
earlier listings appear only as comparisons and are labelled as such. It builds on
[the runtime attribution](RUNTIME_GAP_ATTRIBUTION_2026_09_29.md) and
[the faithfulness ledger](FAITHFULNESS_LEDGER.md), and corrects them in places (section 8).

**Scope.** This report is about time and machine resources, and about logical error as the project accounts
for it at the `.qppm` layer: the printed noise term L, a located sum of stated rates times counted locations
(section 4.3). Out of scope: choosing the code distance or a factory variant by an error argument (d = 27 is an
input of the paper's design, not ours to choose), modelling the factory's internals or its error, and
fault-tolerance obligations in the compiler or the VM. No runtime figure here depends on an error rate.

Citations: `tex:N` is `main.tex` line N; `py:N` is `anc/estimate_costs.py` line N; `G:name` is gadget `name`
of the listing (its file `name.sysprog` in the stage folder, its spec `name.spec.sysprog`). "The audit rule" is
the project's rule: follow the authors' construction, charge every operation; an omission is the paper's gap,
a modelling choice of ours is ours.

**Labels.** Every compiled figure is either *VM-admitted (strict mode)*: the independent resource VM walked
the whole listing in its default mode with `--require-specs` and returned `RESOURCE_VALIDATED`; or
*compiler-checked*: accepted by the compiler's own checks only, to be read as evidence, not as a verified
result. A figure without a label below takes the label of its row or of the baseline (compiler-checked).

## 1. Summary

> **Verification status (read first).**
>
> - **The judge is the independent resource VM** (`ftq_vm/ocaml/resource_vm.ml`), run in its strict default
>   mode: `--require-specs --machine paper_title.machine`. Every called gadget must carry a complete constant
>   contract; the VM measures every printed contract against its gadget's body and charges each caller the
>   printed contract, not a measured service; it checks the maintenance contract against its round body. The
>   stored verdicts are run without `--exact-footprints`: with it, a walk of the paper-size listing ran over
>   7.5 hours and 18 GB without a verdict. Without it, the per-instance qubits check sums the borrowed sites of
>   a summarised call, which is sound and may over-count.
> - **The baseline listing's VM verdict is pending.** The walk in strict mode (`--require-specs`, without `--exact-footprints`) had not returned when this report was filled; until it does, every figure of the baseline is compiler-checked only.
> - **Sweep points.** 0 of the 48 points (the baseline included) are VM-admitted in strict mode, 0 refused by the VM, 25 compiled and not walked by the VM yet (compiler-checked only), 23 refused by the compiler, 0 not compiled yet. The VM walks the points one at a time, in strict mode; a point without a
>   verdict is compiler-checked only.
> - **Seven soundness defects of the VM were found during this audit.** The VM was the judge throughout, so
>   each was a possible false admission; none under-counted a reported figure on GE2021.
>
>   | # | Defect | State |
>   |---|---|---|
>   | 1 | A call in a loop whose argument is not affine in the loop index was summarised with one symbol, so a conflict between trips could be missed | fixed (9351f04a) |
>   | 2 | Two allocations in one loop body whose addresses advance at different strides were never compared across trips | fixed (9351f04a) |
>   | 3 | Reuse of a gadget's summary by address translation could move or drop a site the gadget addresses at a fixed position | fixed (14fe0459) |
>   | 4 | Record readiness across trips (forms R1 and R2): a trip reading a record a later trip writes was not checked for its decode | fixed (a10cb1c0) |
>   | 5 | (A) A record read that the trip's own write covers was never compared with other trips' writes and decodes | fix accepted, in the VM owner's gate |
>   | 6 | (B) The arms of a `case` statement had their times counted from the wrong origin, so a use inside an arm landed late | fixed (067ead42) |
>   | 7 | (R3) A call writes a bit and reads it back while another statement rewrites it in between | **open** |
>
>   All but R3 are fixed or have an accepted fix in the VM owner's gate. The listing installed at the time
>   (16.30 d, 2026-10-04, section-2 machine) was re-validated after each fix that was installed, with every
>   figure identical, so its admission rested on none of them. Design records:
>   `docs/design/VM_CROSS_TRIP_IDENTITY_SOUNDNESS.md`.
> - **What the VM checks.** Physical register bounds, allocation and release identities, exclusive qubit use,
>   every machine capacity with the background maintenance reserved, every printed contract against its body,
>   and the readiness of classical records (defects 4 to 7 above). It does not check quantum semantics. **It
>   has no independent route check yet**: that every two-qubit gate between patches has a route before it is
>   checked by the compiler (C4, L1) only. A route check for the VM is accepted and in the VM owner's gate.
> - **The previous listing** (16.30 d on the section-2 machine) was VM-admitted in measured-services mode only
>   (`FORMALRV_VM_ACTUAL_SERVICES=1`, VM 1679a493 and its fixes); in default mode the VM refused it at an
>   authored contract envelope. That mode is no longer used for stored verdicts. Records:
>   [`VM_ADMISSION_RESULTS_2026_10_05.md`](VM_ADMISSION_RESULTS_2026_10_05.md),
>   [`VM_ADMISSION_CHECK_2026_10_05.md`](VM_ADMISSION_CHECK_2026_10_05.md), `docs/design/VM_GE2021_REFINEMENTS.md`.
> - **Not covered.** No Lean theorem covers the listing's timing.
>
> The findings that do not depend on our schedule stand on their own: the paper's unstated system
> requirements (section 6.4), the sound runtime floor on the paper's design (section 6.5), the idle-admission
> verdicts (section 6.2, a static calculation independent of the scheduler), and the logical counts and Lean
> proofs of the `.prog` and `.qppm` stages.

1. **The compiled program takes 13.62 d per run on the paper's title machine; the paper's own model
   gives 5.05 hours per run** (compiler-checked). The ratio is 65. The title's "8 hours" is 5.05 h
   divided by the paper's own 69% success chance (7.3 h), rounded up; that factor is the paper's. Ours is the
   `.qppm`-layer bound of section 4.3 (E3, E7). The previous listing took 16.30 days on the paper's section-2 example machine (23.94 days
   before the scheduler passes of section 6.8). On that machine today's compiler gives 13.60 d
   (section 6.2), which separates the compiler's changes from the change of machine.
2. **The gap is in time, not in gate counts.** Our program has 2.715 × 10⁹ Toffolis against the paper's
   2.698 × 10⁹ (ratio 1.006) and the same parameters (windows 5/5, runway spacing 1,024, padding 38,
   n_e = 3,029).
3. **The paper's time model has two machine inputs and three terms.** One lookup addition costs 2,123
   reaction times plus 1,087 half-distance cycles (`py:306-310`). The script has no term for routing,
   Clifford gates, row moves, decoder throughput, the lookup's fan-out onto the output register, the QFT
   rotations or preparation. Routing and factories are charged as board area only. The unary-iteration
   nodes are timed at d/2 cycles each.
4. **One lookup addition takes 2.285 s compiled, against 35.9 ms in the paper** (section 5; 2.742 s on the
   previous listing, 4.044 s before the scheduler passes):

   | Part of the 2.285 s | Size | Whose |
   |---|---|---|
   | Hand-assembled floor for the paper's program on our machine model | 0.052 s (1.45 × the paper) | the paper's double-speed lookup, which has no circuit; our 1,075 ns round |
   | The magic state requested inside its step (T16), measured at a 13.5 µs latency | 0.260 s | ours |
   | Serial frame updates in the leaves (T20) | 0.168 s | ours |
   | Worst-case slots (T18) | about 0.05 s on the previous listing, not re-measured | ours |
   | The leaves' decode input at our decoder bandwidth | 0.078 s | our modelling choice; the paper gives no decoder bandwidth |
   | Remainder: surgery, decoding and uncomputation in the unary-iteration nodes, the leaves' fixed parts and member extraction, the adder chains beyond the floor, the unlookup | 1.68 s (32 × the floor) | open: the paper gives no schedule for these; our compiler has an admitted limitation in the same place (section 5) |

   Routing bandwidth × 10 changes a lookup addition only from 2.285 s to 2.281 s, so on this listing the leaves' member extraction is not bound by routing bandwidth and no modelling term is split out of the remainder (the previous listing's 0.396 s was).
   The paper's 36 ms is unsubstantiated, and it is also not refuted: the open remainder is
   47 times the paper's figure.
5. **The gap moves strongly with the machine** (section 6; the baseline and 47 machine points, each
   a full recompile with the installed options, compiler-checked unless the table says otherwise). The paper's
   runtime responds only to cycle time and reaction time. The compiled runtime responds to numbers the paper
   never states.
   - Reaction time 1 → 10 → 100 µs: the paper (at our round) goes 2.52 h →
     5.20 h → 32.05 h, the compiled program 12.58 d → 13.62 d → refused
     (keeping the idle data decoded at 100 µs needs 94,930 decoders against 12,276). The gap is
     120 at 1 µs and 63 at 10 µs.
   - Route latency 10 → 100 → 1,000 ns: compiled 14.45 d → 13.62 d → 20.07 d.
     The 10 ns point is slower than 100 ns because of a coarse routing charge in the compiler, not because of
     the machine (section 6.2, route latency).
   - Magic-state latency 13.5 → 135 → 270 µs: compiled 12.04 d → 13.62 d →
     16.27 d; the paper does not move.
   - Routing bandwidth × 10 → × 1 → × 0.1: compiled 13.59 d → 13.62 d →
     15.02 d; the paper does not move.
   - Frame-update time 10 → 40 → 400 ns: compiled 12.87 d → 13.62 d → 22.61 d;
     the paper has no such term.
   - Cycle time (all primitive times × 2): compiled +42.9%, the paper at our round
     +42.6%.
   - One factory instead of 28: +51.2%.
   - 18 of the 47 points cannot keep the program's idle data alive at the listing's round
     (section 6.2), and 2 more fail only the whole-run maintenance reservation. The
     compiler now reserves the maintenance before it schedules, so it refuses a machine below the
     reservation; a point that compiles but fails the idle check is labelled "active schedule only".
   - The paper's section-2 example machine gives 13.60 d.
   - The best machine tried, `optimistic`, gives 8.50 d, 40 times the paper's 5.05 h.
6. **At 13.62 d, the paper's own error law gives 10.6 expected logical failures per run**
   (1.09 × 10¹² rounds of 1,075 ns on the script's 9,728 non-factory cells), against 0.18 at the paper's
   5.05 h (E1). That states what the paper's law implies at our duration; it is not a recommendation of another
   distance. **It is a gap in its own right: the number of runs.** Read as independent failures (the
   independence the paper's script assumes), a run succeeds with probability about 1.99 × 10⁻⁵, so the expected
   number of runs to factor is about 50,224, against the paper's 1.45 (5.05 h to its title's 8 h), and the
   expected total time about 1,873 years (E10). The paper's script itself treats an expected count
   above 1 as certain failure. The paper's time model hides this because its runtime, and so its error, is ours
   divided by about 63. **This coupling is what our model adds:** the paper estimates time and
   success separately, so a slower schedule looks like a constant factor; in our chain the same compiled schedule
   fixes both the runtime (VM) and the located error counts of the `.qppm`-layer term (E7), so every extra hour
   is also charged as extra error, and the system limits of section 6 act on the number of runs as well as on
   the time of one. Our own `.qppm`-layer bound at the baseline: L is at least 10.5 at the paper's rates, so
   it is **vacuous at the paper's rates**: L ≥ 1, so the bound `Pr ≥ q − E − L` certifies nothing (E7).
7. **Our own figure has open points** (section 7): the baseline's VM verdict (pending), the sweep
   points the VM has not walked, the VM's missing route check, the open R3 defect, the verdicts' mode without
   exact footprints, and the absence of a Lean theorem for the timing.

## 2. What was installed

| Item | Value |
|---|---|
| Stage folder | `FormalRV/Audit/GidneyEkera2021/GE2021.sysprog/` (`docs/design/PROGRAM_STAGE_FOLDERS.md`): the header, the machine member (the machine input byte for byte), for each gadget its body `<gadget>.sysprog` and its printed contract `<gadget>.spec.sysprog`, `main.sysprog` with its spec, and the build list `sources`. *[to settle before publication: confirm the folder's member list after the install]* |
| Source of the text | the compile of section 9 (scratch copy `compiler/_scratch/ge2021-gaps-20261002/g3/out.sysprog`): 35,068 lines, 7,068,549 bytes, md5 `8eaae05b19afc2fff7fe1a6253ee19e2`, 66 gadgets |
| Inputs | the installed `GE2021.qec` (md5 `66d44d9c50be69cc642c9e1d16c0901e`), `Inputs/RuntimeGap/paper_title.machine` (md5 `74ad0daf8d61e82952a965770563eca9`), `Inputs/RuntimeGap/execution.inputs`. No `--system-spec`: under `derive-contracts` every contract is derived, none is authored |
| Compiler | built from a `git archive` of HEAD e9cea870 (2026-10-07), so no uncommitted file enters it; copied with a large stack by `scripts/regenerate_paper_listings.py`'s `big_stack_copy` |
| Options | 23: the 16 of the previous listing (14 plus `adaptive-pitch`, `independent-trips`) and `presence-split`, `dyadic-clocks`, `min-arms`, `reserve-maintenance`, `derive-decoders`, `local-rounds`, `derive-contracts` |
| Program bound | 1,176,611,991,197,645 ns = 326.8 h = 13.62 d: the listing's declared span evaluated at `execution.inputs` (compiler-checked) |
| Printed contracts | 62 gadgets carry a derived contract; no contract is printed for the gadgets the compiler finds unreachable at the point (`cuccaroMAJ`, `cuccaroUMA`, `holdCtrl`, `mulInPlaceConst`), and the VM refuses a contract it never checked. The program's contract declares 15,657,397 qubits |
| Side condition printed for `independent-trips` | `G:gRunwayAdd`: the trips of the loop over `p` (calls `relocAdder`) touch disjoint cells at every distance, proved by P6; up to 5 at once (6 on the previous listing) |
| Listing replaced | the 16.30 d listing of 2026-10-04 on the section-2 machine (md5 `c43296e03654c3ca258dd9f90ab0aada`), compiled with 16 options and authored contracts (`gadgets.sysspec`) |
| `#` comments in the listing | none |
| `scripts/check_audit_layout.py` | *[to settle before publication: run after the install]* |

**What the seven options added since the previous listing do.**
- `derive-contracts`: the compiler derives every reachable gadget's contract at the parameter point, bottom-up
  from its own schedule: qubits, runtime, a service window and six service peaks, each a bound over all
  called instances. Each is printed beside its gadget (`<gadget>.spec.sysprog`); the machine is a separate
  input file printed as the listing's machine member. Design: `docs/design/SYSPROG_GENERATED_CONTRACTS.md`.
- `local-rounds`: a syndrome round inside one planar patch carries no route; only two-qubit gates between
  patches are routed (owner decision of 2026-10-04). The round is 1,075 ns instead of 1,175 ns.
- `reserve-maintenance` and `derive-decoders`: the background maintenance of the data blocks is a printed
  contract (`spec maintenance`, naming its round body `surfaceRound`), its decoder count and decode batch are
  derived from the machine's decode rule and `decoder_window_rounds`, and its load is deducted from every
  capacity before the program is scheduled. A machine below the reservation is refused at compile time.
  Interface: `docs/design/SYSPROG_GENERATED_CONTRACTS.md`, "The maintenance contract".
- `presence-split`, `dyadic-clocks`, `min-arms`: precision passes that stop charging work that never runs (a
  loop cut at a presence breakpoint; a telescoping step for a trip span that halves per trip; a minimum
  charged as its smaller arm). Design: `docs/design/QEC_TO_SYS_PASSES.md`.

**How the listing is checked.** The compiler checks its own schedule (below). The VM then walks the listing in
strict mode: it measures every printed contract against its body and charges callers the printed contract, so
an admitted listing has every printed contract confirmed by a second implementation. Where the VM summarises a
call over a region of arguments, its per-instance qubits check is described in
`docs/design/VM_PER_INSTANCE_FOOTPRINTS.md`; the stored verdicts do not use its exact mode (section 7, U11).

Checks printed by the compiler:

- C1 contracts: 62 gadgets with a derived spec; unreached (no spec): cuccaroMAJ, cuccaroUMA, holdCtrl, mulInPlaceConst
- C2 templates: 1456 helper checks and 115 merges (120 aliasing cases) match the declared code `Surface`
- C4 system calls: 67 units satisfy the route/request/release judgement
- C5 allocation: 3186 separations of ancilla allocations proved, 20 not proved
- C6 capacity: 1127 scheduled segments within every machine service and the live-ancilla budget
- C6 qubits: at the parameter point the data register (ctrl + 1)*729 is 6920397 and the measure qubits of its maintained blocks 6910904 of the machine's 19248768 qubits (the live ancillas on top are the VM's peak)
- C6 trips: 298049 conflicting trip pairs proved in order, 19 loops not compared, 0 not proved, 2224 overlapping loops unverified
- C6 spans: 34012 ends proved within their unit's declared span, 0 scopes not compared, 0 not proved
- L1 listing routes: 8111 two-qubit gates outside the compiler helpers have a completed route over both operands in their scope; round-helper gates within their own patch need none when its code is one planar patch (local-rounds)
- L3 record discipline: 706 decode bands tiled exactly by writes; the decode starts after its writes: 5474 proved, 0 open; 0 decode bands not tiled, 0 syndrome writes not decoded, 0 units leave records to their callers

The program's services at the printed contracts, with the background maintenance, against the machine (the
compiler's root check; an upper bound, each callee over its whole window; the VM decides):

| Service | Program + maintenance (printed contracts) | Capacity | Share | Of which maintenance |
|---|---|---|---|---|
| gates | 8,346,624 | 8,936,928 | 93.4% | 6,683,072 |
| factories | 8 | 28 | 28.6% | 0 |
| decoders | 11,857 | 12,276 | 96.6% | 9,493 |
| classical bandwidth | 17,873,704 | 17,873,856 | 99.999% | 13,821,808 |
| routing bandwidth | 1,858,950 | 1,862,784 | 99.8% | 0 |
| ancilla bandwidth | 34,524,672 | 35,747,712 | 96.6% | 27,643,616 |

**The stages chain.** formalrv-45 regenerated the installed `GE2021.qec` with the recipe of section 9
(f5e28e89, approved by the owner). The installed listing is compiled from that `.qec`, so
`GE2021.qppm` → `GE2021.qec` → `GE2021.sysprog` reproduces from the audit folder.

## 3. Which paper number to compare against, and the machine

The paper carries two estimates and says so (`tex:929-932`, "we have been sloppily rounding quantities up").

| Quantity | Section-2 walk-through | Script (behind the title and the section-3 table) |
|---|---|---|
| Code distance | 27 | 27 |
| Board | 226 × 63 tiles, about 23 M qubits (`tex:911`, `tex:927`) | 198 × 62 tiles, 19,248,768 qubits, printed as 20 M |
| One lookup addition | 37 ms (`tex:875`) | 35.90 ms = 21.23 addition + 13.81 lookup + 0.86 unlookup |
| One run | "approximately 7 hours" (`tex:888`) | 5.046 h (505,965 lookup additions) |
| Retry risk | 27% topological (`tex:913`) | 31.0% = 17.7% topological, 14.7% magic states (the paper's figure for the service), 0.77% approximation, 1% post-processing |
| Expected time with retries | "roughly 1.4 times" (`tex:917`), so about 10 h | 7.31 h (the table prints 0.31 days; the title rounds to 8 hours) |

This report compares per run, against the script's **5.05 h** and **35.9 ms**: our bound is per run, and the
script is what the paper's table reports. Against the section-2 walk-through's 7 h the ratio is
47. Earlier reports of ours used 5.2 h, 7 h, 8 h and 37 ms in different places.

**The baseline machine** (owner decision of 2026-10-07) is the resource figures behind the title estimate,
`Inputs/RuntimeGap/paper_title.machine`:

| Field | Value | Where it comes from |
|---|---|---|
| Qubits | 19,248,768 | 198 × 62 = 12,276 tiles of 1,568 qubits (`py:227-262`) |
| Decoders | 12,276 | one per tile |
| Gates in flight | 8,936,928 | every tile's syndrome round at once: 728 per tile |
| Classical bandwidth | 17,873,856 bits/µs | 1,456 per tile, as the VM charges readouts |
| Ancilla bandwidth | 35,747,712 qubits/µs | 2,912 per tile |
| Routing bandwidth | 1,862,784 qubits/µs | the script's 6 routing rows × 198 tiles × 1,568 qubits, per µs (`py:251`) |
| Route latency | 100 ns | ours |
| Primitive times | 1q 25, 2q 50, measure 550, reset 250 ns | our split of the paper's 1 µs cycle |
| Decoder latency (reaction) | 10,000 ns | the paper's 10 µs reaction time (`py:71`) |
| Decoder bandwidth | 728 bits/µs | ours |
| Decoder window | 10 rounds | owner decision of 2026-10-06 |
| Frame update | 40 ns | ours |
| Factories | 28 | the script's factory count |
| Magic-state latency | 135,000 ns | the paper's CCZ time |

**The magic-state factory is a system service.** A program asks for a state with `request_magic`; the service
holds a resource contract for the request's latency. The contracts are the paper's stated resource figures for
the service, with the T service ours (it reuses the CCZ footprint):

| Service request | Workspace qubits | Output qubits | Latency | Gates in flight | Decoders | Classical bits/µs | Routing qubits/µs | Section-2 machine: workspace |
|---|---|---|---|---|---|---|---|---|
| CCZ state | 142,688 | 2,187 | 135,000 ns | 66,248 | 91 | 132,496 | 2,187 | 188,160 |
| AutoCCZ state | 203,840 | 6,561 | 135,000 ns | 94,640 | 130 | 189,280 | 6,561 | 258,720 |
| T state (ours: the CCZ footprint) | 142,688 | 729 | 135,000 ns | 66,248 | 91 | 132,496 | 729 | 188,160 |

The previous baseline, `Inputs/RuntimeGap/paper_route100.machine` (the section-2 board: 226 × 63 × 1,568 =
22,325,184 qubits, a CCZ workspace of 188,160 qubits), is now one sensitivity point, "the paper's
section-2 example machine" (section 6.2).

## 4. Gap map

Classes: **P** the paper asserts or omits; **M** our modelling choice (a machine number or rule of ours);
**C** our compiler or checker; **S** our source program; **O** open. Sizes are of this listing at the
baseline unless marked "previous listing" (16.30 d, 2026-10-04, section-2 machine).

### 4.1 Time

| # | Gap | Class | Size | Evidence |
|---|---|---|---|---|
| T1 | Lookup at d/2 cycles per table entry through "double-access hallways": a to-scale figure and a citation, no circuit for two concurrent merges on one output row | P | 13.8 of the paper's 35.9 ms; our floor is 0.052 s without the doubling and 37.1 ms with it | `tex:785-787`, `tex:870`; `py:308-309` |
| T2 | Unary-iteration nodes: 1,023 AND computations (each a magic state) and 1,023 uncomputations per lookup. The paper times each node at 13.5 µs with no reaction term | P for the missing schedule; C for most of the size (T16, T17) | compiled 920.8 µs per node, 0.942 s per lookup addition, 41% of it (previous listing: 953 µs, 0.975 s) | `tex:594`; `py:292`, `py:309`; `G:unaryQROMSegCoh` |
| T3 | Lookup leaves: each of 1,024 entries writes up to 2,048 output bits through one multi-target merge. The paper has no time term for it | P for the missing term; M for our cat-state product measurement; C for T15 (fixed) | compiled 665.7 µs per leaf, 0.682 s per lookup addition (previous listing 1.063 ms and 1.089 s; 1.959 ms and 2.006 s before `adaptive-pitch`) | `tex:797`; `G:unaryQROMSegCoh` |
| T4 | Reaction-limited adder: one reaction time per Toffoli, Cliffords free, AutoCCZ states delivered on time. The layout is figures and a citation to another paper | P for the claim; C for the pitch (T16); T19 is fixed | paper 21.2 ms; compiled 0.379 s per lookup addition, the two pieces in parallel (MAJ pitch 105.95 µs, UMA pitch 252.2 µs); previous listing 0.384 s | `tex:782`, `tex:872-873`; `py:307`; `G:relocMajChain`, `G:relocUmaChainRev` |
| T5 | Reaction time is one constant, 10 µs; no decoder count, bandwidth or queueing | P for the missing decoder model; M for our sizes | our decode times by the decode rule at 728 bits/µs: 10 µs for small records, 37 µs for one block's 27 rounds, 64 µs for two blocks; the maintenance decoders and batch are derived from a 10-round window | `tex:75`, `tex:1817-1818`; `py:71` |
| T6 | Routing. Address qubits: undiscussed, "negligible cost". Data in the lookup and adder: charged as area (eight routing rows in the text, six in the script, hallways, factory gaps) and drawn, with no time term | P | rounds inside a patch carry no route (`local-rounds`); every two-qubit gate between patches carries a 100 ns route. Halving the routing bandwidth costs +0.007 s per lookup addition | `tex:786`, `tex:804`, `tex:1029-1031`; `py:251` |
| T7 | Row rearrangement between the lookup and addition layouts, twice per lookup addition. The text folds it into "approximately 1 millisecond" without a derivation; the script has no term | P | not compiled either: our layout is logical and moves no rows | `tex:785-790`, `tex:874`; `py:306-310` |
| T8 | Measurement-based unlookup: 64 steps at d/2 cycles (0.86 ms) | P for the missing schedule and the uncharged classical fix-up latency; S and C for the size | compiled 0.270 s per lookup addition: our 1,024-cell parity grid at 181.1 µs per cell and the power products (0.085 s); previous listing 0.291 s | `tex:595`, `tex:794`; `py:293`; `G:ge2021Unlookup`, `G:maskedPhaseParity`, `G:powerProduct` |
| T9 | Magic-state supply: 14 factories per piece give one CCZ per 9.64 µs against one consumed per 10 µs; no buffer | P | 3.6% margin | `tex:799-800`; `py:240-241` |
| T10 | QFT rotations: "we ignore this cost" | P for the omission; S for the size | compiled 4.41 h. Our source has a coherent inverse QFT with 2,553,828 controlled rotations, of which 89,940 (distance at most 30) are synthesized and timed. The paper has about 3,029 classically controlled rotations | `tex:1014`; `G:gIdealIQFT`; `gIdealIQFTRead.prog:3-5` |
| T11 | Coset and runway preparation: "negligible" | P for the omission; S for the construction | compiled 0.88 h; 17.7 M Toffolis (0.65%) | `tex:1007-1008`; `main` (two calls of `G:gePrepareRunways`) |
| T12 | Integer windows: the script uses one global ceiling for the lookup-addition count | P | 506,616 against 505,965 (+0.13%) | `py:171-172` |
| T13 | Our round is 1,075 ns, not 1,000 ns: our split of the 1 µs cycle (reset 250, one-qubit layer 25, five two-qubit layers of 50, measure 550 ns) sums to 1,075 ns. The previous listing's 1,175 ns added a 100 ns route to every round | M | 1.075 on cycle-bound terms | `spec surfaceRound` |
| T14 | Route latency (100 ns), decoder bandwidth (728 bits/µs), frame-update time (40 ns) and the split of the 1 µs cycle into primitive times are our numbers. So is the reading of the paper's board as rates: decoders, gates in flight, classical and ancilla bandwidth are per-tile figures × the 12,276 tiles; routing bandwidth is the six routing rows. The board derivation of 2026-09-26 gave a 1,000 ns route; 100 ns was chosen later | M | section 6. On this listing 30 ns (13.62 d) and 100 ns (13.62 d) tie as the fastest route points; shorter routes are slower because of the compiler's routing charge (U12) | ledger 1079-1099 |
| T15 | Compiler pitch artifacts in the leaf (previous listing): every cat layer charged 2,047 ns of stagger, a 3 ns fan-out stagger from the scheduler's 512-trip search cap, 1 ns and 5 ns staggers. **Fixed by `adaptive-pitch`** (section 6.8) | C, fixed | removed 0.917 s per lookup addition on the previous listing | `G:unaryQROMSegCoh`; e3dda447 |
| T16 | The magic state is requested inside the step that uses it. The adder chains' pitches and each node's term wait for its arrival | C (encapsulation rule) | measured: a 13.5 µs latency saves 0.260 s per lookup addition (nodes -0.124 s, adder -0.121 s, unlookup -0.015 s); a 270 µs latency adds +0.441 s. Previous listing: 0.249 s and 0.441 s | `G:spacelikeTrip_cuccaroMAJ`, `G:relocMajChain`, `G:relocUmaChainRev`; sweep |
| T17 | A recursion step cannot overlap its children | C, admitted | the design document books the whole node term to it: 41% of a lookup addition | `docs/design/QEC_TO_SYS_PASSES.md` §4.6c |
| T18 | Worst-case charging: every table bit set, every guard taken, loops at their widest trip | C, conservative | previous listing: the power products held 60 and 70 slots for 26 ANDs, about 0.05 s per lookup addition; not re-measured (`min-arms` now charges a minimum as its smaller arm) | `G:powerProduct`, `G:powerProductRelease` |
| T19 | The two runway pieces added one after the other; the paper runs them in parallel. **Fixed by `independent-trips`**: the compiler proves the pieces' cells disjoint and runs them together when they fit the machine (up to 5 at once at the baseline) | C, fixed | removed 0.381 s per lookup addition on the previous listing | `G:gRunwayAdd`; `tex:820` |
| T20 | Frame updates in a leaf are serial, 80 ns per target | C | 0.168 s per lookup addition | `G:unaryQROMSegCoh` |

### 4.2 Space

| # | Gap | Class | Size | Evidence |
|---|---|---|---|---|
| Q1 | "20 million" is 19.25 M rounded up; the section-2 board is 22.3 M. Routing rows: eight in the text, six in the script | P (disclosed) | 16% between the paper's two figures | `tex:804`, `tex:927`; `py:251` |
| Q2 | The script's board is a bounding-box formula. The text's board has to-scale figures placing registers, factories, hallways and the unary-iteration band. Exponent qubits and T factories are on neither | P | not quantified | `py:227-262`; `tex:816-860` |
| Q3 | Abstract logical qubits 3n + 0.002 n lg n = 6,189 undercounts the paper's own padding (228 pad qubits against 45) | P | 3%; does not reach the physical estimate | `tex:78` |
| Q4 | Our program holds a 3,030-wire exponent register for the whole run; the paper recycles O(lg n) exponent qubits | S | 9,493 logical qubits against 6,189 (1.53); 6,463 without the exponent register (1.04) | `main.spec.prog:62-63`; `tex:608` |
| Q5 | Peak physical qubits | C | the printed program contract declares 15,657,397 of 19,248,768 (a bound over called instances, checked by the VM in strict mode); the data register is 6,920,397 qubits and its blocks' measure qubits 6,910,904 (C6 qubits). The VM's peaks: pending | section 2; section 7, U2 |
| Q6 | Factories beside the data | none | the printed contracts use at most 8 factories at once (root check, section 2), so the factory count does not bind. All 28 declared factories fit beside the maintained data at the CCZ workspace (9,493 × 1,457 + 28 × 142,688 = 17,826,565 qubits). The calculator's declared row (19,538,821 qubits, 26 fit) gives every factory the largest requested workspace, the AutoCCZ one (203,840); that is a bound of the calculator, not a gap of the paper | static admission calculator |

### 4.3 Errors and success probability

How the project accounts for logical error. The `.qppm` artifact's noise block states the rates as hypotheses:
`measure, prepare |Y+>` with `||(N - id)(ρ)||_1 <= 2·pL·tr(ρ)`, `prepare |T>, prepare |CCZ>` with `pT`,
`idle` with `pI`, frames exact. Its program row then reads `within ||Tr_anc(.)||_1 <= E + 2·L` and
`outcomes Pr[…] ≥ q − E − L`, with **L = pL·N_L + pT·N_T + pI·N_I**: N_L and N_T are the program's counts of
logical measurements and |Y+> preparations, and of magic states (count functions in the file, checked by the
kernel), and N_I = V is the schedule's carrier-rounds (block-rounds), which the compiled schedule must bound.
This is proved in `Semantic/Compilation/PrintedSpec.lean` on `FormalRV/Descent/Passes/Noise/LocatedNoise.lean`
(composition `LocationNoise.success_close`); design `docs/design/LOGICAL_NOISE_LOCATIONS.md`. The owner decision
of 2026-10-02 names four rates (pM, pY, pT, pI); the installed noise block charges measurements and |Y+>
preparations one rate pL. At the scheduled layer V, the merge readouts M and the magic states Q are read from
the VM's location counters, and `compiler/_scratch/noise_loc/location_bound.py` evaluates
L = V·ε + M·q + Q_CCZ·μ_CCZ + Q_T·μ_T at stated rates. The rates are never taken from a paper's accounting;
the paper's rates appear below for comparison only.

| # | Gap | Class | Size | Evidence |
|---|---|---|---|---|
| E1 | The paper's error budget is tied to its runtime: topological error = non-factory cells × cycles × 10⁻¹⁵. Applied to our duration (1.09 × 10¹² rounds of 1,075 ns) on the script's 9,728 cells, the paper's own law gives **10.6 expected failures per run**. The paper's value is 0.18 (17.7%) | P's law applied to our time: O | the statement of what the paper's own law implies at our duration; no other distance is proposed (d = 27 is the paper's input) | `py:85-88`, `py:315-318` |
| E2 | The paper's d = 27 point has no slack in its own model: with the design fixed, the retry risk is 46% at a 10 µs cycle and 92% at a 100 µs reaction. The paper calls d = 27 "pushing the limits of feasibility" | P (disclosed) | its own script at its design | `tex:916`; script run (`papermodel`) |
| E3 | Post-processing success "above 99%" is cited from Ekerå and entered as an assumed 1% | P | ours: the exact part 1 − ehTail − 2⁻⁸ ≥ 0.99 is proved at a certified RSA-2048-shaped witness (numerically 0.99195). The artifact's bound is 0.99 − E − L, and the printed-spec theorem is not instantiated at RSA-2048 | `tex:490`; `py:287`; `success_bound_at_point` in `FormalRV/Audit/GidneyEkera2021/Semantic/Validation/PaperPointRequires.lean` |
| E4 | Text and script disagree on the Ekerå–Håstad instance: the text needs p + q < 2^m, the script uses m = 1,023 | P (deferred to Ekerå's appendix A.2.1) | closed on our side by the A.2 offset reduction | `tex:479`, `tex:499-501`; `py:451-454` |
| E5 | Approximation error: 2√ε in the text, 4√ε in the script; 0.1% in the text's example, 0.77% at the reported point | P | ours: 2⁻⁸ = 0.39%, proved | `tex:757`; `py:175` |
| E6 | Magic-state error. The paper's figure for the magic-state service (14.7% over its 2.698 × 10⁹ CCZ states at the reported point, about 5.43 × 10⁻¹¹ per state) is taken as given: a service's per-state error is an input of our noise term (pT, μ_CCZ), not something this report models | P (taken as given) | — | script run |
| E7 | Our printed logical-noise term L (above) at the baseline. Counts: a lower bound until the VM's location counters exist: V at least the data register's carrier-rounds, magic states from the listing's loop structure (static calculator). Carrier-rounds V: pending from the VM; at least 1.04 × 10¹⁶ from the data register alone (9,493 blocks × the run's rounds). Merge readouts M: pending. Magic states: 2,714,641,288 CCZ-type and 25,606,545 T. At the paper's rates (ε = 10⁻¹⁵ per block-round, its law at p = 10⁻³ and d = 27; μ = 5.43 × 10⁻¹¹ per state, E6; the paper states no separate per-readout rate, so q is left as a break-even) L is pending with the VM's counts and at least 10.5 from the lower bounds (data register 10.4, magic states 0.15). The bound is **vacuous at the paper's rates**: L ≥ 1, so the bound `Pr ≥ q − E − L` certifies nothing. Break-even for L ≤ 0.01, per term: ε ≤ 9.62 × 10⁻¹⁹ per block-round, q ≤ pending per readout, μ ≤ 3.65 × 10⁻¹² per state | C (the method: sound, non-vacuous at small enough rates); O (the rates) | the shortfall at the paper's rates comes from the schedule's length (the runtime gap of this report), not from the method | `PrintedSpec.lean`; `LocatedNoise.lean`; `LOGICAL_NOISE_LOCATIONS.md` |
| E8 | The resource point and the proved success point are different parameter points. `execution.inputs` has placeholder Ekerå–Håstad values, g = 3 and a 9,493-wire layout. The Lean point has g = 5, a certified witness N and a 46,608-wire layout | S | no effect on timing; the 0.99 bound is not stated at the resource inputs | `execution.inputs:22-34`; `params` in `FormalRV/Audit/GidneyEkera2021/Semantic/Validation/PaperPointRequires.lean` |
| E10 | **Shot gap.** The paper's success probability per run (0.69, hence 1.45 expected runs and the title's 8 h) depends on its 5.05 h runtime through its own error law (E1). At our runtime the same law gives about 1.99 × 10⁻⁵ per run (independent failures; the paper's other factors 0.838 kept), so about 50,224 expected runs and about 1,873 years expected in total. The paper's time-only model cannot show this coupling: a slower schedule costs runs as well as hours | P's law applied to our time: O | expected runs ×50,224/1.45 | E1; `py:85-88`, `py:180-192` (probability_union), `tex:916` |
| E9 | Our runtime figure carries no retry term. The paper charges magic-state and topological error to its retry risk | C | the figure is per run; the success bound is E3 and E7 | section 7, U6 |

### 4.4 What the paper does construct or charge

For fairness:
- the arithmetic decomposition and its closed-form counts (`tex:503-523`, `tex:698-731`);
- the runway fold circuit (`tex:611-633`) and the approximation bound (`tex:734-759`);
- the patch size, and the topological error charged over every non-factory cell for the whole run;
- the factory count and footprint for the reaction-limited rate, the AutoCCZ fix-up rows, the routing rows
  and hallways, all as area (`tex:786`, `tex:799-806`; `py:197-262`);
- to-scale layout figures and a row-over-time figure (`tex:765-777`, `tex:816-860`);
- a magic-state error figure and the retry accounting (`py:105-148`, `py:326-360`);
- a script that reproduces its table.

The authors call the estimate approximate (`tex:400-402`) and the address routing undiscussed.

## 5. Where the 13.62 d go

| Level | Span | Share |
|---|---|---|
| Program | 1,176,611,991,197,645 ns | 100% |
| Modular exponentiation: 506,616 lookup additions at 2,284,878,960 ns | 1,157,556,239,293,896 ns | 98.38% |
| Inverse QFT: 89,940 rotation sites, each one two-qubit and two one-qubit rotations, sequential | 15,870,679,748,375 ns = 4.41 h | 1.35% |
| Coset and runway preparation (two calls) | 3,185,062,719,018 ns = 0.88 h | 0.271% |
| Hadamards, readouts and the frame update | 9,436,356 ns | < 0.0001% |

The ratio 65 is about 63.6 (one lookup addition: 2.285 s against 35.9 ms) ×
1.016 (QFT and preparation) × 1.0013 (the lookup-addition count, T12). On the
previous listing it was 76.4 × 1.014 × 1.001 = 78.

One lookup addition, by component (`fast_span.py --terms gLaRwAtLoaded` on the listing at the inputs; terms
grouped by their shape in `make_tables.py`, and every term no group names is in "other terms"):

| Component | This listing | Listing of 2026-10-04 (section-2 machine) | Paper | What sets the compiled time |
|---|---|---|---|---|
| Lookup, 1,023 unary-iteration nodes | 0.942 s | 0.975 s | 13.8 ms for the whole lookup | per node 920.8 µs: the magic-state wait, three merges of d rounds, decodes, then the uncomputation |
| Lookup, 1,024 leaves | 0.682 s | 1.089 s |  | per leaf 665.7 µs: main part 377.3 µs (fixed parts and member extraction), frame updates 80 ns × 2,048 targets, decode input 76.0 µs, the cat rounds |
| Addition, two pieces in parallel | 0.379 s | 0.384 s | 21.2 ms | MAJ chain pitch 105.95 µs, UMA chain pitch 252.2 µs, one step per Toffoli of a piece |
| Unlookup | 0.270 s | 0.291 s | 0.86 ms | 1,024 parity cells × 181.1 µs; power products 0.085 s |
| Other terms | 0.011 s | 0.003 s | 0 | window copies, set-up and every term the classification does not name |
| **One lookup addition** (declared span of `gLaRwAtLoaded`) | **2.285 s** | 2.742 s | 35.9 ms | |

The same 2.285 s by cause. The sizes come from the listing's terms and, where marked, from the sweep. They
are not strictly additive (T16 and T18 overlap in the power products).

| Cause | Size | Class |
|---|---|---|
| Floor: 1,024 × 27 × 1,075 ns + 2 × 1,061 × 10 µs + about 1 ms | 0.052 s | P and M (T1, T13) |
| Magic state requested inside the step (T16), measured at a 13.5 µs latency | 0.260 s | C |
| Serial frame updates (T20): 80 ns × 2,048 targets × 1,024 leaves | 0.168 s | C |
| Worst-case slots (T18), previous listing | about 0.05 s | C |
| The leaves' decode input at our 728 bits/µs: 76.0 µs × 1,024 leaves | 0.078 s | M |
| Remainder | 1.68 s | open |
| For comparison, removed by the scheduler passes on the previous listing: the leaf's pitch artifacts (T15, 0.917 s), the pieces in sequence (T19, 0.381 s), smaller pitches (0.004 s) | 1.302 s | C, fixed |

How each component moves at the sweep points whose listings have been evaluated (against the baseline; a
negative number is a saving):

| Point | Nodes | Leaves | Addition | Unlookup | Other |
|---|---|---|---|---|---|
| route_1 | -0.031 s | -0.044 s | -0.379 s | -0.006 s | +3.243 s |
| route_10 | -0.029 s | -0.040 s | -0.015 s | -0.006 s | +0.233 s |
| route_30 | -0.023 s | -0.031 s | -0.012 s | -0.004 s | +0.072 s |
| route_300 | +0.066 s | +0.088 s | +0.034 s | +0.013 s | -0.003 s |
| route_1000 | +0.394 s | +0.430 s | +0.154 s | +0.109 s | +0.000 s |
| route10_bw_x10 | -0.029 s | -0.040 s | -0.015 s | -0.006 s | -0.001 s |
| routebw_x0.1 | +0.000 s | +0.000 s | +0.000 s | +0.000 s | +0.239 s |
| routebw_x0.25 | +0.000 s | +0.000 s | +0.000 s | +0.000 s | +0.078 s |
| routebw_x0.5 | +0.000 s | +0.000 s | +0.000 s | +0.000 s | +0.007 s |
| routebw_x2 | +0.000 s | +0.000 s | +0.000 s | +0.000 s | -0.004 s |
| routebw_x10 | +0.000 s | +0.000 s | +0.000 s | +0.000 s | -0.004 s |
| declat_1000 | -0.092 s | -0.053 s | +0.000 s | -0.028 s | -0.001 s |
| decbw_2000 | -0.188 s | -0.111 s | +0.000 s | -0.059 s | -0.001 s |
| decbw_x10 | -0.188 s | -0.132 s | +0.000 s | -0.059 s | -0.001 s |
| magic_13500 | -0.124 s | +0.000 s | -0.121 s | -0.015 s | -0.000 s |
| magic_67500 | -0.069 s | +0.000 s | -0.121 s | -0.008 s | -0.000 s |
| magic_270000 | +0.138 s | +0.000 s | +0.286 s | +0.016 s | +0.001 s |
| factories_1 | +0.000 s | +0.000 s | -0.379 s | +0.000 s | +1.562 s |
| factories_14 | +0.000 s | +0.000 s | +0.000 s | +0.000 s | +0.000 s |
| gates_x2 | +0.446 s | +0.271 s | +0.108 s | +0.145 s | +0.008 s |
| frame_10 | -0.001 s | -0.127 s | +0.000 s | -0.000 s | -0.000 s |
| frame_400 | +0.011 s | +1.520 s | +0.000 s | +0.003 s | +0.000 s |
| joint_x2 | +0.942 s | +0.682 s | +0.379 s | +0.270 s | +0.004 s |
| optimistic | -0.367 s | -0.299 s | -0.121 s | -0.088 s | +0.018 s |
| section2 | +0.000 s | +0.000 s | +0.000 s | +0.000 s | -0.002 s |

The remainder split by component, on this listing. Per component: its span, minus its share of the floor
(the lookup entries' merges go to the leaves, the adder's decodes to the addition), minus the magic-state wait
(the magic_13500 deltas), minus the frame updates (T20), minus decoding at our decoder bandwidth (the
decbw_x10 deltas, which include the leaves' decode input), minus the worst-case slots (T18, about 0.05 s, put
in the unlookup's power products). What is left is time the compiled schedule spends that no named cause
explains:

| Component | Span | Floor | Magic wait | Frames | Decoding at 728 bits/µs | T18 | Left |
|---|---|---|---|---|---|---|---|
| Unary-iteration nodes | 0.942 s | | 0.124 s | | 0.188 s | | 0.630 s |
| Leaves | 0.682 s | 0.030 s | | 0.168 s | 0.132 s | | 0.352 s |
| Addition | 0.379 s | 0.021 s | 0.121 s | | | | 0.237 s |
| Unlookup | 0.270 s | | 0.015 s | | 0.059 s | 0.05 s | 0.146 s |
| Other terms | 0.011 s | 0.001 s | | | | | 0.010 s |
| **Sum** | 2.285 s | 0.052 s | 0.260 s | 0.168 s | 0.379 s | 0.05 s | **1.375 s** |

The 1.68 s remainder above is this 1.375 s plus the 0.30 s of decoding beyond the leaves' decode input, which
the decoder-bandwidth points move and which is therefore a modelling term (M), not an open one. The largest
unexplained part is in the unary-iteration nodes: about 616 µs per node beyond their magic wait and decoding, out of
920.8 µs. That is the surgery of the three d-round merges and the uncomputation, which the paper's 13.8 ms for
the whole lookup does not schedule.

**What the floor is.** The 0.052 s is assembled by hand: every lookup entry one d-round merge, every adder
Toffoli one 10 µs decode. No schedule that reaches it has been exhibited, by the paper or by us. With the
compiler's own decode convention (37 µs for a block's 27 rounds at 728 bits/µs) the adder term alone would be
about 79 ms. We know of no rule of our machine model that excludes a schedule near the floor.

**Whose is the remainder.** Our earlier records disagree: the consolidation note (2026-09-30 entry) called
everything above 1.4 × 1.06 "our schedule"; the attribution report assigned 88× of 110× to the paper. The
numbers above support neither extreme:
- The paper states timings for a schedule it does not give. Under the audit rule the compiled cost of what it
  does give is the finding, and the 36 ms is unsubstantiated.
- Compiler causes worth 1.30 s per lookup addition were found and removed (section 6.8), and the precision
  passes of section 2 removed more. The best machine we tried still leaves 1.428 s per lookup addition.
  Our compiler therefore cannot yet say what a faithful schedule of the paper's operations costs to better
  than a factor of several.

The owner should decide which wording the project uses. This report's wording is: unsubstantiated by the
paper, not refuted by us.

## 6. Sensitivity to the machine

### 6.1 The paper's own model

From the paper's script with only the machine inputs changed and its design held fixed (d = 27, windows 5/5;
parameterized copy in `compiler/_scratch/ge2021-gaps-20261002/papermodel`; it reproduces the printed table row
at the defaults): **hours per run = 0.298 × reaction [µs] + 2.062 × cycle [µs]**. At the defaults, 59% of the
runtime is reaction-bound and 41% cycle-bound.

| cycle / reaction (µs) | hours per run | M qubits |
|---|---|---|
| 1 / 10 (paper) | 5.05 | 19.2 |
| 1.075 / 10 (our round) | 5.20 | 20.9 |
| 2 / 10 | 7.11 | 29.0 |
| 10 / 10 | 23.6 | 104.6 |
| 100 / 10 | 209 | 948 |
| 1 / 1 | 2.36 | 104.6 |
| 1 / 20 | 8.03 | 15.9 |
| 1 / 100 | 31.9 | 12.9 |
| 10 / 100 (both × 10) | 50.5 | 19.2 |

What this shows:
- The paper's qubit count depends on the ratio cycle ÷ reaction. The model buys
  ⌈depth · d · cycle ÷ (2 · reaction)⌉ factory pairs per piece (depth 5 at every point above) so that the
  adder always runs at one Toffoli per reaction time (`py:240-241`). A slower cycle at a fixed reaction time
  appears as more factories, not as a slower adder.
- The model never limits time by factory throughput, routing or decoders. Its sensitivity to every machine
  parameter other than cycle and reaction time is zero.
- The lookup is timed at d/2 cycles per entry even where that is shorter than the reaction time.
- The paper does not sweep cycle or reaction time; both are constants in the script (`py:71-72`). Its one
  sentence on cycle time ("5× more optimistic will reduce the expected volume by a corresponding factor of
  5", `tex:374`) holds only if the reaction time scales with it.

### 6.2 The compiled program

Each row is a full recompile of the installed `.qec` with the 23 options on a changed machine,
evaluated at the same inputs. The sweep rewrites fields of the baseline's machine line (and the factories'
latency for the magic-state points) by the rule in `sweep3.py`; under `derive-contracts` every contract is
derived from the machine, so no authored contract is edited. The point `section2` is the paper's section-2
example machine (section 3) compiled the same way.

"Paper at this machine" maps the machine to the paper's two inputs with the paper's design held fixed:
cycle = our compiled round, reaction = `decoder_latency_ns`. The mapping is ours. The paper has no image for
the other fields. In particular, its magic-state time is 5 d cycles, while our `magic_state_latency_ns` is an
independent field. "Gap" is compiled ÷ paper-at-this-machine; "Gap vs 5.05 h" divides by the fixed 5.05 h.
"Evidence" is the VM's verdict in strict mode, or "compiler-checked only" where the VM has not walked the
point.

| Point | Change from the baseline | Idle data kept alive at the listing's round? | Round | Program end | vs baseline | Per lookup addition | Paper at this machine | Gap | Gap vs 5.05 h | Expected runs (paper's law) | Evidence |
|---|---|---|---|---|---|---|---|---|---|---|---|
| **baseline** | none | OK | 1,075 ns | 13.62 d | +0.0% | 2.285 s | 5.20 h | 63 | 65 | 50,224 (1,873 years) | compiler-checked only |
| route_1 | route 1 ns | OK | 1,075 ns | 29.93 d | +119.8% | 5.067 s | 5.20 h | 138 | 142 | 17,357,254,597 (1,422,288,943 years) | compiler-checked only |
| route_10 | route 10 ns | OK | 1,075 ns | 14.45 d | +6.1% | 2.428 s | 5.20 h | 67 | 69 | 96,374 (3,813 years) | compiler-checked only |
| route_30 | route 30 ns | OK | 1,075 ns | 13.62 d | +0.0% | 2.287 s | 5.20 h | 63 | 65 | 50,397 (1,880 years) | compiler-checked only |
| route_300 | route 300 ns | OK | 1,075 ns | 14.80 d | +8.7% | 2.483 s | 5.20 h | 68 | 70 | 126,469 (5,124 years) | compiler-checked only |
| route_1000 | route 1,000 ns | OK | 1,075 ns | 20.07 d | +47.4% | 3.372 s | 5.20 h | 93 | 95 | 7,802,362 (428,764 years) | compiler-checked only |
| route10_bw_x10 | routing bandwidth × 10; route 10 ns | OK | 1,075 ns | 13.08 d | -4.0% | 2.194 s | 5.20 h | 60 | 62 | 32,948 (1,180 years) | compiler-checked only |
| routebw_x0.1 | routing bandwidth × 0.1 | OK | 1,075 ns | 15.02 d | +10.3% | 2.524 s | 5.20 h | 69 | 71 | 149,989 (6,167 years) | compiler-checked only |
| routebw_x0.25 | routing bandwidth × 0.25 | OK | 1,075 ns | 14.08 d | +3.4% | 2.363 s | 5.20 h | 65 | 67 | 71,946 (2,773 years) | compiler-checked only |
| routebw_x0.5 | routing bandwidth × 0.5 | OK | 1,075 ns | 13.66 d | +0.3% | 2.292 s | 5.20 h | 63 | 65 | 51,939 (1,943 years) | compiler-checked only |
| routebw_x2 | routing bandwidth × 2 | OK | 1,075 ns | 13.60 d | -0.2% | 2.281 s | 5.20 h | 63 | 65 | 49,408 (1,839 years) | compiler-checked only |
| routebw_x10 | routing bandwidth × 10 | OK | 1,075 ns | 13.59 d | -0.2% | 2.281 s | 5.20 h | 63 | 65 | 49,293 (1,835 years) | compiler-checked only |
| declat_1000 | decoder latency 1,000 ns | OK | 1,075 ns | 12.58 d | -7.6% | 2.111 s | 2.52 h | 120 | 60 | 22,361 (770 years) | compiler-checked only |
| declat_100000 | decoder latency 100,000 ns | OK (on the baseline listing) | | refused by the compiler: `reserve-maintenance`: the background maintenance of the data blocks needs 94930 of decoders, above the machine's 12276 | | | | | | | compiler refusal |
| decbw_x0.5 | decoder bandwidth 364 | **NO**: decoders (on the baseline listing) | | refused by the compiler: `reserve-maintenance`: the background maintenance of the data blocks needs 18986 of decoders, above the machine's 12276 | | | | | | | compiler refusal |
| decbw_2000 | decoder bandwidth 2,000 | OK | 1,075 ns | 11.48 d | -15.7% | 1.925 s | 5.20 h | 53 | 55 | 9,454 (297 years) | compiler-checked only |
| decbw_x10 | decoder bandwidth 7,280 | OK | 1,075 ns | 11.36 d | -16.6% | 1.905 s | 5.20 h | 52 | 54 | 8,604 (268 years) | compiler-checked only |
| decoders_2000 | decoders 2,000 | **NO**: decoders (on the baseline listing) | | refused by the compiler: `reserve-maintenance`: the background maintenance of the data blocks needs 9493 of decoders, above the machine's 2000 | | | | | | | compiler refusal |
| decoders_x0.1 | decoders 1,228 | **NO**: decoders (on the baseline listing) | | refused by the compiler: `reserve-maintenance`: the background maintenance of the data blocks needs 9493 of decoders, above the machine's 1228 | | | | | | | compiler refusal |
| decoders_x0.02 | decoders 246 | **NO**: decoders (on the baseline listing) | | refused by the compiler: `reserve-maintenance`: the background maintenance of the data blocks needs 9493 of decoders, above the machine's 246 | | | | | | | compiler refusal |
| magic_13500 | magic latency 13,500 ns | OK | 1,075 ns | 12.04 d | -11.6% | 2.025 s | 5.20 h | 56 | 57 | 14,672 (484 years) | compiler-checked only |
| magic_67500 | magic latency 67,500 ns | OK | 1,075 ns | 12.42 d | -8.8% | 2.086 s | 5.20 h | 57 | 59 | 19,716 (671 years) | compiler-checked only |
| magic_270000 | magic latency 270,000 ns | OK | 1,075 ns | 16.27 d | +19.5% | 2.726 s | 5.20 h | 75 | 77 | 399,889 (17,815 years) | compiler-checked only |
| factories_1 | factories 1 | OK | 1,075 ns | 20.59 d | +51.2% | 3.468 s | 5.20 h | 95 | 98 | 11,739,961 (661,944 years) | compiler-checked only |
| factories_14 | factories 14 | OK | 1,075 ns | 13.62 d | +0.0% | 2.285 s | 5.20 h | 63 | 65 | 50,224 (1,873 years) | compiler-checked only |
| gates_x0.5 | 1q gate 12 ns; 2q gate 25 ns; measure 275 ns; reset 125 ns | **NO**: decoders (on the baseline listing) | | refused by the compiler: `reserve-maintenance`: the background maintenance of the data blocks needs 18986 of decoders, above the machine's 12276 | | | | | | | compiler refusal |
| gates_x2 | 1q gate 50 ns; 2q gate 100 ns; measure 1,100 ns; reset 500 ns | OK | 2,150 ns | 19.46 d | +42.9% | 3.263 s | 7.42 h | 63 | 93 | 2,399 (128 years) | compiler-checked only |
| frame_10 | frame update 10 ns | OK | 1,075 ns | 12.87 d | -5.5% | 2.157 s | 5.20 h | 59 | 61 | 27,957 (985 years) | compiler-checked only |
| frame_400 | frame update 400 ns | OK | 1,075 ns | 22.61 d | +66.0% | 3.818 s | 5.20 h | 104 | 108 | 56,766,969 (3,514,011 years) | compiler-checked only |
| pargates_x0.1 | parallel gates × 0.1 | **NO**: parallel gates (on the baseline listing) | | refused by the compiler: `reserve-maintenance`: the background maintenance of the data blocks needs 6683072 of max_parallel_gates, above the machine's 893693 | | | | | | | compiler refusal |
| pargates_x0.02 | parallel gates × 0.02 | **NO**: parallel gates (on the baseline listing) | | refused by the compiler: `reserve-maintenance`: the background maintenance of the data blocks needs 6683072 of max_parallel_gates, above the machine's 178739 | | | | | | | compiler refusal |
| pargates_x0.001 | parallel gates × 0.001 | **NO**: parallel gates (on the baseline listing) | | refused by the compiler: `reserve-maintenance`: the background maintenance of the data blocks needs 6683072 of max_parallel_gates, above the machine's 8937 | | | | | | | compiler refusal |
| pargates_125000 | parallel gates × 0.014 | **NO**: parallel gates (on the baseline listing) | | refused by the compiler: `reserve-maintenance`: the background maintenance of the data blocks needs 6683072 of max_parallel_gates, above the machine's 125000 | | | | | | | compiler refusal |
| pargates_500000 | parallel gates × 0.0559 | **NO**: parallel gates (on the baseline listing) | | refused by the compiler: `reserve-maintenance`: the background maintenance of the data blocks needs 6683072 of max_parallel_gates, above the machine's 500000 | | | | | | | compiler refusal |
| classbw_x0.1 | classical bandwidth × 0.1 | **NO**: classical bandwidth (on the baseline listing) | | refused by the compiler: `reserve-maintenance`: the background maintenance of the data blocks needs 13821808 of classical_data_bandwidth, above the machine's 1787386 | | | | | | | compiler refusal |
| classbw_x0.02 | classical bandwidth × 0.02 | **NO**: classical bandwidth (on the baseline listing) | | refused by the compiler: `reserve-maintenance`: the background maintenance of the data blocks needs 13821808 of classical_data_bandwidth, above the machine's 357477 | | | | | | | compiler refusal |
| classbw_100GBps | classical bandwidth × 0.0448 | **NO**: classical bandwidth (on the baseline listing) | | refused by the compiler: `reserve-maintenance`: the background maintenance of the data blocks needs 13821808 of classical_data_bandwidth, above the machine's 800000 | | | | | | | compiler refusal |
| classbw_10GBps | classical bandwidth × 0.00448 | **NO**: classical bandwidth (on the baseline listing) | | refused by the compiler: `reserve-maintenance`: the background maintenance of the data blocks needs 13821808 of classical_data_bandwidth, above the machine's 80000 | | | | | | | compiler refusal |
| classbw_1GBps | classical bandwidth × 0.000448 | **NO**: classical bandwidth (on the baseline listing) | | refused by the compiler: `reserve-maintenance`: the background maintenance of the data blocks needs 13821808 of classical_data_bandwidth, above the machine's 8000 | | | | | | | compiler refusal |
| ancbw_x0.5 | ancilla bandwidth × 0.5 | reservation only: ancilla bandwidth (on the baseline listing) | | refused by the compiler: `reserve-maintenance`: the background maintenance of the data blocks needs 27643616 of ancilla_bandwidth, above the machine's 17873856 | | | | | | | compiler refusal |
| ancbw_x0.1 | ancilla bandwidth × 0.1 | **NO**: ancilla bandwidth (on the baseline listing) | | refused by the compiler: `reserve-maintenance`: the background maintenance of the data blocks needs 27643616 of ancilla_bandwidth, above the machine's 3574771 | | | | | | | compiler refusal |
| ancbw_x0.02 | ancilla bandwidth × 0.02 | **NO**: ancilla bandwidth (on the baseline listing) | | refused by the compiler: `reserve-maintenance`: the background maintenance of the data blocks needs 27643616 of ancilla_bandwidth, above the machine's 714954 | | | | | | | compiler refusal |
| board_half | classical bandwidth × 0.5; ancilla bandwidth × 0.5; parallel gates × 0.5 | reservation only: ancilla bandwidth, classical bandwidth, parallel gates (on the baseline listing) | | refused by the compiler: `reserve-maintenance`: the background maintenance of the data blocks needs 6683072 of max_parallel_gates, above the machine's 4468464 | | | | | | | compiler refusal |
| all_caps_x0.1 | decoders 1,228; classical bandwidth × 0.1; routing bandwidth × 0.1; ancilla bandwidth × 0.1; parallel gates × 0.1 | **NO**: ancilla bandwidth, classical bandwidth, decoders, parallel gates (on the baseline listing) | | refused by the compiler: `reserve-maintenance`: the background maintenance of the data blocks needs 6683072 of max_parallel_gates, above the machine's 893693 | | | | | | | compiler refusal |
| paper_literal | classical bandwidth × 1.5; decoder bandwidth 7,280; measure 375 ns | OK (on the baseline listing) | | refused by the compiler: `reserve-maintenance`: the background maintenance of the data blocks needs 18986 of decoders, above the machine's 12276 | | | | | | | compiler refusal |
| joint_x2 | decoder bandwidth 364; 1q gate 50 ns; 2q gate 100 ns; measure 1,100 ns; reset 500 ns; route 200 ns; decoder latency 20,000 ns; magic latency 270,000 ns; frame update 80 ns | OK | 2,150 ns | 27.19 d | +99.7% | 4.563 s | 10.40 h | 63 | 129 | 49,407 (3,679 years) | compiler-checked only |
| optimistic | routing bandwidth × 10; decoder bandwidth 7,280; decoder latency 1,000 ns; magic latency 13,500 ns; frame update 10 ns | OK | 1,075 ns | 8.50 d | -37.6% | 1.428 s | 2.52 h | 81 | 40 | 922 (21 years) | compiler-checked only |
| pessimistic | decoder bandwidth 364; route 1,000 ns; decoder latency 100,000 ns; magic latency 270,000 ns | OK (on the baseline listing) | | refused by the compiler: `reserve-maintenance`: the background maintenance of the data blocks needs 94930 of decoders, above the machine's 12276 | | | | | | | compiler refusal |
| section2 (the paper's section-2 example machine) | see section 3 | OK | 1,075 ns | 13.60 d | -0.1% | 2.282 s | 5.20 h | 63 | 65 | 49,666 (1,850 years) | compiler-checked only |

Not yet compiled: none.

**Which rows are run times.** The column "Idle data kept alive" is the static admission calculator
(`scripts/machine_admission/admission.py`), recomputed for this machine at every point by `fill_report.py`:
on the point's own listing when its compile finished, else on the baseline listing (the cell says so; the
calculator rebuilds the round's contract when the primitive times differ). It asks whether the machine can keep
the program's 9,493 data blocks alive (one syndrome round per block per round time) at the listing's
round, with the capacity that is left. "**NO**" means a necessary row fails: no schedule at that cadence keeps
the data alive. "Reservation only" means the necessary rows pass but the whole-run reservation of the
maintenance contract exceeds a capacity; the compiler's `reserve-maintenance` and the VM both refuse such a
machine. 18 of the 47 points fail a necessary row (`gates_x0.5`, `classbw_x0.1`, `decbw_x0.5`, `decoders_2000`, `decoders_x0.1`, `pargates_x0.1`, `ancbw_x0.1`, `decoders_x0.02`, `classbw_x0.02`, `pargates_x0.02`, `ancbw_x0.02`, `all_caps_x0.1`, `classbw_1GBps`, `classbw_10GBps`, `classbw_100GBps`, `pargates_x0.001`, `pargates_125000`, `pargates_500000`); 2
fail only the reservation. The compiler refused `declat_100000`, `gates_x0.5`, `classbw_x0.1`, `ancbw_x0.5`, `paper_literal`, `pessimistic`, `decbw_x0.5`, `decoders_2000`, `board_half`, `decoders_x0.1`, `pargates_x0.1`, `ancbw_x0.1`, `decoders_x0.02`, `classbw_x0.02`, `pargates_x0.02`, `ancbw_x0.02`, `all_caps_x0.1`, `classbw_1GBps`, `classbw_10GBps`, `classbw_100GBps`, `pargates_x0.001`, `pargates_125000`, `pargates_500000`. A point that compiles although a necessary row
fails (a row the reservation does not express, such as decoder throughput at a faster round) shows its figure as
"active schedule only" and no gap. The installed calculator does not read the `service_window` field of the
generated contracts; `report2/admission_shim.py` reads it and changes nothing else (section 9).

Eleven planned points were dropped to save time: decoder count × 0.5 and × 2, factories 56 and 112,
primitive times × 10, decoder bandwidth × 0.1, three single-capacity points now covered by one joint point,
and `qubits` 20 M and × 2.

Readings (the previous listing's response, on the section-2 machine, is given for comparison where it was
measured; section 6.3 sets every parameter beside it):
- **Reaction time.** -7.6% at 1 µs (previous listing -6.4%, and
  +66.7% at 100 µs); at 100 µs this machine is refused. The paper's model is linear in
  it, so the gap goes 120 → 63 as the control system slows from 1 to 10 µs.
  In days: -1.03 d. The compiled response below 10 µs stays small: at 1 µs the paper's estimate halves (2.52 h) while the compiled program gains only -7.6%, so the gap rises to 120. The paper's headline is most exposed on fast-control machines: there its adder term vanishes and ours does not. At 100 µs the background maintenance alone needs 94,930 decoders against the board's 12,276, so the compiler refuses the machine: a slow decoder must be replicated to keep up with the syndrome stream, a requirement the paper's reaction-time term does not carry.
- **Route latency.** 1, 10, 30, 300 and 1,000 ns give 29.93 d, 14.45 d,
  13.62 d, 14.80 d and 20.07 d. On the previous listing every round was
  routed, the response was non-monotone (a route's bandwidth demand is qubits ÷ latency, so a short route
  limited how many rounds could be routed at once) and 1 ns was refused. Now only gates between patches are
  routed. The response is still non-monotone: 10 ns compiles +6.1% slower than 100 ns, and the
  cause is the compiler's model, not the machine. A pipelined loop is charged its trip's peak routing rate
  (qubits ÷ latency) once per overlapping trip, over the whole pitch. Inside a trip, an inner loop is charged as
  if all its routes ran at once. In `hadamards` one trip makes 162 short routes (69 or 2 qubits each). With
  all trips overlapped at the listing's pitch, the summed rate peaks at 4,970 qubits/µs at 100 ns and 7,100 at
  10 ns. The contracts charge 1,858,950 and 1,749,600, so the routing bandwidth binds. The number of trips
  in flight then scales with the latency: 86 at 100 ns, 9 at 10 ns. The figures stay sound upper bounds, but
  this charge already binds at the baseline. A time-resolved charge would shorten every listing, so the route
  rows measure the scheduler's routing model, not a routing gap of the paper. (Reported to the compiler owner
  as a design item; profiles in the evidence folder.)
- **Magic-state latency** acts through the adder chains and the unary-iteration nodes (T16): 13.5, 67.5 and
  270 µs give -11.6%, -8.8% and +19.5% (previous listing
  -9.2%, -6.9%, +16.3%).
- **Decoder bandwidth** × 10 gives -16.6% (previous -13.8%), 2,000 bits/µs
  -15.7%; × 0.5: **NO**: decoders (on the baseline listing). By the decode rule the gain should saturate in steps:
  1,966 bits/µs for one block's rounds, 3,932 for two blocks, about 5,533 for a leaf's cat record.
- **Factories.** 14 instead of 28: +0.0%; one factory: +51.2% (previous
  listing +0.0% and +45.2%, where one factory left room for one AutoCCZ request at a time and the adder's
  trips could no longer overlap). Confirmed on this listing: the baseline's contracts hold up to 8 factories at once (`gRunwayAdd`) and 4 in the adder family (`relocAdder`, `addConstInto`, `ctrlAddConst`, `mulAccConst`); with one factory every one holds 1, the adder family runs 2.05 times longer and `gRunwayAdd` 4.10 times. With 14 the contracts are unchanged, since no more than 8 are ever in use.
- **The two runway pieces need room for both.** `independent-trips` runs them together only when both pieces'
  contracts fit the machine. At 2 of the points the compile prints no `independent-trips` side
  condition for `G:gRunwayAdd`, so the pieces add in sequence there: `route_1`, `factories_1`. These points lose the T19
  gain as well.
- **Scaling every time by 2** (`joint_x2`): +99.7% (previous listing +85.4%). The
  model is not homogeneous in time: the scheduler's pitches are integer nanoseconds, and capacities stated per
  microsecond do not scale.
- **Paper-literal machine** (measure 375 ns; every block decoded within 10 µs): refused by the compiler.
  Keeping the 9,493 idle blocks decoded at that cadence needs 18,986 decoders, two per block, against the
  board's 12,276. The paper's own reading of its machine does not supply the decoders its error correction
  needs. (The point was defined when every round carried a 100 ns route, to give a 1,000 ns round; without
  that route its round is shorter than the paper's cycle, which raises the decode rate further.)
- **Optimistic machine** (routing bandwidth × 10, magic 13.5 µs, decoder latency 1 µs, decoder bandwidth × 10,
  frame update 10 ns): 8.50 d, or 1.428 s per lookup addition, 40
  times the paper's 5.05 h; evidence: compiler-checked only. On the previous listing the VM refused this point
  (classical data load of `cxCascade`) and its compiled figure was withdrawn.
- **The paper's section-2 example machine**: 13.60 d (-0.1% against the baseline);
  evidence: compiler-checked only.

### 6.3 Which parameter moves which side

| Parameter | Paper's runtime | Compiled runtime against the baseline (this listing) | Previous listing, against its baseline | Gap at this machine |
|---|---|---|---|---|
| Reaction time (decoder latency) | linear, 59% share | -7.6% at × 0.1, refused at × 10 | -6.4% at × 0.1, +66.7% at × 10 | 120 |
| Route latency | none beyond the round | +119.8% at 1 ns, +6.1% at 10 ns, +0.0% at 30 ns, +8.7% at 300 ns, +47.4% at 1,000 ns | +122.4% at 10 ns, +23.1% at 30 ns, +3.3% at 300 ns, +51.9% at 1,000 ns | 63 to 138 |
| Routing bandwidth | none | -0.2% at × 10, -0.2% at × 2, +0.3% at × 0.5, +3.4% at × 0.25, +10.3% at × 0.1 | -12.5% at × 10, -6.3% at × 2, +12.6% at × 0.5, +51.5% at × 0.25, +138.4% at × 0.1 | 63 to 69 |
| Magic-state latency | none in time (it sets the factory count) | -11.6% at × 0.1, -8.8% at × 0.5, +19.5% at × 2 | -9.2% at × 0.1, -6.9% at × 0.5, +16.3% at × 2 | 56 to 75 |
| Decoder bandwidth | none | refused at × 0.5, -15.7% at 2,000 bits/µs, -16.6% at × 10 | +16.5% (active schedule only) at × 0.5, -13.1% at 2,000 bits/µs, -13.8% at × 10 | 52 to 53 |
| Factory count | none in time | +0.0% at 14, +51.2% at 1 | +0.0% at 14, +45.2% at 1 | 63 to 95 |
| Cycle time (all primitive times) | linear, 41% share | refused at × 0.5, +42.9% at × 2 | -23.0% (active schedule only) at × 0.5, +46.5% at × 2 | 63 |
| Frame-update time | none | -5.5% at 10 ns, +66.0% at 400 ns | -4.6% at 10 ns, +55.1% at 400 ns | 59 to 104 |
| Decoder count | none | refused at 2,000, refused at × 0.1, refused at × 0.02 | +1.4% (active schedule only) at 2,000, +2.0% (active schedule only) at × 0.1, +55.5% (active schedule only) at × 0.02 | pending |
| Parallel gates | none | refused at × 0.1, refused at 500,000, refused at 125,000, refused at × 0.02, refused at × 0.001 | +0.0% (active schedule only) at × 0.1, +13.8% (active schedule only) at 500,000, +45.2% (active schedule only) at 125,000, +45.2% (active schedule only) at × 0.02 | pending |
| Classical bandwidth | none | refused at × 0.1, refused at × 0.02, refused at 100 GB/s, refused at 10 GB/s, refused at 1 GB/s | +0.0% (active schedule only) at × 0.1, +50.5% (active schedule only) at × 0.02, +17.1% (active schedule only) at 100 GB/s | pending |
| Ancilla bandwidth | none | refused at × 0.5, refused at × 0.1, refused at × 0.02 | +0.0% at × 0.5, +0.0% (active schedule only) at × 0.1, +0.0% (active schedule only) at × 0.02 | pending |
| Gate error rate / distance | sets d, then the cycle-bound terms | not a machine field: d = 27 is an input of the paper's design | | not swept |

### 6.4 What the paper's own design demands from the system

These figures follow from the paper's board, distance and cycle alone. They do not depend on our compilation
and would hold for a schedule exactly as the authors intend. The paper states none of them.

| System quantity | Value implied by the paper's design | How it is obtained |
|---|---|---|
| Syndrome data produced | 8.9 × 10⁶ bits/µs = **1.1 TB per second** on the script's board; 10.4 × 10⁶ bits/µs = 1.3 TB/s on the section-2 board | tiles × 728 stabilizer outcomes per tile per 1 µs cycle (12,276 or 14,238 tiles, d = 27) |
| Syndrome data per run | about 20 PB in the paper's 5.05 h | rate × 18,166 s on the script's board. At our 13.62 d it would be 1.3 EB on that board |
| Decoders running in real time | about 12,000 to 14,000 streams, each 91 MB/s, for the whole run | one stream per tile. A decoder slower than its stream builds an unbounded backlog |
| Decode inside the reaction time | a merge's window of 27 rounds is 19,656 bits per block. In 10 µs that is ten rounds of data: the reaction time is shorter than one code distance of rounds | `tex:1817-1818` defines reaction time to include "collect and error-correct" |
| Physical two-qubit gates | about 3.4 × 10⁷ per microsecond on the script's board (4.0 × 10⁷ on the section-2 board), 3.4 × 10¹³ per second | 2,808 CNOTs per tile per round in our compiled round |
| Readouts and resets | 8.9 million of each per microsecond (10.4 million on the section-2 board) | 728 per tile per cycle |
| Classical tables | 133 GB of table data, 2.2 Mbit delivered every 36 ms | 506,616 tables × 1,024 entries × 2,048 bits |
| Fix-up table on the critical path | 1,024 parities over 2,048 fresh outcomes, once per lookup addition, inside the 0.86 ms the paper gives the unlookup | `tex:595`; never discussed |
| Magic states | one CCZ per 10 µs per piece, 2.7 × 10⁹ in total, from 28 factories with a 3.6% supply margin | `tex:799-800` |

Our baseline machine sets each capacity to the idle demand of the paper's whole board, every tile maintained
(section 3): 8,936,928 gates in flight, 12,276 decoders, 17,873,856
bits/µs, 35,747,712 ancilla qubits/µs. Our program maintains 9,493 data blocks, so its
reservation is smaller than the board's; the root check of section 2 shows what is left for the program. Any
machine below the reservation cannot keep its own data alive, whatever the algorithm does. That is a
feasibility threshold, not a slowdown.

What the sweep can and cannot say about these limits:
- It measures slowdowns of the **active** schedule: the surgery, decoding and routing the program adds on top
  of the maintained data. Those results are in section 6.2.
- The compile now tests the reservation: `reserve-maintenance` deducts the maintenance contract from every
  capacity before scheduling and refuses a machine below it. The static admission column also tests the
  necessary rows at the listing's round, which the reservation does not express (for example decoder
  throughput at a faster round).
- The capacity-tightening points (decoders, classical bandwidth, parallel gates, ancilla and routing bandwidth
  at × 0.1 and × 0.02, and the absolute points) are in section 6.2. Every one of these points is refused by the background maintenance alone, before the program is scheduled. The active schedule's own peaks, from the compile's root check over the printed contracts, are small beside it: 1,663,552 gates in flight (`gePrepareRunways`) against 6,683,072 for the maintenance, 2,364 decoders against 9,493, 4,051,896 classical bits/µs (`gExpAllMeasure`) against 13,821,808, and 6,881,056 ancilla qubits/µs against 27,643,616. Only routing is the program's alone: 1,858,950 of 1,862,784 qubits/µs, the coarse charge of U12. So on this design the machine's size is set by keeping the idle data alive, not by the algorithm's active part

### 6.5 A sound floor: what a finite syndrome link does to the paper's own estimate

This bound needs no compilation and no schedule. Premises, all from the paper's design: every tile's
stabilizers are measured every cycle; the outcomes cross a link (or reach decoders) of total capacity x times
the board's stream of 1.1 TB/s; a CCZ factory takes 135 cycles; there are 28 factories; the run needs
2.698 × 10⁹ CCZ states. None of these numbers changed with the new baseline: the floor was always computed on
the script's board, which is now our baseline machine. Only the compiled rows below change.

A machine that cannot carry the stream at 1 µs per cycle must stretch its cycle to 1/x µs. The factories then
deliver 28 states per 135/x µs, so

**T ≥ 2.698 × 10⁹ × 135 µs ÷ (28 · x) = 3.61 h ÷ x.**

| Syndrome link (or total decoder throughput) | x | Floor on the paper's run | ÷ 5.05 h |
|---|---|---|---|
| 1.1 TB/s (the implicit assumption) | 1 | 3.6 h (the paper's 5.05 h is above it) | 1 |
| 100 GB/s | 0.09 | 40 h | 8 |
| 10 GB/s | 0.009 | 17 d | 80 |
| 1 GB/s | 0.0009 | 168 d | 800 |

Cautions for anyone quoting these rows:
- The bound counts only magic-state supply. Idle rounds are not a fixed volume: on a slower cycle the
  reaction-bound adder idles for fewer rounds, so "total syndrome data ÷ bandwidth" is not a valid floor. An
  earlier draft of this section used it.
- "One link" is our reading of an aggregate capacity. With a decoder local to each tile the same number is
  the total of local wiring.
- A stretched cycle is charitable to the paper. Its error law is per round, so the bound assumes idle
  physical qubits do not decohere during a millisecond-long cycle.
- The gap grows as fast as one lowers the capacity. The finding is the unstated requirement and this curve; a
  single chosen point is not a finding.

**The same floor for every per-round resource.** Each round the paper's design measures every stabilizer of
every tile: 12,276 tiles × 728 stabilizers = 8,936,928 per round. A machine that cannot do one round's work in
one cycle must lengthen the round, and the factories slow with it, whatever the schedule. How much the round
lengthens depends on the resource:

- **Syndrome throughput** (link or total decoder input): the whole round waits for its data, so the floor is
  3.61 h ÷ x. Paper numbers only.
- **Decoders:** the same, with our decoder bandwidth of 728 bits/µs per decoder (the paper states none).
- **Gates in flight:** only the gate layers lengthen. Our split of the 1,075 ns round gives 275 ns of gate
  layers, so the round becomes 800 + 275 ÷ x ns.
- **Ancilla resets:** only the reset lengthens, 250 ns of the round, so the round becomes 825 + 250 ÷ x ns.

The last three rest on our numbers, labelled. The thresholds below which **even this lower bound** passes
each mark (`floor_thresholds.py`):

| The lower bound exceeds | if syndrome throughput is below | or decoders (at 728 bits/µs each) below | or gates in flight below | or ancilla resets per round below |
|---|---|---|---|---|
| 1 day | 168.2 GB/s | 1,848 | 387,636 | 353,792 |
| 1 week | 24.0 GB/s | 264 | 49,972 | 45,452 |
| 1 month | 5.6 GB/s | 62 | 11,516 | 10,471 |
| 1 year | 0.5 GB/s | 5 | 943 | 858 |

So the paper's 5.05 h needs about 0.8 TB/s of sustained syndrome throughput, about 9,000 decoders (at our
bandwidth) and millions of concurrent gates. None of these is stated in the paper. Below 168 GB/s of
syndrome throughput, no schedule of the paper's design finishes in a day.

Premise, stated for reviewers: syndrome data cannot be stored on chip and decoded later. Buffering a run of
hours at about 1 TB/s means petabytes, and every magic-state consumption waits for decoded outcomes within the
reaction time. The floor is generous to the paper in two ways: it counts only magic-state supply, and it
ignores extra decoherence during a lengthened round. It also uses the paper's 1 µs cycle as the unstretched
base, below our 1,075 ns round.

For our program on our baseline machine, the static calculator's floor (a lower bound on every schedule of our
model: the factories at their declared latency, the maintained data at any cadence) is 3.86 h, bound by
qubits.

Compiled at absolute classical bandwidths:

| Classical bandwidth | Result |
|---|---|
| 1 GB/s (8,000 bits/µs) | refused by the compiler: "`reserve-maintenance`: the background maintenance of the data blocks needs 13821808 of classical_data_bandwidth, above the machine's 8000" |
| 10 GB/s (80,000 bits/µs) | refused by the compiler: "`reserve-maintenance`: the background maintenance of the data blocks needs 13821808 of classical_data_bandwidth, above the machine's 80000" |
| 100 GB/s (800,000 bits/µs) | refused by the compiler: "`reserve-maintenance`: the background maintenance of the data blocks needs 13821808 of classical_data_bandwidth, above the machine's 800000" |

So on our model no machine below the maintenance reservation of our 9,493 data blocks compiles: the
idle stream of those blocks at the listing's round is 6.43 × 10⁶ bits/µs (0.80 TB/s), and the reservation charges each block
1,456 bits/µs. One AutoCCZ request alone holds 189,280 bits/µs (23.7 GB/s) for its latency.

**Our program's lower and upper bound at every point.** The lower bound is the static calculator's floor:
- it holds for every schedule of our model;
- the factories run at their declared latency, and the maintained data may run at any round cadence;
- it counts resource volumes only: magic-state supply under the qubit budget, and each service's capacity
  against the work it must carry.

The upper bound is the compiled listing. Where the compiler refuses the machine, it is because the compiler
keeps the round at the primitive times and does not lengthen it. A schedule with a longer round may exist, and
the lower bound still holds there.

| Point | Change from the baseline | Lower bound (any schedule of our model) | Bound by | Upper bound (compiled) | Upper ÷ lower |
|---|---|---|---|---|---|
| **baseline** | none | 3.86 h | qubits | 13.6 d | 84.8 |
| route_1 | route 1 ns | 3.86 h | qubits | 29.9 d | 186.3 |
| route_10 | route 10 ns | 3.86 h | qubits | 14.5 d | 90.0 |
| route_30 | route 30 ns | 3.86 h | qubits | 13.6 d | 84.8 |
| route_300 | route 300 ns | 3.86 h | qubits | 14.8 d | 92.1 |
| route_1000 | route 1,000 ns | 3.86 h | qubits | 20.1 d | 124.9 |
| route10_bw_x10 | routing bandwidth × 10; route 10 ns | 3.86 h | qubits | 13.1 d | 81.4 |
| routebw_x0.1 | routing bandwidth × 0.1 | 3.86 h | qubits | 15.0 d | 93.5 |
| routebw_x0.25 | routing bandwidth × 0.25 | 3.86 h | qubits | 14.1 d | 87.6 |
| routebw_x0.5 | routing bandwidth × 0.5 | 3.86 h | qubits | 13.7 d | 85.0 |
| routebw_x2 | routing bandwidth × 2 | 3.86 h | qubits | 13.6 d | 84.6 |
| routebw_x10 | routing bandwidth × 10 | 3.86 h | qubits | 13.6 d | 84.6 |
| declat_1000 | decoder latency 1,000 ns | 3.86 h | qubits | 12.6 d | 78.3 |
| declat_100000 | decoder latency 100,000 ns | 3.86 h | qubits | refused (the compiler keeps the round fixed) |  |
| decbw_x0.5 | decoder bandwidth 364 | 3.86 h | qubits | refused (the compiler keeps the round fixed) |  |
| decbw_2000 | decoder bandwidth 2,000 | 3.86 h | qubits | 11.5 d | 71.5 |
| decbw_x10 | decoder bandwidth 7,280 | 3.86 h | qubits | 11.4 d | 70.7 |
| decoders_2000 | decoders 2,000 | 6.66 h | decoders | refused (the compiler keeps the round fixed) |  |
| decoders_x0.1 | decoders 1,228 | 10.85 h | decoders | refused (the compiler keeps the round fixed) |  |
| decoders_x0.02 | decoders 246 | 2.3 d | decoders | refused (the compiler keeps the round fixed) |  |
| magic_13500 | magic latency 13,500 ns | 0.39 h | qubits | 12.0 d | 749.7 |
| magic_67500 | magic latency 67,500 ns | 1.93 h | qubits | 12.4 d | 154.6 |
| magic_270000 | magic latency 270,000 ns | 7.71 h | qubits | 16.3 d | 50.6 |
| factories_1 | factories 1 | 4.3 d | factories | 20.6 d | 4.8 |
| factories_14 | factories 14 | 7.34 h | factories | 13.6 d | 44.5 |
| gates_x0.5 | 1q gate 12 ns; 2q gate 25 ns; measure 275 ns; reset 125 ns | 3.86 h | qubits | refused (the compiler keeps the round fixed) |  |
| gates_x2 | 1q gate 50 ns; 2q gate 100 ns; measure 1,100 ns; reset 500 ns | 3.86 h | qubits | 19.5 d | 121.1 |
| frame_10 | frame update 10 ns | 3.86 h | qubits | 12.9 d | 80.1 |
| frame_400 | frame update 400 ns | 3.86 h | qubits | 22.6 d | 140.7 |
| pargates_x0.1 | parallel gates × 0.1 | 10.85 h | max_parallel_gates | refused (the compiler keeps the round fixed) |  |
| pargates_x0.02 | parallel gates × 0.02 | 2.3 d | max_parallel_gates | refused (the compiler keeps the round fixed) |  |
| pargates_x0.001 | parallel gates × 0.001 | 45.2 d | max_parallel_gates | refused (the compiler keeps the round fixed) |  |
| pargates_125000 | parallel gates × 0.014 | 3.2 d | max_parallel_gates | refused (the compiler keeps the round fixed) |  |
| pargates_500000 | parallel gates × 0.0559 | 19.40 h | max_parallel_gates | refused (the compiler keeps the round fixed) |  |
| classbw_x0.1 | classical bandwidth × 0.1 | 10.85 h | classical_data_bandwidth | refused (the compiler keeps the round fixed) |  |
| classbw_x0.02 | classical bandwidth × 0.02 | 2.3 d | classical_data_bandwidth | refused (the compiler keeps the round fixed) |  |
| classbw_100GBps | classical bandwidth × 0.0448 | 24.24 h | classical_data_bandwidth | refused (the compiler keeps the round fixed) |  |
| classbw_10GBps | classical bandwidth × 0.00448 | 10.1 d | classical_data_bandwidth | refused (the compiler keeps the round fixed) |  |
| classbw_1GBps | classical bandwidth × 0.000448 | 101.0 d | classical_data_bandwidth | refused (the compiler keeps the round fixed) |  |
| ancbw_x0.5 | ancilla bandwidth × 0.5 | 3.86 h | qubits | refused (the compiler keeps the round fixed) |  |
| ancbw_x0.1 | ancilla bandwidth × 0.1 | 3.86 h | qubits | refused (the compiler keeps the round fixed) |  |
| ancbw_x0.02 | ancilla bandwidth × 0.02 | 3.86 h | qubits | refused (the compiler keeps the round fixed) |  |
| board_half | classical bandwidth × 0.5; ancilla bandwidth × 0.5; parallel gates × 0.5 | 3.86 h | qubits | refused (the compiler keeps the round fixed) |  |
| all_caps_x0.1 | decoders 1,228; classical bandwidth × 0.1; routing bandwidth × 0.1; ancilla bandwidth × 0.1; parallel gates × 0.1 | 10.85 h | max_parallel_gates | refused (the compiler keeps the round fixed) |  |
| paper_literal | classical bandwidth × 1.5; decoder bandwidth 7,280; measure 375 ns | 3.86 h | qubits | refused (the compiler keeps the round fixed) |  |
| joint_x2 | decoder bandwidth 364; 1q gate 50 ns; 2q gate 100 ns; measure 1,100 ns; reset 500 ns; route 200 ns; decoder latency 20,000 ns; magic latency 270,000 ns; frame update 80 ns | 7.71 h | qubits | 27.2 d | 84.6 |
| optimistic | routing bandwidth × 10; decoder bandwidth 7,280; decoder latency 1,000 ns; magic latency 13,500 ns; frame update 10 ns | 0.39 h | qubits | 8.5 d | 529.4 |
| pessimistic | decoder bandwidth 364; route 1,000 ns; decoder latency 100,000 ns; magic latency 270,000 ns | 7.71 h | qubits | refused (the compiler keeps the round fixed) |  |
| section2 | the paper's section-2 machine | 3.67 h | factories | 13.6 d | 89.0 |

Reading:
- Where a capacity binds, the lower bound rises steeply: 101 days at 1 GB/s of classical bandwidth, 45 days
  at 0.1% of the gates in flight.
- Elsewhere it is bound by qubits at 3.86 h and does not respond to decoder latency, decoder bandwidth or gate
  times. The calculator has no critical-path term.
- A floor from the sequential reaction chain would close part of the gap and would respond to reaction time
  and round time. In the adders alone, 2,122 dependent decodes per lookup addition × 506,616 additions × the
  reaction time is about 3 h at 10 µs. It is not yet in the calculator, and it is the next step on the lower
  bound.

### 6.6 Classical memory

**What is modelled.** The machine declares `decoder_window_rounds` (10, owner decision of 2026-10-06) and may
declare `classical_memory` (bits); the maintenance contract prints its window buffer (`buffer_bits`, 7,280 bits
per block). Installed 2026-10-02 (owner decision): in the OCaml VM, records are charged from write to last
read, syndrome until its decode, a window buffer per maintained block, and 2 bits of Pauli frame per live
qubit, with refusal `CLASSICAL_MEMORY_NOT_ADMITTED` naming the peak; and the static admission calculator.
Classical bits move as a rate; a syndrome band that waits for a free decoder waits without bound unless a
`classical_memory` limit is declared. The baseline machine declares none, so the VM does not report the peak
live bits of the active schedule. The two Lean readers of the machine block are not yet updated.

**What the run must store** (exact counts; the paper states none of them):

| Item | Paper's design | Our program |
|---|---|---|
| Lookup tables, if stored | 133 GB (505,965 tables × 1,024 entries × 2,048 bits) | 133 GB, and the same again for the unlookup's coefficient form |
| Lookup tables, if generated per lookup addition | one entry at a time; a classical computation the paper never mentions | same |
| Measurement records kept to the end | about 5 kbit (exponent readouts, final register) | 5,155 bits |
| Measurement records per lookup addition | a few kbit | 3,123 source records; the 1.58 × 10⁹ record slots are an address space, not a requirement |
| Syndrome buffer | 1.1 MB per buffered round on the 12,276-tile board; 11 MB for a 10-round window | 0.86 MB per round for 9,493 data blocks |
| Pauli frame | under 6 MB | under 6 MB |

Static classical memory of our program at the baseline: 12.1 MB (window buffer at 10 rounds,
frame, retained records; tables generated), by the static calculator.

**Reading.** Memory size is not where the paper's estimate breaks: tens of megabytes of working set plus
tables. Memory matters as the buffer between the syndrome stream and the decoders. If decoding capacity S is
below the stream A, no finite memory completes a feed-forward computation; the buffer overflows no later than
M ÷ (A − S), and the wait before each dependent step grows geometrically (Terhal 2015). So classical memory is
the quantity that turns "decoders too slow" from a later start time into a refusal.

### 6.7 The implied requirements against published hardware

Requirement ÷ best published figure. Sources and line-level citations are in
`compiler/_scratch/ge2021-gaps-20261002/limits/hardware_anchors.md`; the rows below are the ones its checker
confirmed.

| Quantity | Implied by the paper's design | Published | Ratio |
|---|---|---|---|
| Syndrome data rate | 1.1 to 1.3 TB/s | 21.8 Mbit/s decoded in real time (d = 5, Google 2024, arXiv 2408.13687) | 4 × 10⁵ |
| Real-time decoder streams with a quantum processor | 12,276 to 14,238 | 1 | 10⁴ |
| Physical two-qubit gates per second | 3.4 to 4.0 × 10¹³ | 1.5 × 10⁸ (d = 7 memory, same experiment) | 2 × 10⁵ |
| Two-qubit gates in flight | 9 to 10 million | about 50 | 2 × 10⁵ |
| Surface-code cycle | 1 µs | 0.9 to 1.7 µs | about 1 |
| Physical feedback latency without decoding | inside the 10 µs | 0.35 to 2.9 µs | fits |
| Decode inside the reaction time | 27 rounds of a d = 27 block in 10 µs | 63 µs decoder latency at d = 5 (Google 2024); 9.6 µs full response on an 8-qubit experiment (Riverlane and Rigetti 2024, arXiv 2410.05202) | not met at any comparable size |

Per unit, the paper's assumptions are near published figures: the cycle time is demonstrated and one decoder
per tile agrees with later design estimates. The capacities it leaves out scale with the machine and sit four
to five orders of magnitude beyond anything operated. The reaction time is the anchored weak point. Later Shor
estimates read for this table either repeat the 10 µs assumption or assume classical overhead away.

At reaction times of 49 to 71 µs (a published window-decoding model on published decoder timings; one model,
an unfabricated ASIC design), the paper's own formula with its design held fixed (section 6.1) gives 16.7 to
23.2 h per run instead of 5.05 h.

### 6.8 History: the scheduler passes (installed 2026-10-04)

Two compiler causes found by this audit (T15, T19) became general, opt-in scheduler passes. formalrv-71 wrote
them as a scratch prototype, checked twice by skeptics and once more after a rebase
(`compiler/_scratch/ge2021-gaps-20261002/tighten`); the scheduler's owner, formalrv-45, reviewed and committed
them as e3dda447. With the options off every output is byte-identical. On the section-2 machine they took the
listing then installed from 23.94 d to 16.30 d:

| Options added to the 14-option list | GE2021 per run | One lookup addition | Gap vs 5.05 h |
|---|---|---|---|
| none (installed until 2026-10-04) | 23.94 d | 4.044 s | 114 |
| `independent-trips` | 21.70 d | 3.661 s | 103 |
| `adaptive-pitch` | 18.56 d | 3.126 s | 88 |
| both (installed 2026-10-04 to 2026-10-07) | 16.30 d | 2.742 s | 78 |

- `adaptive-pitch` (T15): a pipelined loop whose trips provably never conflict runs them all at once when the
  machine has capacity for all of them, else at the pitch it had. It removed the leaf's widest-layer charge
  and the search-cap staggers (0.917 s per lookup addition).
- `independent-trips` (T19): a loop whose body is one call runs its trips concurrently when the compiler
  proves the trips' cells disjoint and they fit the machine together; its capacity test reads the callees'
  contracts. The two runway pieces add in parallel, as the paper describes (0.381 s per lookup addition).
- Trip order. The cross-trip dependence check (F32, extended by F34 to F36) compares pairs of trips of one loop
  at the listing level: a definite conflict refuses, and a pair it cannot prove apart is listed as `C6 trips
  unverified` (the C6 trips line of section 2). For those pairs the only evidence that the overlap is sound is
  the scheduler's own proof; among them are leaf loops whose periods `adaptive-pitch` sets to 0. The strict VM
  walk is the independent check of these overlaps.

Both passes are in every compile since, together with the seven options of section 2. The remaining
compiler-side items of section 5 are the magic state requested inside its step (T16, 0.260 s
measured; it needs new explicit syntax), the serial frame updates (T20, 0.168 s) and the worst-case
slots (T18), besides the admitted recursion limitation (T17).

## 7. What is not established about our own figure

| # | Item | Why it matters |
|---|---|---|
| U1 | **The baseline's VM verdict**: pending. Sweep points are walked one by one (section 6.2, last column); a point without a verdict rests on the compiler's checks | the runtime and the service peaks of a schedule are confirmed by a second implementation only where the VM has admitted it |
| U2 | **Contracts and peak qubits are now printed and checked.** Every reachable gadget carries a compiler-generated contract in `<gadget>.spec.sysprog` (62 at the baseline), and the strict VM measures each against its body; the program's contract declares 15,657,397 qubits. Before 2026-10-07, 61 of 66 contracts were authored placeholders and peak qubits were known from the VM only | a smaller board can now be tested by the printed contracts at compile time; the figure is confirmed only where the VM has admitted the listing |
| U3 | **Rounds inside a patch are unrouted** (owner decision of 2026-10-04; `local-rounds`, in this listing). The compiler checks that the exempt round helpers stay inside one planar patch (L1, L2) | decided and implemented; the VM does not yet check routes at all (U9) |
| U4 | **Maintenance is a reservation, not a schedule** (`--maintenance background`, `idle_extracts: 0`). It is now a printed contract whose round body the VM measures, and the compiler deducts it from every capacity before scheduling | idle rounds are not placed in time; the reservation charges each block its round's peak for the whole run |
| U5 | **Flat routing.** Every route takes 100 ns whatever its size or distance | distance and congestion are not modelled |
| U6 | **The factory service never rejects**: a request is served after its latency. On the supply side this is the paper's omission too (T9). Unlike the paper, our runtime figure has no retry term (E9) | |
| U7 | **No Lean theorem covers the listing's timing.** The compiler is built from committed HEAD (section 2); the Lean re-check of the scheduler passes' prover certificates has not been run | the `.qec → .sysprog` step rests on the compiler's checks and the VM |
| U8 | **Printed `.qppm` resource rows are not exact** (`magicT` over- and undercounts; the top row ends `bound: unknown`) | quote the `.prog` row (2,714,641,288 Toffolis) or the `N_T` function |
| U9 | **The VM has no independent route check yet.** That every two-qubit gate between patches has a route before it is checked by the compiler (C4, L1) only. A route check is accepted and in the VM owner's gate | a missing route would not be refused by the VM |
| U10 | **The VM's defect R3 is open**: a call that writes a bit and reads it back while another statement rewrites it in between is not checked. The fix of defect A is accepted but not yet installed | an admission is provisional on R3 and on A's installation |
| U12 | **The routing charge is coarse.** A pipelined loop is charged its trip's routing peak once per overlapping trip, and inside `hadamards` the trip peak is about 27 times its true peak; the summed contract rate is 250 to 370 times the summed rate at the listing's pitch. Routing bandwidth then binds at the baseline and makes 10 ns routes slower than 100 ns (section 6.2). Under the compiler owner's investigation as a design item | sound (an over-charge), but the baseline is likely longer than a time-resolved charge would give, and the route and routing-bandwidth rows measure this model |
| U11 | **The VM walk of this listing is not yet affordable.** A strict walk of the whole listing ran 16 hours (705 CPU-minutes, 16 GB) without a verdict and was stopped; one with `--exact-footprints` ran over 7.5 hours. Profiling a one-call extract of the lookup shows the cost is not strict mode (strict 749 CPU-s, measured 767) but the listing's shape: the same call on the previous listing takes 30 CPU-s for the same 166,457 summary nodes. On the title machine the fan-out takes a more serial arm, and the VM's frame check does about 7 times the work per node. Extrapolated, a full verdict needs about 34 CPU-hours; the VM owner is investigating | until the VM is faster on this arm, the baseline has no VM verdict and every figure here is compiler-checked only |

## 8. Corrections to earlier reports

Not exhaustive.

| Earlier statement | Correction |
|---|---|
| This report, versions of 2026-10-02 and 2026-10-04: the machine `paper_route100.machine` presented as the paper's board | that is the paper's section-2 example board. The baseline is now the resource figures behind the title estimate (`paper_title.machine`, owner decision of 2026-10-07); the section-2 machine is a sensitivity point (section 6.2) |
| Same versions: the factory described by its distillation construction (level-1 distance, tiles of the factory) | the factory is a system service with the paper's stated resource figures (section 3) |
| Same versions, E1 and summary item 6: "d = 27 is insufficient … a consistent estimate needs distance 31 to 33" | removed: choosing the code distance by an error argument is out of scope (owner ruling of 2026-10-07); d = 27 is an input of the paper's design. E1 now states only what the paper's own law implies at our duration |
| Same versions, E6: the distillation error at level-1 distances 15 and 17 | the factory's internals are out of scope; the paper's per-state figure for the magic-state service is taken as given and enters pT (E6) |
| Same versions, E7: "the location-based bound is proved but not printed, and is counted only for the readout component" | the located sum L is printed on every `.qppm` row since 2026-10-04 and proved (`PrintedSpec.lean`); E7 evaluates it at the baseline |
| Same versions, sections 6.1 and 6.7: the paper's optimizer re-run (retry risk; 9.8 to 12.8 h at 49 to 71 µs) | the optimizer chooses distances from error budgets, which are out of scope; the figures with the paper's design held fixed are given (16.7 to 23.2 h) |
| Version of 2026-10-04: "the VM checks no classical record causality" | it checks record readiness, with the defects of section 1; R3 is open |
| Version of 2026-10-04: 16.30 d "VM-admitted" | admitted in measured-services mode only; stored verdicts are now strict mode |
| Version of 2026-10-04: a round is 1,175 ns "because every two-qubit gate is routed" | rounds inside a patch are unrouted since `local-rounds`; the round is 1,075 ns |
| This report, version of 2026-10-02: 23.94 d per run, ratio 114, 4.044 s per lookup addition | that is the listing before the scheduler passes (section 6.8) |
| Attribution report: 110× per lookup addition, of which 88× the paper's | Against 35.9 ms the ratio was 112.6 per lookup addition and 114 per run for the listing it described. The split is in section 5 |
| Attribution report and consolidation note: 23.94 d is "admissible" | the VM never admitted that listing |
| Attribution report: "4.08 s per lookup addition" | 4.044 s was the lookup-addition gadget; 4.08 s is the program ÷ 506,616 and includes the QFT and preparation |
| Attribution report, "leaves' fan-out merges 0.68 + 0.05 + 0.24 s" | the 0.24 s is not the fan-out CNOTs: it is the merge's frame updates (0.168 s), its cat measurement stagger (0.057 s) and its decode stagger (0.010 s) |
| Attribution report, "member extraction 0.57 s, bound by routing bandwidth", "168 concurrent rounds" | 0.40 s was routing-bound; 0.17 s was the 3 ns fan-out stagger from the scheduler's search cap, later removed (T15). The capacity limit was 194 rounds; 168 is what the 7 ns pitch overlapped |
| Attribution report, checker's cat-layer charge 0.62 s (net) as the only compiler term | charged artifacts totalled 0.92 s (gross; the cat-layer part 0.68 s gross); `adaptive-pitch` removed 0.917 s |
| Attribution report, "magic wait … MAJ pitch 102.5 µs" as merges on the carry path | both chain pitches were pinned to the magic-state arrival (T16) |
| Attribution report, "everything else about 0.1 s: phase-up, the window copy, readouts" | 0.087 s was the unlookup's power products; readouts are not inside a lookup addition |
| Attribution report, routed round "about 1.06×" | 1.175 on cycle-bound terms, 1.07 on the floor, for the routed round of that listing |
| Attribution report, "attribution 100%" | the table covers the lookup addition only; the QFT and the preparation were unclassified |
| Attribution report, lower-bound reaction "10.1 µs" | the compiler charges a small record exactly 10,000 ns |
| Attribution report, source "staged and not yet installed" | the installed `GE2021.qppm` gives the installed `GE2021.qec`, and the installed listing is compiled from it (section 2) |
| Consolidation note: "IQFT alone 3.58 h" | 4.41 h in this listing (4.56 h in the previous one); no record explains the 3.58 h |
| Ledger: "about 15 expected failures per run" | that used the old 1.138 × 10¹⁵ ns R2 measurement and another cell count; 10.6 at this listing's bound (E1) |
| `Semantic/Compilation/README.md` success row `1/16 − E − L` | superseded by the recoverable bound (E3) |

## 9. Reproducing

Inputs are in [`../Inputs/RuntimeGap`](../Inputs/RuntimeGap). Scratch paths are under
`compiler/_scratch/ge2021-gaps-20261002` (below: `G/`).

1. `.qec`: `prepare_qec ../FormalRV/Audit/GidneyEkera2021/GE2021.qppm --code surface --distance 27 --requires
   --opt synth-rotations --opt grid-layers --opt fuse-cx --opt fuse-cz --opt fuse-fanout --opt fuse-ccz
   --opt fuse-toffoli --opt dead-port-read --opt fuse-cx-pair --opt reset-read --opt fuse-hcxh
   --opt pipeline-carry --opt autoccz -o OUT.qec` (2 seconds). The result is the installed `GE2021.qec`
   (f5e28e89, md5 `66d44d9c50be69cc642c9e1d16c0901e`).
2. Listing: `G/g3/run.py` builds `qec_sys_staged` from a `git archive` of HEAD, makes the large-stack copy,
   and runs `qec_sys_staged GE2021.qec --machine paper_title.machine -o out.sysprog --maintenance background
   --point execution.inputs --report report.json --opt pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,peel-first,actual-services,layered-rounds,pack-loops,late-items,adaptive-pitch,independent-trips,presence-split,dyadic-clocks,min-arms,reserve-maintenance,derive-decoders,local-rounds,derive-contracts` with `SYSC_CLEAN_MEMO=1` (about an
   hour, started with at least 9 GB free). No `--system-spec`: `derive-contracts` derives every contract.
3. Bound: `python G/limits/fast_span.py OUT.sysprog execution.inputs` (program end and the top-level calls;
   `../Tools/sysprog_span.py` gives the same figure more slowly). Terms of one lookup addition: the same with
   `--terms gLaRwAtLoaded qecParam46=5 qecParam47=2048` (seconds).
4. Independent VM: `G/g3/vm_now.ps1` runs `resource_vm.exe out.sysprog --json --validate-resources
   --require-specs --machine paper_title.machine --inputs execution.inputs` with
   `FORMALRV_VM_STRUCTURE_LIMIT=40000000000` and `FORMALRV_VM_ACTUAL_SERVICES` unset (strict default mode, no
   `--exact-footprints`). The verdict's provenance block names the listing, machine and inputs by md5 and the
   VM source by sha1.
5. Sweep: `python G/sweep3/sweep3.py SLOTS [point ...]` (`G/sweep3/go.ps1` runs every point with 3 slots, a
   compile starting only with at least 9 GB free). For each point of `G/points_v2.json` it rewrites the machine
   line of `paper_title.machine` (and the factories' latency), compiles with the options of step 2, evaluates
   the span, and writes `G/sweep3/<point>/{m.machine, out.sysprog, span.txt, done.json}`. The point `section2`
   uses `G/sweep3/section2/m.machine`, the canonical form of `paper_route100.machine` with
   `decoder_window_rounds: 10`. VM verdicts of the sweep go to `G/sweep3_vm/<point>.json`, one walk at a time.
6. Report: `python G/report2/fill_report.py` runs the static admission calculator for every point (through
   `G/report2/admission_shim.py`, which reads the generated contracts' `service_window` field; seconds per
   point, cached), evaluates the terms of every compiled listing (cached), and fills this text from
   `report_template.md` with `make_tables.py`. A result not there yet prints as "pending". `--install`
   writes this file and the per-point numbers
   [`GAP_AND_SENSITIVITY_SWEEP_2026_10_07.json`](GAP_AND_SENSITIVITY_SWEEP_2026_10_07.json).
7. Paper model: `G/papermodel/run_paper_model_sweep.py`.

The previous listing (16.30 d, section-2 machine), its sweep (`G/sweep_v2`, numbers in
[`GAP_AND_SENSITIVITY_SWEEP_2026_10_02.json`](GAP_AND_SENSITIVITY_SWEEP_2026_10_02.json)) and its reproduction
are described in this file's version of 2026-10-06 in git history. The readers' notes behind sections 3 to 7,
with line-level citations, and the checkers' findings on the first draft are in `G/notes` and
`G/verify_findings.txt`. The scheduler passes' prototype, its checks and the before/after terms are in
`G/tighten`.
