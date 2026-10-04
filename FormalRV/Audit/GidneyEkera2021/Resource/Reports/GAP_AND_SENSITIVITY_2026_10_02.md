# GE2021: gaps against the paper, and how they move with the machine

Gidney and Ekerå, "How to factor 2048 bit RSA integers in 8 hours using 20 million noisy qubits"
(arXiv 1905.09749; source in `Library/1905.09749/source`). Written 2026-10-02 for the project owner's
review. It builds on [the runtime attribution](RUNTIME_GAP_ATTRIBUTION_2026_09_29.md) and
[the faithfulness ledger](FAITHFULNESS_LEDGER.md), and corrects them in places (section 8).

Citations: `tex:N` is `main.tex` line N; `py:N` is `anc/estimate_costs.py` line N; `L:N` is line N of the
joined listing `GE2021.sysprog`. "The audit rule" is the project's rule: follow the authors' construction,
charge every operation; an omission is the paper's gap, a modelling choice of ours is ours.

## 1. Summary

1. **The compiled program takes 23.94 days per run on the paper's board; the paper's own model gives
   5.05 hours per run.** The ratio is 114. The title's "8 hours" is 5.05 h divided by a 69% success
   chance (7.3 h), rounded up.
2. **The gap is in time, not in gate counts.** Our program has 2.715 × 10⁹ Toffolis against the paper's
   2.698 × 10⁹ (ratio 1.006) and the same parameters (windows 5/5, runway spacing 1,024, padding 38,
   n_e = 3,029).
3. **The paper's time model has two machine inputs and three terms.** One lookup addition costs 2,123
   reaction times plus 1,087 half-distance cycles (`py:306-310`). The script has no term for routing,
   Clifford gates, row moves, decoder throughput, the lookup's fan-out onto the output register, the QFT
   rotations or preparation. Routing and factories are charged as board area only. The unary-iteration
   nodes are timed at d/2 cycles each.
4. **One lookup addition takes 4.04 s compiled, against 35.9 ms in the paper** (section 5):

   | Part of the 4.04 s | Size | Whose |
   |---|---|---|
   | Hand-assembled floor for the paper's program on our machine model | 0.055 s (1.5 × the paper) | 1.42 the paper's double-speed lookup, which has no circuit; 1.07 our routed round |
   | Causes identified in our compiler, checker or source | about 1.9 s | ours |
   | Terms set by two machine numbers of ours (routing bandwidth, decoder bandwidth) | about 0.8 s | our modelling choices; the paper gives neither number |
   | Remainder: surgery, decoding and uncomputation in the unary-iteration nodes, the leaves' fixed parts, the unlookup | about 1.4 s (25 × the floor) | open: the paper gives no schedule for these; our compiler has an admitted limitation in the same place (section 5) |

   So the paper's 36 ms is unsubstantiated, and it is also not refuted: about two thirds of the compiled
   time has a cause on our side.
5. **The gap moves strongly with the machine** (section 6; 46 machine points, each a full recompile).
   The paper's runtime responds only to cycle time and reaction time. The compiled runtime responds weakly
   to reaction time and strongly to numbers the paper never states.
   - Reaction time 1 → 10 → 100 µs: the paper goes 2.7 → 5.4 → 32.3 h, the compiled program 22.9 → 23.9
     → 34.9 d. The gap is 202, 106 and 26.
   - Route latency 10 → 100 → 1,000 ns: compiled 41.0 → 23.9 → 34.7 d (non-monotone).
   - Magic-state latency 13.5 → 135 → 270 µs: compiled 21.8 → 23.9 → 28.3 d; the paper does not move.
   - Routing bandwidth × 10 → × 1 → × 0.1: compiled 21.9 → 23.9 → 43.6 d; the paper does not move.
   - Frame-update time 10 → 40 → 400 ns: compiled 23.2 → 23.9 → 32.9 d; the paper has no such term.
   - Cycle time (all primitive times × 2) moves both sides alike: the gap stays at 105.
   - 18 of the 46 points cannot keep the program's idle data alive at the listing's round (section 6.2).
     Every machine below the idle board's demand (about 6.7 M gates in flight, 9,500 decoders,
     0.74 TB/s of syndrome data for our 9,493 data blocks) is one of them; its compiled figure is not a
     run time.
   - The paper-literal machine (1 µs round, every block decoded in 10 µs) gives 20.5 d, a gap of 98.
   - Our most optimistic machine gives 16.1 d. No machine tried brings the compiled figure within a
     factor of 75 of the paper's 5.05 h.
6. **At 23.94 days, distance 27 no longer protects the computation.** The paper's error law gives 17 to
   19 expected logical failures per run at our duration, against 0.18 at the paper's 5.05 h. A consistent
   estimate needs distance 31 to 33, which enlarges the machine and lengthens every merge. This coupling
   is not in our figure (section 4.3).
7. **Our own figure has eight unestablished points** (section 7). The three largest: the VM does not
   admit the listing; its peak qubit count is unknown; and idle-block maintenance is charged no routing,
   while active rounds are.

## 2. What was installed

| Item | Value |
|---|---|
| Stage folder | `FormalRV/Audit/GidneyEkera2021/GE2021.sysprog/`: header, 66 gadget files, `main.sysprog`, and the build list `sources` |
| Source of the text | `compiler/_scratch/sysc/LR32y.sysprog`, the staged compiler's listing of 2026-10-01 (formalrv-11) |
| Split | `scripts/program_sources.py split`; the join equals the source file (md5 `92ab19f378c4e4caf15d309a31ae6be3`, 6,822,722 bytes) |
| Provenance check | Recompiled today from the installed `GE2021.qppm` with `compiler/_build/default/bin`: the `.qec` (sha1 `e8ac98e7…`) and the `.sysprog` (sha1 `058518c6…`) are byte-identical to the previous agent's files |
| Program bound | 2,068,287,318,102,587 ns = 574.524 h = 23.939 d: the listing's declared span evaluated by `Tools/sysprog_span.py` at `Inputs/RuntimeGap/execution.inputs` |
| Checks printed by the compiler | C2: 1,456 helper checks, 115 merges, 0 unverified; C4: 67 units; C6: 1,097 segments |
| `#` comments in the listing | none |
| `scripts/check_audit_layout.py` | one failure, unrelated to this folder: `FormalRV/Examples/Shor/Shor_LP2.qppm` is missing for `FormalRV.Audit.CompilationApproximation_2026_09_05.StructuralNparHCorpus` |

**The `.qec` in the audit folder is not the `.qec` behind this listing.** The installed `GE2021.qec`
(1,042,200 bytes) is the plain lowering: T magic states, no AutoCCZ, no synthesized-rotation gadgets, no
carried `requires`. The listing is compiled from the same `.qppm` with the optional passes of section 9,
which give a 915,930-byte `.qec` with AutoCCZ states. The owner may want that `.qec` installed, so that the
folder's stages chain.

## 3. Which paper number to compare against

The paper carries two estimates and says so (`tex:929-932`, "we have been sloppily rounding quantities up").

| Quantity | Section-2 walk-through | Script (behind the title and the section-3 table) |
|---|---|---|
| Level-1 / level-2 distance | 17 / 27 | 15 / 27 |
| Board | 226 × 63 tiles, about 23 M qubits (`tex:911`, `tex:927`) | 198 × 62 tiles, 19,248,768 qubits, printed as 20 M |
| One lookup addition | 37 ms (`tex:875`) | 35.90 ms = 21.23 addition + 13.81 lookup + 0.86 unlookup |
| One run | "approximately 7 hours" (`tex:888`) | 5.046 h (505,965 lookup additions) |
| Retry risk | 27% topological (`tex:913`), 6.4% distillation (`tex:895`, quoted from another paper's spreadsheet) | 31.0% = 17.7% topological, 14.7% distillation, 0.77% approximation, 1% post-processing |
| Expected time with retries | "roughly 1.4 times" (`tex:917`), so about 10 h | 7.31 h (the table prints 0.31 days; the title rounds to 8 hours) |

This report compares per run, against the script's **5.05 h** and **35.9 ms**: our bound is per run, and
the script is what the paper's table reports. Against 7 h the ratio is 82, against 8 h it is 72. Earlier
reports of ours used 5.2 h, 7 h, 8 h and 37 ms in different places.

Our machine `Inputs/RuntimeGap/paper_route100.machine` is the section-2 board (226 × 63 × 1,568 =
22,325,184 qubits, 28 factories), not the script's 19.25 M board.

## 4. Gap map

Classes: **P** the paper asserts or omits; **M** our modelling choice (a machine number or rule of ours);
**C** our compiler or checker; **S** our source program; **O** open.

### 4.1 Time

| # | Gap | Class | Size | Evidence |
|---|---|---|---|---|
| T1 | Lookup at d/2 cycles per table entry through "double-access hallways": a to-scale figure and a citation, no circuit for two concurrent merges on one output row | P | 13.8 of the paper's 35.9 ms; our floor is 55 ms without the doubling and 38.5 ms with it | `tex:785-787`, `tex:870`; `py:308-309` |
| T2 | Unary-iteration nodes: 1,023 AND computations (each a magic state) and 1,023 uncomputations per lookup. The paper times each node at 13.5 µs with no reaction term | P for the missing schedule; C for most of the size (T16, T17) | compiled 956 µs per node, 0.98 s per lookup addition, 24% of the program | `tex:594`; `py:292`, `py:309`; `L:18935-20870` |
| T3 | Lookup leaves: each of 1,024 entries writes up to 2,048 output bits through one multi-target merge. The paper has no time term for it | P for the missing term; M for our cat-state product measurement; C for T15 | compiled 1.96 ms per leaf, 2.0 s per lookup addition | `tex:797`; `L:20871-21113` |
| T4 | Reaction-limited adder: one reaction time per Toffoli, Cliffords free, AutoCCZ states delivered on time. The layout is figures and a citation to another paper | P for the claim; C for the pitch (T16) and for the factor 2 (T19) | paper 21.2 ms; compiled 0.38 s per piece, 0.77 s for the two | `tex:782`, `tex:872-873`; `py:307`; `L:29351`, `L:34377` |
| T5 | Reaction time is one constant, 10 µs; no decoder count, bandwidth or queueing | P for the missing decoder model; M for our sizes | our decode times: 10 µs for small records, 37 µs for one block's 27 rounds, 64 µs for two blocks, from our `decoder_bandwidth` of 728 bits/µs | `tex:75`, `tex:1817-1818`; `py:71` |
| T6 | Routing. Address qubits: undiscussed, "negligible cost". Data in the lookup and adder: charged as area (eight routing rows, hallways, factory gaps) and drawn, with no time term | P | every compiled round carries a 100 ns route; the leaves' member extraction is bound by routing bandwidth (0.40 s per lookup addition) | `tex:786`, `tex:804`, `tex:1029-1031` |
| T7 | Row rearrangement between the lookup and addition layouts, twice per lookup addition. The text folds it into "approximately 1 millisecond" without a derivation; the script has no term | P | not compiled either: our layout is logical and moves no rows | `tex:785-790`, `tex:874`; `py:306-310` |
| T8 | Measurement-based unlookup: 64 steps at d/2 cycles (0.86 ms) | P for the missing schedule and the uncharged classical fix-up latency; S and C for the size | compiled 0.29 s per lookup addition: our 1,024-cell parity grid at 190 µs per cell (0.19 s) and the power products (0.09 s) | `tex:595`, `tex:794`; `py:293`; `L:21115`, `L:34881` |
| T9 | Magic-state supply: 14 factories per piece give one CCZ per 9.64 µs against one consumed per 10 µs; no rejection, no buffer | P | 3.6% margin | `tex:799-800`; `py:240-241` |
| T10 | QFT rotations: "we ignore this cost" | P for the omission; S for the size | compiled 4.56 h. Our source has a coherent inverse QFT with 2,553,828 controlled rotations, of which 89,940 (distance at most 30) are synthesized and timed. The paper has about 3,029 classically controlled rotations | `tex:1014`; `L:34888`; `gIdealIQFTRead.prog:3-5` |
| T11 | Coset and runway preparation: "negligible" | P for the omission; S for the construction | compiled 0.89 h; 17.7 M Toffolis (0.65%) | `tex:1007-1008`; `L:35004-35005` |
| T12 | Integer windows: the script uses one global ceiling for the lookup-addition count | P | 506,616 against 505,965 (+0.13%) | `py:171-172` |
| T13 | Our round is 1,175 ns, not 1,000, because every two-qubit gate is routed (owner decision) | M | 1.175 on cycle-bound terms; 1.07 on the floor | `L:7-8` |
| T14 | Route latency (100 ns), routing bandwidth (2,834,944 qubits/µs), decoder bandwidth (728 bits/µs), decoder count, frame-update time (40 ns) and the split of the 1 µs cycle into primitive times are our numbers. The board derivation of 2026-09-26 gave a 1,000 ns route; 100 ns was chosen later and is near the minimum of our own sweep | M | section 6 | ledger 1079-1099 |
| T15 | Compiler pitch artifacts in the leaf. Every cat layer is charged 2,047 ns of stagger, twice the widest real layer (0.679 s). The fan-out has a 3 ns stagger from the scheduler's 512-trip search cap (0.170 s). 1 ns and 5 ns staggers add 0.067 s | C | 0.92 s charged per lookup addition, of which about 0.74 to 0.80 s is removable at the compiler's 1 ns pitch granularity | `L:20991-20992`, `L:21023`, `L:21055`, `L:21075`; `sysc_schedule.ml:1203-1204` |
| T16 | The magic state is requested inside the step that uses it. Both adder chain pitches are pinned to its arrival: MAJ pitch = 250 + magic latency − one 27-round preparation (exact at three machine points) | C (encapsulation rule) | measured: a 13.5 µs latency saves 0.36 s per lookup addition; a 270 µs latency adds 0.73 s | `L:27007`; sweep |
| T17 | A recursion step cannot overlap its children | C, admitted | the design document books the whole node term to it: 23% of the program | `docs/design/QEC_TO_SYS_PASSES.md` §4.6c |
| T18 | Worst-case charging: every table bit set, every guard taken, loops at their widest trip | C, conservative | power products hold 60 and 70 slots for 26 ANDs: about 0.05 s per lookup addition | `L:22394`, `L:22645`, `L:23792` |
| T19 | The two runway pieces add one after the other; the paper runs them in parallel | C or S | 0.38 s per lookup addition | `L:34921`; `tex:820` |
| T20 | Frame updates in a leaf are serial, 80 ns per target | C | 0.17 s per lookup addition | `L:21110-21113` |

### 4.2 Space

| # | Gap | Class | Size | Evidence |
|---|---|---|---|---|
| Q1 | "20 million" is 19.25 M rounded up; the section-2 board is 22.3 M. Routing rows: eight in the text, six in the script | P (disclosed) | 16% between the paper's two figures | `tex:804`, `tex:927`; `py:251` |
| Q2 | The script's board is a bounding-box formula. The text's board has to-scale figures placing registers, factories, hallways and the unary-iteration band. Exponent qubits and T factories are on neither | P | not quantified | `py:227-262`; `tex:816-860` |
| Q3 | Abstract logical qubits 3n + 0.002 n lg n = 6,189 undercounts the paper's own padding (228 pad qubits against 45) | P | 3%; does not reach the physical estimate | `tex:78` |
| Q4 | Our program holds a 3,030-wire exponent register for the whole run; the paper recycles O(lg n) exponent qubits | S | 9,493 logical qubits against 6,189 (1.53); 6,463 without the exponent register (1.04) | `main.spec.prog:62-63`; `tex:608` |
| Q5 | Peak physical qubits of the installed listing | O | not known. Data blocks are 6,920,397 qubits; with one maintenance ancilla set per block, 13.8 M | section 7 |
| Q6 | Factories in use at once | C, estimate | about 2 to 4 of the 28 declared, estimated from pitch ratios, not measured. The paper's 28 exist to feed two parallel reaction-limited adders | `L:29351`, `L:34377` |

### 4.3 Errors and success probability

| # | Gap | Class | Size | Evidence |
|---|---|---|---|---|
| E1 | The paper's error budget is tied to its runtime: topological error = idle cells × cycles × 10⁻¹⁵. At our duration (1.76 × 10¹² rounds) the same law gives 17 expected failures per run on the script's 9,728 cells, and about 19 on the section-2 board our machine declares. The paper's value is 0.18 | P's law applied to our time: O | d = 27 is insufficient at 23.94 d. At the same duration d = 31 gives about 0.17 and d = 33 about 0.017, before the longer merges are recompiled | `py:85-88`, `py:315-318` |
| E2 | The paper's d = 27 point has no slack in its own model: with the design fixed, the retry risk is 46% at a 10 µs cycle and 92% at a 100 µs reaction. The paper calls d = 27 "pushing the limits of feasibility" | P (disclosed) | section 6.1 | `tex:916`; script run |
| E3 | Post-processing success "above 99%" is cited from Ekerå and entered as an assumed 1% | P | ours: the exact part 1 − ehTail − 2⁻⁸ ≥ 0.99 is proved at a certified RSA-2048-shaped witness (numerically 0.99195). The artifact's bound is 0.99 − E − L, and the printed-spec theorem is not instantiated at RSA-2048 | `tex:490`; `py:287`; `Semantic/Validation/PaperPointRequires.lean:145-152` |
| E4 | Text and script disagree on the Ekerå–Håstad instance: the text needs p + q < 2^m, the script uses m = 1,023 | P (deferred to Ekerå's appendix A.2.1) | closed on our side by the A.2 offset reduction | `tex:479`, `tex:499-501`; `py:451-454` |
| E5 | Approximation error: 2√ε in the text, 4√ε in the script; 0.1% in the text's example, 0.77% at the reported point | P | ours: 2⁻⁸ = 0.39%, proved | `tex:757`; `py:175` |
| E6 | Distillation error: the text quotes 6.4% at level-1 distance 17; the script gives 0.54% there and 14.7% at the reported distance 15 | P | — | `tex:895`; script run |
| E7 | Our printed logical-noise term `(1 + pL)^(N_L) · (1 + pT)^(N_T) − 1` is vacuous at RSA-2048 | C | the location-based bound is proved but not printed, and is counted only for the readout component | ledger, logical-noise section |
| E8 | The resource point and the proved success point are different parameter points. `execution.inputs` has placeholder Ekerå–Håstad values, g = 3 and a 9,493-wire layout. The Lean point has g = 5, a certified witness N and a 46,608-wire layout | S | no effect on timing; the 0.99 bound is not stated at the resource inputs | `execution.inputs:22-34`; `PaperPointRequires.lean:53-62` |
| E9 | Our figure carries no retry term at all. The paper charges distillation and topological error to its retry risk | C | — | section 7, U6 |

### 4.4 What the paper does construct or charge

For fairness:
- the arithmetic decomposition and its closed-form counts (`tex:503-523`, `tex:698-731`);
- the runway fold circuit (`tex:611-633`) and the approximation bound (`tex:734-759`);
- the patch size, and the topological error charged over every non-factory cell for the whole run;
- the factory count and footprint for the reaction-limited rate, the AutoCCZ fix-up rows, the routing rows
  and hallways, all as area (`tex:786`, `tex:799-806`; `py:197-262`);
- to-scale layout figures and a row-over-time figure (`tex:765-777`, `tex:816-860`);
- a distillation error model and the retry accounting (`py:105-148`, `py:326-360`);
- a script that reproduces its table.

The authors call the estimate approximate (`tex:400-402`) and the address routing undiscussed.

## 5. Where the 23.94 days go

| Level | Span | Share |
|---|---|---|
| Program | 2,068,287,318,102,587 ns | 100% |
| Modular exponentiation: 506,616 lookup additions at 4,043,735,413 ns | 2,048,621,059,992,408 ns | 99.05% |
| Inverse QFT: 89,940 rotation sites, each one two-qubit and two one-qubit rotations, sequential | 16,418,234,331,985 ns = 4.56 h | 0.79% |
| Coset and runway preparation (two calls) | 3,207,582,865,818 ns = 0.89 h | 0.155% |
| Runway fold and unfold | 40,426,342,416 ns | 0.002% |

The ratio 114 is 112.6 (one lookup addition: 4.044 s against 35.9 ms) × 1.010 (QFT and preparation) ×
1.001 (the lookup-addition count, T12).

One lookup addition:

| Component | Compiled | Paper | What sets the compiled time |
|---|---|---|---|
| Lookup, 1,023 unary-iteration nodes × 956 µs | 0.978 s | 13.8 ms for the whole lookup | per node: the 135 µs magic latency, three 27-round merges, 37 µs decodes, then the uncomputation |
| Lookup, 1,024 leaves × 1.959 ms | 2.006 s | | per leaf: 27 cat rounds of 38.9 µs, member extraction, decode input, frame updates |
| Addition, two pieces in sequence | 0.765 s | 21.2 ms | MAJ pitch 102.5 µs, UMA pitch 257 µs, both pinned to the magic-state arrival (T16) |
| Unlookup | 0.293 s | 0.86 ms | 1,024 cells × 190 µs; power products |
| Window copies | 0.0015 s | 0 | |

The same 4.044 s by cause. The sizes come from the listing's terms and, where marked, from the sweep. They
are not strictly additive (T16 and T19 overlap in the adder).

| Cause | Size | Class |
|---|---|---|
| Floor: 1,024 × 27 × 1,175 ns + 2 × 1,061 × 10 µs + about 1 ms | 0.055 s | P and M (T1, T13) |
| Compiler pitch artifacts in the leaf (T15) | 0.92 s | C |
| Pieces added in sequence (T19) | 0.38 s | C or S |
| Magic state requested inside the step (T16); measured at a 13.5 µs latency | 0.36 s | C |
| Serial frame updates (T20) | 0.17 s | C |
| Worst-case slots (T18) | 0.05 s | C |
| Member extraction bound by our routing bandwidth; halving the bandwidth adds 0.35 s (measured) | 0.40 s | M |
| Decode input at our 728 bits/µs; a tenfold bandwidth saves 0.39 s (measured) | 0.39 s | M |
| Remainder | about 1.3 to 1.4 s | open |

The remainder is the nodes' surgery, decoding and uncomputation (about 0.8 s), the leaves' fixed parts
(about 0.4 s) and the unlookup. The design document books the node term to T17, an admitted compiler
limitation.

**What the floor is.** The 55 ms is assembled by hand: every lookup entry one d-round merge, every adder
Toffoli one 10 µs decode. No schedule that reaches it has been exhibited, by the paper or by us. With the
compiler's own decode convention (37 µs for a block's 27 rounds at 728 bits/µs) the adder term alone would
be about 79 ms. We know of no rule of our machine model that excludes a schedule near the floor.

**Whose is the remainder.** Our earlier records disagree: the consolidation note (2026-09-30 entry) called
everything above 1.4 × 1.06 "our schedule"; the attribution report assigned 88× of 110× to the paper. The
numbers above support neither extreme:
- The paper states timings for a schedule it does not give. Under the audit rule the compiled cost of what
  it does give is the finding, and the 36 ms is unsubstantiated.
- About two thirds of the compiled time has an identified cause on our side, and the best machine we
  tried still leaves 2.7 s per lookup addition. Our compiler therefore cannot say what a faithful schedule
  of the paper's operations costs to better than a factor of several.

The owner should decide which wording the project uses. This report's wording is: unsubstantiated by the
paper, not refuted by us.

## 6. Sensitivity to the machine

### 6.1 The paper's own model

From the paper's script with only the machine inputs changed (parameterized copy in
`compiler/_scratch/ge2021-gaps-20261002/papermodel`; it reproduces the printed table row at the defaults).

At the paper's design (d = 27, windows 5/5): **hours per run = 0.298 × reaction [µs] + 2.062 × cycle [µs]**.
At the defaults, 59% of the runtime is reaction-bound and 41% cycle-bound.

| Machine | Paper's design held fixed | | | Paper's optimizer re-run | | |
|---|---|---|---|---|---|---|
| cycle / reaction (µs) | hours per run | M qubits | retry risk | hours per run | M qubits | retry risk |
| 1 / 10 (paper) | 5.05 | 19.2 | 31% | 5.05 | 19.2 | 31% |
| 1.175 / 10 (our round) | 5.41 | 20.9 | 31% | 5.29 | 23.5 | 20% |
| 2 / 10 | 7.11 | 29.0 | 31% | 10.2 | 24.8 | 4% |
| 10 / 10 | 23.6 | 104.6 | 46% | 17.7 | 63.2 | 17% |
| 100 / 10 | 209 | 948 | 100% | 101 | 666 | 9% |
| 1 / 1 | 2.36 | 104.6 | 46% | 1.77 | 63.2 | 17% |
| 1 / 20 | 8.03 | 15.9 | 37% | 5.31 | 26.8 | 4% |
| 1 / 100 | 31.9 | 12.9 | 92% | 16.6 | 17.4 | 7% |
| 10 / 100 (both × 10) | 50.5 | 19.2 | 31% | 50.5 | 19.2 | 31% |

Gate error rate, optimizer re-run at 1 µs / 10 µs: 10⁻⁴ gives d = 13, 5.3 M qubits, 2.5 h; 5 × 10⁻⁴ gives
d = 21, 12.6 M, 4.6 h; 2 × 10⁻³ gives d = 41, 39.8 M, 9.0 h; 3 × 10⁻³ has no feasible point on the paper's
grid.

What this shows:
- The paper's qubit count depends on the ratio cycle ÷ reaction. The model buys
  ⌈depth · d · cycle ÷ (2 · reaction)⌉ factory pairs per piece (depth 5 at every point above) so that the
  adder always runs at one Toffoli per reaction time (`py:240-241`). A slower cycle at a fixed reaction
  time appears as more factories, not as a slower adder.
- The model never limits time by factory throughput, routing or decoders. Its sensitivity to every machine
  parameter other than cycle, reaction and gate error is zero.
- The lookup is timed at d/2 cycles per entry even where that is shorter than the reaction time.
- The paper does not sweep cycle or reaction time; both are constants in the script (`py:71-72`). Its one
  sentence on cycle time ("5× more optimistic will reduce the expected volume by a corresponding factor
  of 5", `tex:374`) holds only if the reaction time scales with it.

### 6.2 The compiled program

Each row is a full recompile of the same `.qec` on a changed machine, with the gadget contracts'
capacities changed to match, evaluated at the same inputs.

"Paper at this machine" maps the machine to the paper's two inputs with the paper's design held fixed:
cycle = our compiled round, reaction = `decoder_latency_ns`. The mapping is ours. The paper has no image
for the other fields. In particular, its magic-state time is 5 d cycles, while our `magic_state_latency_ns`
is an independent field. "Gap" is compiled ÷ paper-at-this-machine; the last column divides by the fixed
5.05 h.

| Point | Change from the baseline | Idle data kept alive at the listing's round? | Round | Compiled | vs baseline | Per lookup addition | Paper at this machine | Gap | Gap vs 5.05 h |
|---|---|---|---|---|---|---|---|---|---|
| route_1 | route 1 ns | OK | | refused: C6: qubit_routing_bandwidth load 3644000 at t=203320 exceeds the machine's 2834944 | | | | | |
| route_10 | route 10 ns | OK | 1,085 ns | 41.00 d | +71.3% | 6.956 s | 5.22 h | 188 | 195 |
| route_30 | route 30 ns | OK | 1,105 ns | 27.63 d | +15.4% | 4.675 s | 5.26 h | 126 | 131 |
| **baseline** | none | OK | 1,175 ns | 23.94 d | +0.0% | 4.044 s | 5.41 h | 106 | 114 |
| route_300 | route 300 ns | OK | 1,375 ns | 25.04 d | +4.6% | 4.227 s | 5.82 h | 103 | 119 |
| route_1000 | route 1,000 ns | OK | 2,075 ns | 34.71 d | +45.0% | 5.856 s | 7.26 h | 115 | 165 |
| route10_bw_x10 | routing bandwidth × 10; route 10 ns | OK | 1,085 ns | 22.65 d | -5.4% | 3.826 s | 5.22 h | 104 | 108 |
| routebw_x0.25 | routing bandwidth × 0.25 | OK | 1,175 ns | 30.09 d | +25.7% | 5.093 s | 5.41 h | 134 | 143 |
| routebw_x0.5 | routing bandwidth × 0.5 | OK | 1,175 ns | 25.99 d | +8.6% | 4.393 s | 5.41 h | 115 | 124 |
| routebw_x2 | routing bandwidth × 2 | OK | 1,175 ns | 22.91 d | -4.3% | 3.869 s | 5.41 h | 102 | 109 |
| routebw_x10 | routing bandwidth × 10 | OK | 1,175 ns | 21.90 d | -8.5% | 3.696 s | 5.41 h | 97 | 104 |
| declat_1000 | decoder latency 1,000 ns | OK | 1,175 ns | 22.89 d | -4.4% | 3.867 s | 2.72 h | 202 | 109 |
| declat_100000 | decoder latency 100,000 ns | OK | 1,175 ns | 34.91 d | +45.8% | 5.883 s | 32.26 h | 26 | 166 |
| decbw_x0.5 | decoder bandwidth 364 | **NO**: decoders | 1,175 ns | 26.67 d (active schedule only) | +11.4% | 4.505 s | 5.41 h | n/a | n/a |
| decbw_2000 | decoder bandwidth 2,000 | OK | 1,175 ns | 21.76 d | -9.1% | 3.678 s | 5.41 h | 97 | 104 |
| decbw_x10 | decoder bandwidth 7,280 | OK | 1,175 ns | 21.64 d | -9.6% | 3.657 s | 5.41 h | 96 | 103 |
| decoders_2000 | decoders 2,000 | **NO**: decoders | 1,175 ns | 24.11 d (active schedule only) | +0.7% | 4.073 s | 5.41 h | n/a | n/a |
| magic_13500 | magic latency 13,500 ns | OK | 1,175 ns | 21.81 d | -8.9% | 3.688 s | 5.41 h | 97 | 104 |
| magic_67500 | magic latency 67,500 ns | OK | 1,175 ns | 22.18 d | -7.3% | 3.750 s | 5.41 h | 98 | 106 |
| magic_270000 | magic latency 270,000 ns | OK | 1,175 ns | 28.27 d | +18.1% | 4.771 s | 5.41 h | 125 | 134 |
| factories_1 | factories 1 | OK | 1,175 ns | 29.09 d | +21.5% | 4.915 s | 5.41 h | 129 | 138 |
| factories_14 | factories 14 | OK | 1,175 ns | 23.94 d | +0.0% | 4.044 s | 5.41 h | 106 | 114 |
| gates_x0.5 | 1q gate 12 ns; 2q gate 25 ns; measure 275 ns; reset 125 ns | **NO**: decoders | 637 ns | 19.63 d (active schedule only) | -18.0% | 3.317 s | 4.30 h | n/a | n/a |
| gates_x2 | 1q gate 50 ns; 2q gate 100 ns; measure 1,100 ns; reset 500 ns | OK | 2,250 ns | 33.24 d | +38.8% | 5.612 s | 7.62 h | 105 | 158 |
| frame_10 | frame update 10 ns | OK | 1,175 ns | 23.19 d | -3.1% | 3.916 s | 5.41 h | 103 | 110 |
| frame_400 | frame update 400 ns | OK | 1,175 ns | 32.93 d | +37.6% | 5.577 s | 5.41 h | 146 | 157 |
| board_half | parallel gates × 0.5; classical bandwidth × 0.5; ancilla bandwidth × 0.5 | VM rule only: ancilla bandwidth, classical bandwidth, parallel gates | 1,175 ns | 23.94 d | +0.0% | 4.044 s | 5.41 h | 106 | 114 |
| paper_literal | decoder bandwidth 7,280; classical bandwidth × 1.5; measure 375 ns | OK | 1,000 ns | 20.50 d | -14.3% | 3.465 s | 5.05 h | 98 | 98 |
| joint_x2 | decoder bandwidth 364; 1q gate 50 ns; 2q gate 100 ns; measure 1,100 ns; reset 500 ns; route 200 ns; decoder latency 20,000 ns; magic latency 270,000 ns; frame update 80 ns | OK | 2,350 ns | 41.17 d | +72.0% | 6.944 s | 10.81 h | 91 | 196 |
| optimistic | decoder bandwidth 7,280; routing bandwidth × 10; decoder latency 1,000 ns; magic latency 13,500 ns; frame update 10 ns | OK | 1,175 ns | 16.08 d | -32.8% | 2.718 s | 2.72 h | 142 | 76 |
| pessimistic | decoder bandwidth 364; route 1,000 ns; decoder latency 100,000 ns; magic latency 270,000 ns | OK | 2,075 ns | 47.66 d | +99.1% | 8.028 s | 34.12 h | 34 | 227 |
| all_caps_x0.1 | parallel gates × 0.1; decoders 1,424; classical bandwidth × 0.1; routing bandwidth × 0.0999999; ancilla bandwidth × 0.1 | **NO**: ancilla bandwidth, classical bandwidth, decoders, parallel gates | 1,175 ns | 43.87 d (active schedule only) | +83.2% | 7.441 s | 5.41 h | n/a | n/a |
| ancbw_x0.02 | ancilla bandwidth × 0.02 | **NO**: ancilla bandwidth | 1,175 ns | 23.94 d (active schedule only) | +0.0% | 4.044 s | 5.41 h | n/a | n/a |
| ancbw_x0.1 | ancilla bandwidth × 0.1 | **NO**: ancilla bandwidth | 1,175 ns | 23.94 d (active schedule only) | +0.0% | 4.044 s | 5.41 h | n/a | n/a |
| ancbw_x0.5 | ancilla bandwidth × 0.5 | VM rule only: ancilla bandwidth | 1,175 ns | 23.94 d | +0.0% | 4.044 s | 5.41 h | 106 | 114 |
| classbw_100GBps | classical bandwidth × 0.0385904 | **NO**: classical bandwidth | 1,175 ns | 24.45 d (active schedule only) | +2.1% | 4.131 s | 5.41 h | n/a | n/a |
| classbw_10GBps | classical bandwidth × 0.00385904 | **NO**: classical bandwidth | | refused: one operation demands 174720 of classical_data_bandwidth, above the machine's 80000 | | | | | |
| classbw_1GBps | classical bandwidth × 0.000385904 | **NO**: classical bandwidth | | refused: one operation demands 174720 of classical_data_bandwidth, above the machine's 8000 | | | | | |
| classbw_x0.02 | classical bandwidth × 0.02 | **NO**: classical bandwidth | 1,175 ns | 29.92 d (active schedule only) | +25.0% | 5.057 s | 5.41 h | n/a | n/a |
| classbw_x0.1 | classical bandwidth × 0.1 | **NO**: classical bandwidth | 1,175 ns | 24.04 d (active schedule only) | +0.4% | 4.061 s | 5.41 h | n/a | n/a |
| decoders_x0.02 | decoders 285 | **NO**: decoders | 1,175 ns | 30.72 d (active schedule only) | +28.3% | 5.192 s | 5.41 h | n/a | n/a |
| decoders_x0.1 | decoders 1,424 | **NO**: decoders | 1,175 ns | 24.20 d (active schedule only) | +1.1% | 4.088 s | 5.41 h | n/a | n/a |
| pargates_125000 | parallel gates × 0.0120595 | **NO**: parallel gates | 1,175 ns | 29.09 d (active schedule only) | +21.5% | 4.916 s | 5.41 h | n/a | n/a |
| pargates_500000 | parallel gates × 0.048238 | **NO**: parallel gates | 1,175 ns | 23.94 d (active schedule only) | +0.0% | 4.044 s | 5.41 h | n/a | n/a |
| pargates_x0.001 | parallel gates × 0.000999975 | **NO**: parallel gates | | refused: one operation demands 87360 of max_parallel_gates, above the machine's 10365 | | | | | |
| pargates_x0.02 | parallel gates × 0.02 | **NO**: parallel gates | 1,175 ns | 29.09 d (active schedule only) | +21.5% | 4.915 s | 5.41 h | n/a | n/a |
| pargates_x0.1 | parallel gates × 0.1 | **NO**: parallel gates | 1,175 ns | 23.94 d (active schedule only) | +0.0% | 4.044 s | 5.41 h | n/a | n/a |
| routebw_x0.1 | routing bandwidth × 0.0999999 | OK | 1,175 ns | 43.61 d | +82.2% | 7.397 s | 5.41 h | 194 | 207 |

Not yet compiled: none.

**Which rows are run times.** The column "Idle data kept alive" is the static admission check
(`scripts/machine_admission/admission.py`): can the machine keep the program's 9,493 data blocks alive
(one syndrome round per block per round time) at the listing's own round, with the capacity that is
left? The compiler does not schedule idle maintenance, so it compiles machines that fail this check. For
those rows the compiled figure describes the active schedule of a machine that cannot run the program at
that round; the gap columns are left empty. 18 of the 46 sweep points fail it. Most fail because a capacity
was cut below the idle board's own demand (parallel gates, decoders, classical or ancilla bandwidth);
`gates_x0.5` fails because a 637 ns round is faster than its 14,238 decoders can keep up with (they keep
up at 667 ns or slower).

Eleven planned points were dropped to save time: decoder count × 0.5 and × 2, factories 56 and 112,
primitive times × 10, decoder bandwidth × 0.1, three single-capacity points now covered by one joint
point, and `qubits` 20 M and × 2. The `qubits` field is not enforced by the compile for this program
(section 7, U2), so a 20 M machine would change three printed lines of the listing and not the bound.
That statement is read from the compiler source and is not tested by the sweep.

Readings:
- **Reaction time.** The compiled program is nearly insensitive below 10 µs (−4% at 1 µs) and gains 46%
  at 100 µs. The paper's model is linear in it. The gap therefore falls from 202 to 26 as the control
  system slows. The paper's headline is most exposed on fast-control machines, where its adder term
  vanishes and ours does not.
- **Route latency** is non-monotone. A shorter route shortens each round slightly, but a route's bandwidth
  demand is qubits ÷ latency. At 100 ns at most 194 rounds can be routed at once (the schedule overlaps
  168); at 10 ns at most 19. Our 100 ns choice is near the minimum.
- **Magic-state latency** acts through the adder and the unary-iteration nodes (T16). Below about 67 µs
  the steps become merge-bound and the gain saturates.
- **Decoder bandwidth** × 10 saves 9.6%. By the decode rule it should saturate in steps: 1,966 bits/µs for
  one block's rounds, 3,932 for two blocks, about 5,533 for a leaf's cat record.
- **Factories.** 14 instead of 28 changes nothing, to the nanosecond. The schedule never uses them.
- **The +21.5% step is one magic state in flight.** One factory, 125,000 or 207,305 parallel gates, and
  285 decoders all give 29.09 d (decoders: 30.72 d, with slower decodes on top). Each machine leaves room
  for only one AutoCCZ request at a time: a request holds 120,120 gates and 165 decoders for 135 µs. The
  adder's MAJ and UMA trips can then no longer overlap: their pitch becomes the whole trip, 340.8 µs and
  429.5 µs instead of 102.5 µs and 256.9 µs. That is 0.872 s per lookup addition (measured: 0.871 s).
  At 500,000 gates (four requests) the step is gone. The schedule needs exactly two requests in flight.
- **Scaling every time by 2** (`joint_x2`) gives 1.72, not 2. The model is not homogeneous in time: the
  scheduler's pitches are integer nanoseconds, and capacities stated per microsecond do not scale.
- **Paper-literal machine** (measure 375 ns, so a 1,000 ns round; every block decoded within 10 µs):
  20.50 d, a gap of 98.
- **Optimistic machine** (routing bandwidth × 10, magic 13.5 µs, decoder latency 1 µs, decoder bandwidth
  × 10, frame update 10 ns): 16.08 d, or 2.72 s per lookup addition.

### 6.3 Which parameter moves which side

| Parameter | Paper's runtime | Compiled runtime (measured) | Gap |
|---|---|---|---|
| Reaction time (decoder latency) | linear, 59% share | −4% at × 0.1, +46% at × 10 | 202 → 106 → 26 |
| Route latency | none beyond the round | +71% at 10 ns, +45% at 1,000 ns | 103 to 188 |
| Routing bandwidth | none | −8.5% at × 10, +8.6% at × 0.5, +26% at × 0.25, +82% at × 0.1 | 97 → 106 → 194 |
| Magic-state latency | none in time (it sets the factory count) | −9% at × 0.1, +18% at × 2 | 97 to 125 |
| Decoder bandwidth | none | −9.1% at 2,000 bits/µs, −9.6% at × 10; × 0.5 cannot keep the idle data alive | 106 → 96 |
| Factory count | none in time | 0 at × 0.5, +21.5% at 1 factory | 106 → 129 |
| Cycle time (all primitive times) | linear, 41% share | +39% at × 2; × 0.5 outruns the decoders | 105 (flat) |
| Frame-update time | none | −3.1% at 10 ns, +38% at 400 ns | 103 → 146 |
| Decoder count, parallel gates, classical and ancilla bandwidth | none | none above the idle board's demand; below it the machine cannot run (section 6.2) | not a run time |
| Gate error rate / distance | sets d, then the cycle-bound terms | not a machine field: needs a recompile from `.qppm` at another distance | not swept |

### 6.4 What the paper's own design demands from the system

These figures follow from the paper's board, distance and cycle alone. They do not depend on our
compilation and would hold for a schedule exactly as the authors intend. The paper states none of them.

| System quantity | Value implied by the paper's design | How it is obtained |
|---|---|---|
| Syndrome data produced | 8.9 × 10⁶ bits/µs = **1.1 TB per second** on the script's board; 10.4 × 10⁶ bits/µs = 1.3 TB/s on the section-2 board | tiles × 728 stabilizer outcomes per tile per 1 µs cycle (12,276 or 14,238 tiles, d = 27) |
| Syndrome data per run | about 20 PB in the paper's 5.05 h | rate × 18,166 s. At our 23.94 d it would be 2.7 EB |
| Decoders running in real time | about 12,000 to 14,000 streams, each 91 MB/s, for the whole run | one stream per tile. A decoder slower than its stream builds an unbounded backlog |
| Decode inside the reaction time | a merge's window of 27 rounds is 19,656 bits per block. In 10 µs that is ten rounds of data: the reaction time is shorter than one code distance of rounds | `tex:1817-1818` defines reaction time to include "collect and error-correct" |
| Physical two-qubit gates | about 4 × 10⁷ per microsecond, 4 × 10¹³ per second | 2,808 CNOTs per tile per round in our compiled round |
| Readouts and resets | 10 million of each per microsecond | 728 per tile per cycle |
| Classical tables | 133 GB of table data, 2.2 Mbit delivered every 36 ms | 506,616 tables × 1,024 entries × 2,048 bits |
| Fix-up table on the critical path | 1,024 parities over 2,048 fresh outcomes, once per lookup addition, inside the 0.86 ms the paper gives the unlookup | `tex:595`; never discussed |
| Magic states | one CCZ per 10 µs per piece, 2.7 × 10⁹ in total, from 28 factories with a 3.6% supply margin and no rejection | `tex:799-800` |

Our machine file sets each capacity to exactly this idle demand (ledger 1079-1094): 10,365,264 parallel
gates, 14,238 decoders, 20,730,528 bits/µs as the VM charges readouts, 41,461,056 ancilla qubits/µs. Any
machine with less cannot keep its own data alive, whatever the algorithm does. That is a feasibility
threshold, not a slowdown.

What the sweep can and cannot say about these limits today:
- It measures slowdowns of the **active** schedule: the surgery, decoding and routing the program adds on
  top of the idle board. Those results are in section 6.2.
- It does not yet test the idle threshold. Idle maintenance is a reservation checked by the VM, not part
  of the compiled schedule (section 7, U4), and the VM does not admit this listing (U1). A compile on a
  machine with a tenth of the classical bandwidth can therefore succeed although the machine could not
  run.
- The capacity-tightening points (decoders, classical bandwidth, parallel gates, ancilla bandwidth and
  routing bandwidth at × 0.1 and × 0.02) are in section 6.2. Above the idle demand the active schedule is
  insensitive to parallel gates, classical and ancilla bandwidth; below it the machine cannot run. The
  active schedule alone binds at about 200,000 to 500,000 gates in flight and at a few hundred decoders.

### 6.5 A sound floor: what a finite syndrome link does to the paper's own estimate

This bound needs no compilation and no schedule. Premises, all from the paper's design: every tile's
stabilizers are measured every cycle; the outcomes cross a link (or reach decoders) of total capacity
x times the board's stream of 1.1 TB/s; a CCZ factory takes 135 cycles; there are 28 factories; the run
needs 2.698 × 10⁹ CCZ states.

A machine that cannot carry the stream at 1 µs per cycle must stretch its cycle to 1/x µs. The factories
then deliver 28 states per 135/x µs, so

**T ≥ 2.698 × 10⁹ × 135 µs ÷ (28 · x) = 3.61 h ÷ x.**

| Syndrome link (or total decoder throughput) | x | Floor on the paper's run | ÷ 5.05 h |
|---|---|---|---|
| 1.1 TB/s (the implicit assumption) | 1 | 3.6 h (the paper's 5.05 h is above it) | 1 |
| 100 GB/s | 0.09 | 40 h | 8 |
| 10 GB/s | 0.009 | 17 d | 80 |
| 1 GB/s | 0.0009 | 168 d | 800 |

Cautions for anyone quoting these rows:
- The bound counts only magic-state supply. Idle rounds are not a fixed volume: on a slower cycle the
  reaction-bound adder idles for fewer rounds, so "total syndrome data ÷ bandwidth" is not a valid floor.
  An earlier draft of this section used it.
- "One link" is our reading of an aggregate capacity. With a decoder local to each tile the same number is
  the total of local wiring.
- A stretched cycle is charitable to the paper. Its error law is per round, so the bound assumes idle
  physical qubits do not decohere during a millisecond-long cycle. On real hardware the design would not
  run slower; it would not run.
- The gap grows as fast as one lowers the capacity. The finding is the unstated requirement and this
  curve; a single chosen point is not a finding.

Compiled at absolute classical bandwidths (the active schedule only; idle maintenance is not charged at
compile time, section 7 U4):

| Classical bandwidth | Result |
|---|---|
| 1 GB/s (8,000 bits/µs) | refused: "one operation demands 174720 of classical_data_bandwidth, above the machine's 8000". The operation is one magic-state factory request (120 tiles of syndrome data, 21.8 GB/s) |
| 10 GB/s | refused, same operation |
| 100 GB/s | compiles: 24.45 d, +2.1% over the baseline |

So on our model a single factory already needs more than 10 GB/s, and the active schedule is nearly
unaffected at 100 GB/s. But the 100 GB/s machine cannot run: its link is below the idle stream of our own
9,493 data blocks (5.9 × 10⁶ bits/µs = 0.74 TB/s). The same holds for the sweep points with classical
bandwidth × 0.1, decoders × 0.1 and parallel gates × 0.1. Their compiled figures show only how the active
schedule reacts. The idle check is now made for every point by the admission calculator (section 6.2).

### 6.6 Classical memory

**What is modelled today: nothing.** The machine has no storage field, the compiler has no storage
service, and the VM's `memory` is live physical qubits. Classical bits are charged only as a rate while
they move. A syndrome band that waits for a free decoder waits at no cost and without bound, so limited
decoder throughput appears only as later start times, never as backlog. An earlier scratch VM fork with a
`classical_memory` capacity exists (owner decisions of 2026-09-29, PBC lane); it was never installed and
never run on GE2021.

**What the run must store** (exact counts; the paper states none of them):

| Item | Paper's design | Our program |
|---|---|---|
| Lookup tables, if stored | 133 GB (505,965 tables × 1,024 entries × 2,048 bits) | 133 GB, and the same again for the unlookup's coefficient form |
| Lookup tables, if generated per lookup addition | one entry at a time; a classical computation the paper never mentions | same |
| Measurement records kept to the end | about 5 kbit (exponent readouts, final register) | 5,155 bits |
| Measurement records per lookup addition | a few kbit | 3,123 source records; the 1.58 × 10⁹ record slots are an address space, not a requirement |
| Syndrome buffer | 1.1 MB per buffered round on the 12,276-tile board; 30 MB for a window of d rounds (the window is our assumption) | 0.86 MB per round for 9,493 data blocks |
| Pauli frame | under 6 MB | under 6 MB |

**Reading.** Memory size is not where the paper's estimate breaks: tens of megabytes of working set plus
tables. Memory matters as the buffer between the syndrome stream and the decoders. If decoding capacity S
is below the stream A, no finite memory completes a feed-forward computation; the buffer overflows no
later than M ÷ (A − S), and the wait before each dependent step grows geometrically (Terhal 2015). So
classical memory is the quantity that turns "decoders too slow" from a later start time into a refusal.

**Installed 2026-10-02** (owner decision; not committed): optional machine fields `classical_memory`
(bits) and `decoder_window_rounds`, accepted and printed by the compilers and the Python readers; in the
OCaml VM, records are charged from write to last read, syndrome until its decode, a window buffer per
maintained block, and 2 bits of Pauli frame per live qubit, with refusal `CLASSICAL_MEMORY_NOT_ADMITTED`
naming the peak; and the static admission calculator `scripts/machine_admission/admission.py`. Machines
that declare nothing give byte-identical outputs (591 VM programs; the staged corpus). The two Lean
readers of the machine block are not yet updated. Static classical memory of our program is 26.8 MB
(window buffer, frame, retained records; tables generated). Peak live bits of the GE2021 listing's active
schedule stay unmeasured until a VM admits the listing.

### 6.7 The implied requirements against published hardware

Requirement ÷ best published figure. Sources and line-level citations are in
`compiler/_scratch/ge2021-gaps-20261002/limits/hardware_anchors.md`; the rows below are the ones its
checker confirmed.

| Quantity | Implied by the paper's design | Published | Ratio |
|---|---|---|---|
| Syndrome data rate | 1.1 to 1.3 TB/s | 21.8 Mbit/s decoded in real time (d = 5, Google 2024, arXiv 2408.13687) | 4 × 10⁵ |
| Real-time decoder streams with a quantum processor | 12,276 to 14,238 | 1 | 10⁴ |
| Physical two-qubit gates per second | 4 × 10¹³ | 1.5 × 10⁸ (d = 7 memory, same experiment) | 2 × 10⁵ |
| Two-qubit gates in flight | 9 to 10 million | about 50 | 2 × 10⁵ |
| Surface-code cycle | 1 µs | 0.9 to 1.7 µs | about 1 |
| Physical feedback latency without decoding | inside the 10 µs | 0.35 to 2.9 µs | fits |
| Decode inside the reaction time | 27 rounds of a d = 27 block in 10 µs | 63 µs decoder latency at d = 5 (Google 2024); 9.6 µs full response on an 8-qubit experiment (Riverlane and Rigetti 2024, arXiv 2410.05202) | not met at any comparable size |

Per unit, the paper's assumptions are near published figures: the cycle time is demonstrated and one
decoder per tile agrees with later design estimates. The capacities it leaves out scale with the machine
and sit four to five orders of magnitude beyond anything operated. The reaction time is the anchored weak
point. Later Shor estimates read for this table either repeat the 10 µs assumption or assume classical
overhead away.

With the paper's optimizer re-run at reaction times of 49 to 71 µs (a published window-decoding model on
published decoder timings; one model, an unfabricated ASIC design), its own estimate becomes 9.8 to 12.8 h
per run instead of 5.05 h.

### 6.8 Closing part of the compilation gap (prototype, not yet installed)

Two of the compiler causes in section 5 now have general, opt-in fixes, prototyped in scratch
(`compiler/_scratch/ge2021-gaps-20261002/tighten/proto`, with two skeptic checks) and handed to the
owner of the staged scheduler (formalrv-45) for review:

| Options added to the GE2021 list | GE2021 per run | One lookup addition | Gap vs 5.05 h |
|---|---|---|---|
| none (the installed listing) | 23.94 d | 4.044 s | 114 |
| `independent-trips` (with `barrier-contracts`) | 21.70 d | 3.661 s | 103 |
| `adaptive-pitch` | 18.56 d | 3.126 s | 88 |
| both | **16.30 d** | **2.742 s** | **77** |

- `adaptive-pitch` (T15): a pipelined loop whose trips provably never conflict runs them all at once
  when the machine has capacity for all of them (`every 0 ns`), else at the pitch it had. It removes the
  leaf's widest-layer charge and the search-cap staggers: 0.918 s per lookup addition.
- `independent-trips` (T19): a loop whose body is one call runs its trips concurrently when the
  compiler proves the trips' operands disjoint and both fit the machine. The two runway pieces now
  add in parallel, as the paper describes: 0.383 s per lookup addition. It needs `barrier-contracts`,
  which makes a unit's derived contract include the services of the callees it waits for; without it
  the adder's contract was zero and any capacity check on it vacuous.
- Every compiler checker accepts the GE2021 compiles; deliberately broken listings on all changed units
  are refused; 696 of 696 corpus compiles succeed, and with the options off every output is
  byte-identical.
- Open, and the reason the owner has not installed them yet: no listing checker compares two trips of
  one loop. Running trips together rests on the scheduler's own proof and on the VM. The owner is
  adding that check (its finding F32) before applying the patch. The existing `pipeline-loops`
  option has the same exposure.

The remaining compiler-side items of section 5 are the magic state requested inside its step (about
0.36 s, needs new explicit syntax) and the serial frame updates (0.17 s).

## 7. What is not established about our own figure

| # | Item | Why it matters |
|---|---|---|
| U1 | **The VM does not admit the listing.** Production refuses at `unaryQROMSegCoh` (routing reservation 4,895,520 against 2,834,944: two sequential child calls charged together). A second VM run on the installed listing stops at `maskedPhaseParity` (NONUNIFORM_LOOP, `L:21632`), as does the `recursion-share` variant (26.74 d, measured without `late-items`) | 23.94 d is the listing's declared span evaluated by a Python tool. The compiler's C2, C4 and C6 check templates, system calls and per-segment service loads; neither they nor the VM confirm the total |
| U2 | **Peak qubits unknown and unchecked.** 61 gadget contracts and the program contract declare 10¹² qubits and 10¹⁸ ns. The `.qec` has no `witness` line, so the program-level live-qubit budget is not applied (`sysc.ml:244-250`). The log's "within … the live-ancilla budget" is vacuous here | the 22,325,184-qubit limit is not certified for this listing; a "20 M" machine cannot be tested at compile time |
| U3 | **Idle maintenance has no routing charge, while an active round is charged 14,570 qubits/µs.** The machine's routing bandwidth was derived on 2026-09-26 from the eight routing rows, when syndrome rounds were not routed. It was not re-derived after the decision of 2026-09-28 that every two-qubit gate is routed. Under that rule 9,493 idle blocks would need 138 M qubits/µs, 49 times the declared capacity | the model is inconsistent between idle and active blocks. `MachineSpectable.md` recommends omitting the routing bandwidth on planar machines |
| U4 | **Maintenance is a reservation, not a schedule** (`idle_extracts: 0`, `--maintenance background`). C6 does not deduct it from the capacities | service peaks are unconfirmed until the VM walks the listing |
| U5 | **Flat routing.** Every route takes 100 ns whatever its size or distance | distance and congestion are not modelled |
| U6 | **Distillation failure is not modelled**: a magic request always succeeds after 135 µs. On the supply side this is the paper's omission too (T9). Unlike the paper, our figure has no retry term (E9) | |
| U7 | **No Lean theorem covers the listing's timing.** The staged compiler's OCaml is uncommitted | the `.qec → .sysprog` step rests on the compiler's own checks |
| U8 | **Printed `.qppm` resource rows are not exact** (`magicT` over- and undercounts; the top row ends `bound: unknown`) | quote the `.prog` row (2,714,641,288 Toffolis) or the `N_T` function |

U3 deserves the owner's attention first. Either choice changes the baseline and the route-latency
sensitivity:
- charge maintenance routing and size the routing bandwidth for it; or
- exempt in-place syndrome extraction from routing, for active rounds too. The older R2 chain, which left
  two-qubit gates unrouted, reached 17.54 d on this machine.

## 8. Corrections to earlier reports

Not exhaustive.

| Earlier statement | Correction |
|---|---|
| Attribution report: 110× per lookup addition, of which 88× the paper's | Against 35.9 ms the ratio is 112.6 per lookup addition and 114 per run. The split is in section 5 |
| Attribution report and consolidation note: 23.94 d is "admissible" | the VM does not admit it (U1) |
| Attribution report: "4.08 s per lookup addition" | 4.044 s is the lookup-addition gadget; 4.08 s is the program ÷ 506,616 and includes the QFT and preparation |
| Attribution report, "leaves' fan-out merges 0.68 + 0.05 + 0.24 s" | the 0.24 s is not the fan-out CNOTs: it is the merge's frame updates (0.168 s), its cat measurement stagger (0.057 s) and its decode stagger (0.010 s) |
| Attribution report, "member extraction 0.57 s, bound by routing bandwidth", "168 concurrent rounds" | 0.40 s is routing-bound; 0.17 s is the 3 ns fan-out stagger from the scheduler's search cap. The capacity limit is 194 rounds; 168 is what the 7 ns pitch overlaps |
| Attribution report, checker's cat-layer charge 0.62 s (net) as the only compiler term | charged artifacts total 0.92 s (gross; the cat-layer part is 0.68 s gross), about 0.74 to 0.80 s removable |
| Attribution report, "magic wait … MAJ pitch 102.5 µs" as merges on the carry path | both chain pitches are pinned to the magic-state arrival (T16) |
| Attribution report, "everything else about 0.1 s: phase-up, the window copy, readouts" | 0.088 s is the unlookup's power products; readouts are not inside a lookup addition |
| Attribution report, routed round "about 1.06×" | 1.175 on cycle-bound terms, 1.07 on the floor |
| Attribution report, "attribution 100%" | the table covers the lookup addition only; the QFT (4.56 h) and the preparation (0.89 h) were unclassified |
| Attribution report, lower-bound reaction "10.1 µs" | the compiler charges a small record exactly 10,000 ns |
| Attribution report, source "staged and not yet installed" | the installed `GE2021.qppm` now gives the same `.qec` byte for byte |
| Consolidation note: "IQFT alone 3.58 h" | 4.56 h in the installed listing; no record explains the difference |
| Ledger: "about 15 expected failures per run" | that used the old 1.138 × 10¹⁵ ns R2 measurement and another cell count; 17 to 19 at the current bound (E1) |
| `Semantic/Compilation/README.md` success row `1/16 − E − L` | superseded by the recoverable bound (E3) |

## 9. Reproducing

Inputs are in [`../Inputs/RuntimeGap`](../Inputs/RuntimeGap). Binaries from `compiler/_build/default/bin`,
run from `compiler/`.

1. `.qec`: `prepare_qec ../FormalRV/Audit/GidneyEkera2021/GE2021.qppm --code surface --distance 27 --requires
   --opt synth-rotations --opt grid-layers --opt fuse-cx --opt fuse-cz --opt fuse-fanout --opt fuse-ccz
   --opt fuse-toffoli --opt dead-port-read --opt fuse-cx-pair --opt reset-read --opt fuse-hcxh
   --opt pipeline-carry --opt autoccz -o OUT.qec` (2 seconds).
2. Listing: `qec_sys_staged OUT.qec --machine paper_route100.machine --system-spec gadgets.sysspec
   -o OUT.sysprog --maintenance background --opt pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,peel-first,actual-services,layered-rounds,pack-loops,late-items`
   (8 to 28 minutes, about 3 GB).
3. Bound: `python ../Tools/sysprog_span.py OUT.sysprog execution.inputs` (5 to 12 minutes, 2 to 3 GB).
4. Sweep: `compiler/_scratch/ge2021-gaps-20261002/sweep.py POINTS.json JOBS` rewrites the machine line, the
   factory latencies and the contracts' capacities for each point; `make_tables.py` prints the table of
   section 6.2. The per-point numbers are in
   [`GAP_AND_SENSITIVITY_SWEEP_2026_10_02.json`](GAP_AND_SENSITIVITY_SWEEP_2026_10_02.json).
5. Paper model: `compiler/_scratch/ge2021-gaps-20261002/papermodel/run_paper_model_sweep.py`.

The readers' notes behind sections 3 to 7, with line-level citations, and the checkers' findings on the
first draft are in `compiler/_scratch/ge2021-gaps-20261002/notes` and `verify_findings.txt`.
