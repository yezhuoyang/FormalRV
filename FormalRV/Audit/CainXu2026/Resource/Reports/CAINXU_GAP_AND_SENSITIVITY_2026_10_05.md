# Cain–Xu 2026: gap report and machine-spec sensitivity (2026-10-05) (superseded by CAINXU_GAP_AND_SENSITIVITY_2026_10_07.md for every time figure)

[Resource index](../README.md) · [System stages](../System/README.md) · [full-program provenance](../System/Full/README.md) ·
[2026-10-02 notes, paper side](gap_audit_notes_2026_10_02) · [2026-10-05 notes](gap_audit_notes_2026_10_05)

Paper: *Shor's algorithm is possible with as few as 10,000 reconfigurable atomic qubits*, arXiv 2603.28627
(`Library/2603.28627/source/main.tex`, cited as `main.tex:LINE`).

This report replaces `CAINXU_GAP_AND_SENSITIVITY_2026_10_02.md`. The paper-side findings of that report stand and
are repeated here. Every time and space number that came from the one-lookup-addition kernel (186.9 s, 11.2×,
1,091 days, 45.7 M / 72.6 M atoms, the kernel sensitivity tables) is withdrawn. That kernel was a reduced program,
rewritten by scratch `.qppm` passes and compiled by a compiler fork. It must not be quoted as an audited result.

## Evidence levels and owners

| Label | Meaning |
|---|---|
| COMPILED | A declared span, literal or checker verdict of the accepted full-program listing. A declared span is an upper bound: the C6 check proves that the listing's schedule ends inside it. The listing is a static schedule, so the program's declared span is the listing's own makespan. It is not a VM measurement. |
| MODEL | Arithmetic or a Python model on COMPILED constants or on the paper's numbers |
| PROVED | Lean theorem in the working tree (not rebuilt for this report) |
| PAPER | Text or figure of the paper |

Owners: **AUTHOR** (the paper omits, assumes or mis-accounts), **OURS** (our program, compiler, VM or machine file is
weaker than achievable, or unfinished), **OPEN** (not yet attributable).

Unless stated otherwise, every COMPILED time below is at the Lean-proved RSA-2048 point
(`System/Full/CainXu2026.paper_point.inputs`: bits 2,086, cm 38, 606 multiplications, 418 windows per
multiply-add, W = 2,048, w = 5 + 5), on `System/Full/CainXu2026.machine`. That machine has unlimited capacities
(10¹² qubits, gates, decoders) and 10 / 20 / 400 / 100 µs for 1q gate / 2q gate / readout / reset, 1 µs route,
1 ms decoder, 1 µs factory latency and 1,160 factories.

Notes behind this report (in `gap_audit_notes_2026_10_05/`; their scripts and outputs in `../Tools/gap_audit_2026_10_05/`): `breakdown_notes.md`,
`attribution_notes.md`, `space_checks_notes.md`, `sensitivity_notes.md`, each with a `*_verify.md` from an
adversarial verifier. Where a verifier corrected a finding, the correction is used here. "Lnnnnnnn" is a line of
the joined listing.

## 1. Summary

1. **The whole program is now compiled.** `CainXu2026.qppm` (all gadgets, nothing pruned) was compiled by the
   canonical compiler to `CainXu2026.qec` and then to a 362.7 MB `CainXu2026.sysprog` on 2026-10-04 (12,521 s,
   `final_compile_run3.regen.log`).
   The compile completed and its checkers ran. Most obligations are proved. Some are not: 40 C5 allocation
   separations, 35 loops in the C6 trip check, and symbolic-index merges checked at one representative.
   C6 spans has 0 open items, so the time bounds below stand. There is no VM replay and no Lean link below `.qppm`.
2. **Declared runtime at the paper point: 6.41×10⁷ days** (5.541×10¹² s). That is 661,173× the paper's 97 days.
   COMPILED, on an unlimited machine. It is a declared span: C6 proves the schedule ends inside it, and because
   the listing is a static schedule it is also the listing's makespan. It is not a measured run.
3. **Almost all of it is ours.** The time goes to 506,616 lookup-additions run strictly one after another, at
   126.6 days each. Of that time, 61 % is a phase fix-up that our `.prog` repeats once per measured word bit
   (2,048×). Another 30 % is a lookup whose 2,048 output bits are copied one CX at a time, because the
   compiler could not apply `fuse-fanout`. And 7 % is adder loops pitched at their longest trip. Every logical
   CX costs 1.58 s, because each merge round measures a logical operator of weight up to 1,532 with one
   ancilla, one gate at a time.
4. **If our items were fixed** (MODEL), the same program would take about 4.7×10⁴ days (3.8–5.6×10⁴), which is
   about 480× the paper. Without the non-merge overhead passes (S5 in section 5) it would be 8.0–9.8×10⁴ days.
   S5's ×1.9 is the weakest step: it is supported only by ratios from the withdrawn kernel fork.
5. **The residual from there rests on the paper's premises.** Parallel surgery on many logicals of one block
   (×46–105, OPEN) and surgery rounds on the stand-in code (×2.2, OPEN) together bring the model to 198–464 days
   at the paper's surgery time. The rest of the way to 97 days (×2.0–4.8) is the serial lookup, unlookup and
   factory time that the paper's adder-only proxy leaves out (AUTHOR). How much of it the cited log-depth lookup
   would recover is OPEN, because neither the paper nor we cost it. The 97 days sits on the paper's own floor
   (1.0–1.2×, AUTHOR).
6. **The paper's 97 days is a proxy, not a schedule.** It is a serial baseline of about 10⁴ days divided by an
   adder-only speed-up of about 103. It contains no term for Cliffords, reaction time, lookups, coset preparation
   or the QFT (PAPER, `main.tex:751, 755`).
7. **Space.** The data register alone is 211,120 physical qubits (40 LP24 blocks), 2.07× the paper's 102,000
   (COMPILED). With extraction bands and the active CCZ patch the estimate is about 380,000–400,000, or
   307,000–318,000 in the paper's one-basis convention (MODEL). The cause is ours: 61 % of our 57,865 logical
   qubits are 418 address zones where one would do. With one shared zone and reused work registers, the data register would be 68,614
   (MODEL). The schedule runs one Toffoli at a time, so the 1,160 factories are never used in parallel.
8. **Sensitivity (MODEL on COMPILED).** The two-qubit gate time carries 95.8 % of the runtime, readout 3.2 % and
   everything else under 1 %. Rounds per surgery carry 99.3 %, because every merge round re-runs a ladder. The
   paper's 2d/3 = 13.33 rounds would cut the runtime to 0.559×. The decoder, route and factory latencies hardly
   matter, because the schedule is serial. Changing P does not change our listing at all.
9. **Paper-side findings stand unchanged.** The title point (about 10,000 atoms) is an ECC-256 point. The paper
   gives 11,033 atoms and about 118 years for RSA-2048 on the small machine. At the headline p = 0.1 %, RSA-2048
   misses the paper's 90 % success criterion: it needs about 0.065–0.07 %. We have no program or compile for the
   small machines or for ECC.
10. **No factory batch is charged.** The withdrawn kernel charged 240 ms per 1,160 states through an environment
    flag of the legacy compiler; the full listing does not. Its factory latency is 1 µs, our machine-file choice
    (OURS), which can only shorten our time. A 240 ms latency per CCZ would add only 0.25 % (MODEL), because the
    schedule is serial.

Completion for this paper: about 50 % of the end-to-end obligation for the time-efficient point (a judgement).
Program semantics and `.prog → .qppm` are proved. The whole-program `.qec` and `.sysprog` are compiled and
checked by OCaml checkers, with open items. Missing: point instantiation, a Lean link below `.qppm`, any VM
replay, and the OURS fixes. Small-machine or ECC benchmarks: 0 of 2 started. Machine fields with a compiled
sensitivity point on the full listing: 0 of 16.

## 2. What was compiled and checked

### 2.1 Provenance

| Stage | How | Size, md5 | Level |
|---|---|---|---|
| `.prog → .qppm` | verified pass chain; `gadgets_are_the_compilation`, `program_is_the_compilation` | — | PROVED |
| `.qppm → .qec` | `prepare_qec --code LP24 --distance 24 --requires` with GE2021's `--opt` list minus `pipeline-carry` and `fuse-fanout` (`System/Full/README.md:9-31`) | 12.3 MB, `cd44247853e4b7307b8ddd1d872d1615` | COMPILED |
| `.qec → .sysprog` | staged compiler, GE2021's pass set plus `adaptive-pitch`, `independent-trips`, background maintenance, `--point` (`System/Full/README.md:37-39`) | 362.7 MB, 3,926,698 lines, `939f3f31d6de7d8fc09334d940f6acf4` | COMPILED |

- Compiler: working tree at `03d76a3f`, plus 47 modified or deleted files and 1 untracked file
  (`final_compile_run3.compiler_dirty.txt`). The compiler that made the listing is not a commit. The
  `CainXu2026.sysprog/` stage folder is untracked in git. OURS.
- Two passes were not applied. Both are limitations of our compiler, not of the paper. Both are conservative for
  time, because they could only make the listing faster:
  - `pipeline-carry` is refused by `prepare_qec` on this program ("the box has no logical read to clone").
  - `fuse-fanout` is accepted by `prepare_qec`. The staged compiler then refuses the fused family, because
    several members lie in one LP24 block and its family merges assume distinct blocks
    (`System/Full/README.md:21-31`).
  - The command printed in `System/Full/README.md` still lists `--opt fuse-fanout`, while its text says the pass
    was left out. The installed `.qec` has no fused family (no `Π`/`rv_fan` in any member file), and C2 found 0
    family instances, so the artifact matches the text, not the command. OURS, documentation.
- Stale kernel-era files remain: `System/CainXu2026.inputs` (bits 2077, cm 29), `System/CainXu2026.machine`
  (differs from `Full/`), and `System/CainXu2026.vm.json` (count-only replay of the deleted kernel). Also,
  `Resource/README.md` still links the Kernel stages. OURS, housekeeping.

### 2.2 Checker verdicts (`System/Full/final_compile_run3.report.txt`)

| Check | Verdict | Meaning | Limit |
|---|---|---|---|
| C2 templates (l.1) | 7,644 helper checks, 287 merges match LP24 | each extraction round and surgery merge, simulated on stabilisers, measures what the `.qec` says | |
| C2 families (l.2) | **0 instances** | no family merges were emitted (`fuse-fanout` off) | vacuous |
| C2 representatives (l.3) | 13,320 alternatives; 174 symbolic-index merges at one representative | | 169 rest on template uniformity |
| side condition (l.66) | `synthItemZZ20` commuting = required | deferred to source preconditions | not checked in this chain |
| C4 (l.4, 67) | 83 units; group bounds in range | route before every 2q gate, request before use | |
| C6 capacity (l.5) | 10,221 segments within every service | | capacities are 10¹²: vacuous |
| C6 qubits (l.6) | data register 211,120 ≤ 10¹² | | live ancillas and maintenance excluded |
| K4–K6 (l.7) | 249 unit comparisons | P4, P5, P6 keep each unit's operations | earlier passes only via the L2 census |
| C5 (l.8–20) | 11,146 proved, **40 not proved** | distinct live ancillas get distinct addresses | QCLA P/G/C rounds and their inverses, `cxIQFTRead`. A doc says a point search found no violation (`QEC_TO_SYS_FORMALIZATION_HANDOFF_2026-10-02.md:270`); no search log of run 3 exists |
| L1 (l.21) | helpers match templates; the \|Y+> encoder has 453,389 gates | | |
| L2 (l.22–62) | 285 census entries equal, 38 exceed, 2 units without demand; `synthRotnZ`, `synthRotpZZ` unchecked | nothing demanded is missing | counts work, not where it lands |
| L3 (l.63) | 929 decode bands tiled, 939 decode-after-write proved, 0 open | | |
| C6 trips (l.64) | 464,007 pairs ordered, **35 loops not compared** | | |
| C6 spans (l.65) | 3,911,983 ends within their declared spans, 0 not proved | the declared spans are proved bounds on the listing's own timing | a bound, not a machine run |
| tables (stderr l.481) | "unbindable table reads: T, Tbar, synthAnc, synthBits" | the table contents are not in the listing; checks are symbolic over them | |

The report itself says "VM admission and Lean certification are separate checks" (l.68). Neither has been run.

### 2.3 What is not verified

- **No VM replay of any kind.** The listing's `spec program` has `runtime: 4000000000000000000 ns` (46,296 d;
  L167-168), and every gadget contract is also 4×10¹⁸ ns. The VM checks both: `PROGRAM_BUDGET`
  (`ftq_vm/ocaml/resource_vm.ml:3953`) and `GADGET_BUDGET` (`:3481`). A replay would therefore refuse the program
  (declared span 1,385× its contract), `cxModExp` (1,385×), `cxIQFT` (96×) and `cosetPrepFromZero` (25×). C1–C6
  do not check these contracts. OURS: the contracts are our own `Full/CainXu2026.sysspec` ("loose admission
  contracts ... not claims", `System/Full/README.md`), and they are too small.
- **No Lean link below `.qppm`.** No Lean file names `CainXu2026.qec`; the general `.qppm → .qec` rulebook is not
  applied to this artifact. The only Lean mentions of `CainXu2026.sysprog` are parser comments
  (`QParamSys/Parser.lean:827`, `QParamSpecSys/Core/Spec.lean:253`). So nothing proves that the 6.41×10⁷-day
  span, or the 211,120-qubit register, belongs to a circuit that implements the proved semantics. The chain is
  PROVED down to `.qppm` and checker-certified, but not proved, below it.
- **No point instantiation.** `PaperPointRequires.lean` proves that the top `requires` holds at this point, and
  that the exact part of the success bound is at least 0.99. Its `top_requires_holds` (l.183) is used nowhere:
  `cx_top_semantic` is not instantiated at the point. Gidney2025 has such an instantiation; CainXu does not.
- `sysprog_span.py` reads only the top-level `@` lines. It misses the trailing readout loop (L3926679; 4,173
  trips × 0.760 s = 3,172 s). The effect is 6×10⁻¹⁰ relative.

## 3. The paper's claims

| Architecture | Benchmark | Atoms | Runtime at 1 ms cycle | Circuit | Reproduces from the paper's inputs? |
|---|---|---:|---:|---|---|
| space-efficient | ECC-256 (1) | 9,739 | 1.0×10³ days | Babbush 2026 | yes (72 τ_s × 9.0×10⁷) |
| space-efficient | RSA-2048 | 11,033 | 4.3×10⁴ days (118 years) | Gidney 2025 | atoms yes; the time only with 43 τ_s, but the printed mix sums to 48 |
| balanced | ECC-256 | 11,961 | 264 days | Babbush 2026 | yes |
| balanced | RSA-2048 | 13,255 | 1.0×10⁴ days (27 years) | Gidney 2025 | yes (10 τ_s × 6.5×10⁹) |
| time-efficient, P = 100 | RSA-2048 | 67,000–68,000 | 870 days | Gidney–Ekerå 2019 | space yes (64.7k model); time not derivable |
| time-efficient, P = 1,160 | RSA-2048 | 102,000 | 97 days | Gidney–Ekerå 2019 | space 105,408 (+3.3 %, unexplained); time not derivable |

- The four small-machine atom counts reproduce exactly from N = n + ⌊(n−k)/2⌋ and the surgery table
  (`main.tex:213, 270, 466–481, 612–626`).
- The runtimes reproduce only with τ_s = 13.33 cycles (2d/3 at d = 20). But the bb18 processor has d ≤ 18, which
  gives 12 cycles, and the only surgery simulation used 15 (`main.tex:211, 452, 489`).
- For the time-efficient point, the paper says: "Our goal is not to specify concrete circuits or instruction
  sets, but to provide an approximate resource estimate" (`main.tex:755`). The codes and their low-weight logical
  basis are cited to works marked "In preparation" (`main.tex:230, 450`; `main.bbl:578, 638`). The parallel
  surgery is something the authors "expect to arise from further optimized high-rate surgery techniques"
  (`main.tex:755`).
- The paper states no gate, readout, reset, transport, decoder, reaction or bandwidth parameter. It states only a
  1 ms cycle (`main.tex:177, 226`).

**How the paper gets 97 days.** The appendix has no lookup, coset or QFT term. It says the speed-up is "compared
to the balanced architecture" (`main.tex:780`), and 1×10⁴ / 97 = 103. So the 97 days is a serial baseline divided
by the adder's speed-up (`main.tex:751`: "as a proxy for the time reduction"). Neither the baseline nor the factor
is printed. At our 506,616 lookup-additions, 97 days allows **16.54 s per lookup-addition**. The old kernel's
16.62 s was at 504,192 lookup-additions (cm 29); the difference is 0.5 %.

**Floor** (MODEL from PAPER). Take the paper's own inputs: a Draper in-place adder of 20,342 Toffolis at
n = 2048, a 1,024-Toffoli lookup, factories at 240 ms per 1,160 states, and 3 τ_s per parallel layer. One
lookup-addition then needs at least 16.4–20.3 s, which is 0.99–1.23× the 16.54 s allowance (the 10-02 notes
give 0.99–1.22× against 16.62 s). The 97 days has no room for
anything the proxy omits.

## 4. Where the 6.41×10⁷ days go

### 4.1 Call tree (COMPILED; exact identities)

| Unit | Declared span | Multiplicity | Share | Evidence |
|---|---:|---:|---:|---|
| program | 64,133,806.2 d | 1 | 100 % | `runtime_at_paper_point.txt` |
| `cosetPrepFromZero` | 1,159.0 d | 2 | 0.0036 % | same |
| `hadamards` | 0.23 d | 1 | ~0 | same |
| `cxModExp` | 64,127,062.1 d | 1 | 99.9895 % | same |
| └ `cxMultiplication` (loop m < 606, pitch = its span, L3924398) | 105,820.23 d | 606 | | `runtime_breakdown_at_paper_point.txt:19-22` |
| └└ `cxMultiplyAdd` (2 per multiplication, L3924394-95) | 52,910.12 d | 1,212 | | same |
| └└└ `cxLaAt` (loop k < 418, L3924390) | **126.579 d** | **506,616** | | same |
| ├ `unaryQROMSegCoh` (lookup) | 38.472 d | | 30.4 % of `cxLaAt` | same |
| ├ `qclaRunwayAddC` (adder, n = 2,085) | 10.750 d | | 8.5 % | same |
| ├ `cxUnlookup` | 77.357 d | | 61.1 % | same |
| └ 4 × `copyWindowTo` | 7.84 s | | ~0 | same |
| `cxIQFT` | 4,425.8 d | 1 | 0.0069 % | same |
| `cxExpMeasure` | 0.08 d | 1 | ~0 | same |

Each loop's pitch equals its callee's full span: cxModExp / cxMultiplication = 606.0,
cxMultiplication / cxMultiplyAdd = 2.0, cxMultiplyAdd / cxLaAt = 418.0, and lookup + adder + unlookup equals
`cxLaRunwayAt` to the nanosecond. **The 506,616 lookup-additions run strictly one after another, with no overlap.**
The multiplications are serial by data dependency, which also matches the paper's sequential cost model.

### 4.2 Components (COMPILED; program = 5.541×10¹² s)

| # | Component (leaf) | Executions | Each | Total | Share | Owner |
|---|---|---:|---:|---:|---:|---|
| 1 | Phase fix-up CZ slot (`maskedPhaseFlips` row; one per measured word bit × address) | 1.062×10¹² | 3.179 s | 39,089,531 d | 60.95 % | OURS |
| 1a | … the CZ itself (two Z-ladder merges) | | 1.589 s | 19,544,765 d | 30.48 % | OURS (`.prog`) |
| 1b | … idle: the row pitch is 2× the CZ | | 1.589 s | 19,544,765 d | 30.48 % | OURS (compiler; cause unconfirmed) |
| 2 | Lookup CX slot (`unaryQROMSegCoh` leaf; one per word bit × address) | 1.062×10¹² | 1.576 s | 19,385,103 d | 30.23 % | OURS |
| 3 | QCLA adder, declared (130,244 Toffoli slots of 7.031 s plus CX loops) | 506,616 | 928,798 s | 5,446,113 d | 8.49 % | OURS |
| 3a | … of which longest-trip pitch slack | | 769,782 s | 4,513,701 d | 7.04 % | OURS (compiler) |
| 3b | … of which packed work (20,758 Toffoli slots, about 10 per bit) | | 159,017 s | 932,412 d | 1.45 % | OURS (serial adder) |
| 4 | Unary-iteration internal nodes | 5.18×10⁸ | 17.55 s | 105,267 d | 0.16 % | OURS |
| 5 | Word-bit X readout (logical H via three \|Y+> injections, 4.07 s encoder each) | 1.04×10⁹ | 7.317 s | 87,871 d | 0.14 % | OURS |
| 6 | Power products in the unlookup | 506,616 | 2,216 s | 12,993 d | 0.02 % | OURS |
| 7 | `cxIQFT`: coherent over 3,029 qubits; 2,553,828 controlled-rotation slots, of which only distances 1–28 have a nonzero `tSynth` length (about 84,000, MODEL) | 1 | 3.82×10⁸ s | 4,426 d | 0.0069 % | OURS (program choice) |
| 8 | `cosetPrepFromZero`: a full constant multiplication, 2,124 (= 2,086 + 38) controlled Cuccaro additions | 2 | 1.00×10⁸ s | 2,318 d | 0.0036 % | OURS (program choice) |
| 9 | `copyWindowTo`, Hadamards, measurement | | | 184 d | ~0 | OURS |

The rows sum to the program end within 30 s. Evidence: `breakdown_notes.md` §2 (`terms.py`, `classes.py`,
`final_table.py`). The Toffoli-slot count was corrected by the verifier (`breakdown_verify.md` correction 2).

By physical activity (MODEL on COMPILED; verifier-corrected): serial single-ancilla logical ladders about 57 %,
idle pitch about 37.5 % (30.48 % doubled row pitch plus 7.04 % QCLA pitch), QEC rounds about 3.5 %, everything
else about 1.5 %. Waiting for magic states: 0 %.

### 4.3 Unit costs (COMPILED)

| Operation | Cost | Composition | Paper |
|---|---:|---|---:|
| surface round (`surfaceRound`, L2033334) | 0.951 ms | reset 100 + route 1 + 1q 10 + 22 × 2q 440 + readout 400 µs | 1 ms cycle |
| Z ladder (`logicalLadderZ`, L2142973) | 30.641 ms | route + 1,532 serial CZ on one ancilla; the maximum over 1,480 logicals | — |
| X ladder (`logicalLadderX`, L3204501) | 29.721 ms | 1,486 serial CNOT | — |
| ZZ merge | 758 ms | 24 × (Z ladder + round) | τ_s = 13.33 ms |
| logical CX (lookup leaf, L3911161) | 1.576 s | \|+> patch, ZZ merge, XX merge, patch readout; about 95 % serial 2q gates (75,146 × 20 µs) | 2 τ_s |
| Toffoli (`qclaPLevel` trip) | 7.031 s | 3 CCZ merges (2.31 s), then 3 conditional fix-ups (4.72 s), all charged | 3 τ_s = 40 ms (`main.tex:766`) |
| \|Y+> encoder (L3151) | 4.07 s | 453,389 gates | — |

Our ZZ merge is 56.9× the paper's τ_s. That splits as follows:
- rounds: 24 against 13.33, i.e. 1.8× = 1.2 (d = 24 against 20) × 1.5 (rounds = d against 2d/3). OPEN.
- round period: 31.6 ms against 1 ms. Of this, 2.09× (Z) or 3.14× (X) per merge round is charging every ladder
  at the heaviest logical (OURS, compiler). The remaining 15× is the serial mean-weight ladder (OURS, lowering).
  It is magnified by the weights of our LP24 representatives (Z 128–1,532, X 124–1,486, Y 245–2,081), while the
  paper relies on a low-weight basis from unpublished work (`main.tex:450`, "In preparation"; AUTHOR premise).

### 4.4 How loose the declared spans are

The listing is a static schedule, so each slack below is time the schedule actually waits through. A faster finish
needs a different listing, not a different machine run. No checker reports any of these slacks.

| Looseness | Where | Effect | Share affected | Level | Owner |
|---|---|---|---:|---|---|
| Unlookup row pitch is the sum of two mutually exclusive case arms, not their maximum | `maskedPhaseFlips` rows `every 3178816000` (L3919947, L3921385); each arm one CZ `every 1589408000` | exactly 2× | 30.48 % idle | COMPILED (cause unconfirmed) | OURS (compiler) |
| QCLA round loops pitched at the largest level for every level | `qclaPRounds` `every 7030869000*(n/2-1)` (L3888375); inverses pitched at the s = 0 level the `case` skips | P/G/C 5.0–5.5×, inverses 11.1–12.0×; adder 5.84× overall | 7.04 % | COMPILED + MODEL | OURS (compiler) |
| Ladders charged at the heaviest of 1,480 logicals | `case sel` maximum arm, by design (`docs/design/QEC_TO_SYS_PASSES.md:165-171`) | Z 2.09×, X 3.14×; the lookup CX's ladders take 550 ms with exact arms against 1,449 ms declared | about 90 % | COMPILED arm table + MODEL | OURS (compiler) |
| Guarded slots charged in full | lookup CX only when the table bit is 1 (L3911162); fix-up only when the measured bit and the Tbar bit are 1 (L3924368) | about 2× on the lookup and 4× on the fix-up at bit density ½; the density is unmeasured (`T`, `Tbar` are bounds) | 91 % | MODEL | OURS (the table-bit half needs a table-specialised compile; the measured-bit half needs a dynamic schedule) |
| Toffoli fix-ups always reserved | 3 `when` blocks = 4.72 of 7.03 s | 1.5× expected at p = ½ | about 8.5 % | MODEL | OURS |
| Per-bit phase fix-up | `cxPhaseFixup.prog` loops i < W calling a full 2^w pass (L3924366-69) | W = 2,048 passes where one pass with the combined table m·T(x) suffices: 19,086 d at today's doubled pitch, 9,543 d with the pitch repaired, against 39.09 M d | 61 % | COMPILED + MODEL | OURS (`.prog`; whether the language can express a run-time-combined table is OPEN) |

Removing only the two compiler slacks that are visible in the listing (doubled row pitch, max-level QCLA pitch)
gives 40.08 M d. Adding the once-per-unlookup fix-up gives 20.54 M d (MODEL). The remaining 20 M d is the unfused
lookup.

## 5. Gap attribution ladder

The steps are applied in sequence. Factors are T_before / T_after. S1–S3 remove additive components, so their
individual factors depend on the order, but S1·S2 = 11.29 in either order. Evidence: `attribution_notes.md` §3,
with the S4/S5 split from `attribution_verify.md`.

| Step | Owner | Factor | After | Level |
|---|---|---:|---:|---|
| Compiled listing, declared spans at the proved point | — | — | **64,133,806 d** (661,173× 97 d) | COMPILED |
| S1 `fuse-fanout`: one fused multi-target CX per address instead of W·2^w serial CXs | OURS (compiler refuses multi-logical-block families) | 1.43 | 44.75 M d | COMPILED size, MODEL cost |
| S2 one phase-flip pass per unlookup, not one per word bit | OURS (`.prog`, or a missing general pass) | 7.88 | 5.68 M d | COMPILED + MODEL |
| S3 adder trips packed by level (no longest-trip pitch) | OURS (compiler) | 4.87 | 1.17 M d | COMPILED + MODEL |
| S4 PPM lowering: rounds of 1.0–1.5 ms (cat or parallel logical-operator measurement, no heaviest-arm charge) instead of 31.6 ms serial ladders | OURS (lowering), on the LP24 premise | 12.0–14.5 | 8.0–9.8×10⁴ d (8.9×10⁴ at 1.25 ms) | MODEL from COMPILED |
| S5 non-merge overhead: fold the patch preparation, read the patch out transversally, take the CCZ fix-ups off the data (twisted readout, merge batching) | OURS (passes existed only in the old fork) | about 1.9 (the residual between the per-merge S4 model and the original per-unit model; the withdrawn fork's PLUS_FOLD and CCZ_TWIST/QEC_BATCH gave 1.26 × 1.42 ≈ 1.8 there) | **≈ 4.7×10⁴ d** (3.8–5.6×10⁴) | MODEL (weak) |
| **= all OURS items removed** | | ×1,373 in total | ≈ 481× 97 d | MODEL |
| A1 parallel PPMs on logicals of one block (P = 1,160): CCZ layers in parallel, fix-ups in 2 parallel layers | OPEN: the assumption is the AUTHOR's (`main.tex:766`: "assuming each layer of parallel two-body PPMs can be implemented in parallel using, e.g. high-rate surgery"); the missing primitive is OURS | 46–105 | 445–1,012 d | MODEL |
| A2 surgery time: 24 rounds × 1.25 ms → 13.33 × 1 ms (1.2 code × 1.5 rule × 1.25 round per merge; the factory term does not scale) | OPEN (stand-in code is ours; the codes are unpublished) | 2.18–2.25 | 198–464 d | MODEL |
| A3 the serial unary lookup, unlookup and factory batches, absent from the adder-only proxy | AUTHOR (uncosted in the proxy); what the cited log-depth lookup would recover is OPEN | 2.0–4.8 | 97 d | MODEL |
| A4 the paper's own floor | AUTHOR | 1.0 here (1.0–1.2 in general) | 97 d | PAPER + MODEL |

**If our items were fixed:** about 4.7×10⁴ days (3.8–5.6×10⁴), 480× the paper. That requires S1–S5 and keeps the
LP24 stand-in at 24 rounds. Without S5 it is 8.0–9.8×10⁴ days (829–1,006×).

Notes on the ladder:
- A1 measured from the S1–S4 state is ×88–200. Part of the Toffoli's 3.07× over its three-merge core is the three
  serial fix-ups. S5 removes those, without parallel surgery, so that part is OURS, not OPEN.
- With conventional surgery, parallelism per LP24 block is at most about 1.9 with the declared representatives,
  and 7.8 with balanced ones (`compiler/_scratch/cainxu-sys-20260926/te/GAP_LEDGER.md:167-176`). The rest of A1
  needs the unconstructed joint high-rate surgery.
- A3's upper end leaves out the I/O term 4(2q_a + q_w) τ_s of the paper's own lookup rule (`main.tex:680`):
  8,272 τ_s, about 110 s per lookup at 13.33 ms. That is defensible only because the time-efficient architecture
  has no memory I/O. Under the paper's rules (1–3 τ_s per Toffoli), the unary lookup alone takes 13.6–40.9 s, and
  127–287 days with the adder and factory batches.
- Corroboration, not a result: the old scratch kernel with parallel surgery withheld (`g35_bser`) took 6,792 s per
  lookup-addition, i.e. 39,826 days at 506,616. It already had S1–S5. The model's 7,963 s (6,422–9,480) agrees.
  But that kernel was reduced and rewritten by qopt passes, so this is weak evidence.
- The old M1–M4 `.qppm` passes act on the unary-iteration nodes. Those are 0.16 % of the compiled total and about
  9 % of the OURS-removed state, so they are worth at most 1.1× there. They become about 2.5× only after A1, when
  the lookup dominates. History only, from the withdrawn kernel: of the fork's 2.47× (462.3 → 186.9 s), M1–M4
  proper were about 1.73×; the rest was R2 scheduling flags. They are not Lean-proved, not in the canonical
  compiler, and their new syntax has no Lean semantics.
- Program choices outside the exponentiation (OURS): coset preparation is a full multiplication, which GE2019
  calls negligible; a cheaper construction for our coset form is not yet shown. The IQFT is coherent over an
  unrecycled exponent register, while the cited circuit is semiclassical (about 3 days, MODEL). Under S4 alone
  these two become about 165–200 days and about 340 days (MODEL); S5 would roughly halve that. Either way each is
  comparable to the whole paper budget.
- `pipeline-carry` is OPEN and unquantified. Its likely target overlaps S1 and S3.

## 6. Space

### 6.1 Logical layout (COMPILED from `paper_point.inputs` and `cxLayout`, `CainXu2026.prog:215`)

| Zone | Logical qubits | Share | Owner of the size |
|---|---:|---:|---|
| p coset register (2·pieceLen + 1) | 4,173 | 7.2 % | program; about 2× the 2,086-bit value |
| w coset register | 4,173 | 7.2 % | program |
| `ancZone` (QCLA ancillas) | 4,173 | 7.2 % | an in-place QCLA needs about 2n; the paper counts n − 2 lg n = 2,026 (AUTHOR omission) |
| `addrZone` = 418 windows × 84 | 35,112 | 60.7 % | OURS: windows run serially and each uncomputes its zone, so one 84-qubit zone would serve all |
| `acc`, `add` (coset-preparation work) | 4,173 | 7.2 % | OURS: idle after coset preparation, never reused |
| exponent register + record copy | 6,060 | 10.5 % | OURS: coherent, unrecycled exponent; the cited GE2019 form recycles |
| control | 1 | | |
| **total** | **57,865** | | 7.0× the paper's processor count of 8,215 (GE2019's 3n + 0.002 n lg n plus n − 2 lg n at n = 2048; MODEL from PAPER, `main.tex:774`) |

### 6.2 Physical qubits

| Quantity | Value | vs 102,000 | Level |
|---|---:|---:|---|
| paper, P = 1,160 (γ = 2; range 98k–130k) | 102,000 | 1.00 | PAPER (`main.tex:230, 780`) |
| our reproduction of the paper's model | 105,408 | 1.03 | MODEL |
| **data register, 40 LP24 blocks × 5,278** | **211,120** | **2.07** | COMPILED (report l.6) |
| data + one full extraction band per block (40 × 3,822) + CCZ patch | ≈ 380,000–400,000 | 3.7–3.9 | MODEL |
| data register alone in the paper's one-basis convention (40 × 7,177) | 287,080 | 2.81 | MODEL |
| data + active CCZ patch in the paper's one-basis convention | ≈ 307,000–318,000 | 3.0–3.1 | MODEL |
| one shared address zone, data only (16 blocks) | 84,448 | 0.83 | MODEL |
| plus reusing `acc`/`add` (13 blocks) | 68,614 | 0.67 | MODEL |

- **A machine of about 102,000 atoms cannot hold our data register.** That is OURS (layout), not the code: LP24's
  rate of 0.28 is close to the paper's 20–30 %.
- Peak live ancillas per leaf, simulated on the listing text (MODEL): a Toffoli trip takes 24,029 = CCZ patch
  15,834 + workspace 257 + two round bands 7,644 + 294. The Cuccaro UMA takes 34,879, the lookup leaf 29,197.
  The simulator uses an optimistic tie-break and was not run at the exact lookup point.
- The `ancilla:` headers (3.9×10¹⁸ for the program) count SSA address frames, not simultaneously live qubits. C6
  checks live counts, not frames.
- Every loop whose trips request a CCZ runs at the period of its full body. So the schedule runs about one Toffoli
  at a time: **effective P = 1**. The 1,160 factories and the paper's parallel surgery are never exercised.
- Each CCZ state takes three whole LP24 blocks (15,834 qubits for 3 logicals). Each logical ancilla and each
  \|Y+> state takes a whole 5,278-qubit block. Each surgery round takes a fresh 3,822-qubit band. All of this is
  OURS (lowering). The paper packs P states into shared factory blocks at rate r (`main.tex:776`).
- Not charged at all: the factory itself (only its output patch and workspace are qubits), and the paper's
  resource zone (5 factory blocks × P/r plus cultivation codes). On that axis our figure is a lower bound. OPEN.
- Paper-side omissions (AUTHOR, unchanged):
  - only one basis of check ancillas is counted (`main.tex:774`); holding both adds 28 %, and reusing one basis
    costs a second readout and reset inside the 1 ms cycle;
  - an out-of-place ancilla count (2,026) sits beside an in-place adder depth; in-place needs about 4,073;
  - reservoir and reload atoms are not counted, although more than 50 % of realistic errors are said to be atom
    loss (`main.tex:192`);
  - the operation zone γ·6P/r is sized for a joint surgery the paper does not construct.
- Classical side: the paper budgets no decoders and no classical memory. Our serial schedule needs about one
  decoder per idle block (40) plus the active unit. No capacity-checked replay exists.

## 7. Noise and success probability

The paper-side findings are unchanged (MODEL from the paper's fits, lp24 memory). The physical error rate needed
for 90 % success:

| Convention | balanced RSA-2048 | space-efficient RSA-2048 |
|---|---:|---:|
| memory only, all shots (the paper's rule; the figure legend says 0.065 %) | 0.065–0.069 % | 0.061 % |
| memory only, per shot (9.2 shots) | 0.079–0.083 % | 0.074 % |
| memory + idle processor + five factory blocks, all shots | 0.052–0.055 % | 0.042–0.047 % |
| memory + processor + factory, per shot | 0.066–0.070 % | 0.054–0.059 % |

- None of these reaches 0.1 %. The text calls this "slightly reduced physical error rates" (`main.tex:224`). It is
  a 35 % reduction in p, about 176× in block error rate. AUTHOR.
- The factory code has slope 9 and the memory code slope 12. Lowering p to rescue RSA therefore makes the factory
  blocks dominate: about 10× the memory term at 0.065 %. "We take the memory zone error rate as an approximation
  for the total architecture error rate" (`main.tex:209`) holds for ECC on lp20 and fails for RSA on lp24.
- The CCZ error p_CCZ ≈ 1.1×10⁻¹⁰ is outside the budget: 0.73 expected faulty states over 6.5×10⁹ Toffolis (0.08
  per shot). With storage until consumption, the effective rate is nearer 10⁻⁹.
- The time-efficient point has no error budget. Borrowing rates from the paper's other codes gives 0.35–0.46
  expected block failures in 97 days and 0.53 faulty CCZ on the paper's own count; 3.5–4.2 block failures at
  d = 20.
- **Our compiled volume.** Absorbing f times more block-rounds at fixed success needs p lower by f^(−1/12) on an
  lp24-like slope (MODEL). Runtime alone: f = 661,173 gives 0.33×. After the OURS fixes (481×): 0.60×. With the
  paper's premises granted (2.0–4.8×): 0.88–0.94×. The first two figures are about our listing, not the paper.
  The old "0.055 % at our measured volume" was a kernel figure and is withdrawn.
- Proof side: since 2026-10-04 (commit `7f621e65`), CainXu's printed spec carries a located logical-error term
  pL·N_L + pT·N_T + pI·N_I beside the synthesis error E (`Semantic/Compilation/PrintedSpec.lean:11-31`, via
  `LocatedNoise`). This supersedes the 10-02 finding that CainXu had no located noise. But the counts are not
  evaluated at the point, the rates are hypotheses, and nothing ties N_L, N_T, N_I to the compiled listing.

## 8. Machine-spec sensitivity

All of this section is MODEL calibrated on the COMPILED listing (`sensitivity_notes.md`, verified). The model
writes each time literal of the listing as a sum of machine fields along its critical chain. The compiler's op
durations are machine fields (`compiler/lib/qec_to_sys/sysc_listing.ml:83-91, 1381`). The baseline match is exact
by construction. The independent evidence is the per-literal chain walks: every primitive literal is explained to
0 ns. Two parts are not explained by a chain walk:
- 30.5 % of the end (the doubled unlookup pitch) is modelled by one structural assumption, which the listing's
  arms confirm;
- 0.005 % is spread proportionally.

Off-baseline, the model is a linear extension of one critical chain. Under max-plus another branch can only take
over, so the model is a lower bound for the same schedule, and its thresholds are upper estimates. A recompile
could also choose different pitches (`adaptive-pitch`). **No compiled sensitivity point exists for the full
listing.**

### 8.1 Field shares (elasticity = share of the end)

| Field | Baseline | Elasticity | +10 % at | 2× at | Moves the paper's 1 ms cycle too? |
|---|---|---:|---:|---:|---|
| `gate2q_ns` | 20 µs | 0.958 | 22.1 µs | 40.9 µs | yes |
| `measure_ns` | 400 µs | 0.032 | ≤ 1.65 ms | ≤ 12.9 ms | yes |
| `reset_ns` | 100 µs | 0.0076 | 1.42 ms | 13.3 ms | yes |
| `decoder_latency_ns` | 1 ms | 0.0012 | ≤ 82 ms | ≤ 809 ms | no |
| `gate1q_ns` | 10 µs | 0.0008 | 1.31 ms | 13.0 ms | yes |
| `route_latency_ns` | 1 µs | 0.0001 | 0.85 ms | 8.5 ms | no |
| `pauli_frame_update_ns` | 1 µs | 2×10⁻⁶ | 52 ms | 520 ms | no |
| `magic_state_latency_ns` | 1 µs | 0 below the 30.66 ms slack | 8.35 s | 83 s | no |
| `factories` (P) | 1,160 | 0: no loop bound uses it | — | — | yes |
| rounds per surgery | 24 | 0.993 | — | — | yes |

- The profile differs from the withdrawn kernel's (gate layer 0.50, readout 0.32, decoder 0.05). In the full
  listing the decodes are off the critical chain (one per CX unit), and serial two-qubit gates inside the ladders
  dominate.
- No decode slack was measured, so the decoder and readout thresholds are upper estimates; the true thresholds may
  be lower.
- The rounds-per-surgery elasticity is about 1, although QEC rounds are only 3.5 % of the time. The reason is that
  each of the 24 merge rounds re-runs a whole ladder.

### 8.2 Two-qubit gate time (incl. transport when every gate needs a move)

Paper\* = 97 d × R / 1 ms, where R is our compiled round. This is the paper's runtime rescaled to the cycle that
the same primitives would give.

| gate2q | Runtime | Gap vs 97 d | Paper\* | Gap vs paper\* |
|---:|---:|---:|---:|---:|
| 0.2 µs | 3.29×10⁶ d | 33,968 | 50.0 d | 65,906 |
| 1 µs | 5.75×10⁶ d | 59,310 | 51.7 d | 111,275 |
| 5 µs | 1.80×10⁷ d | 186,018 | 60.2 d | 299,545 |
| **20 µs (base)** | **6.41×10⁷ d** | **661,173** | 92.2 d | 695,240 |
| 50 µs | 1.56×10⁸ d | 1,611,484 | 156 d | 1,000,301 |
| 200 µs | 6.17×10⁸ d | 6,363,040 | 476 d | 1,295,671 |
| 1 ms | 3.08×10⁹ d | 31,704,672 | 2,184 d | 1,408,408 |

The other single-field sweeps all stay inside this range of gap vs paper\*; the smallest is 154,871× at a 5 ms
reset. Over their full ranges:
- readout, 1 µs–5 ms: 6.21–8.78×10⁷ d;
- reset, 1 µs–5 ms: 6.37–8.79×10⁷ d;
- route, 0.1 µs–5 ms: 6.41–10.2×10⁷ d;
- decoder, 10 µs–100 ms: 6.41–7.20×10⁷ d;
- 1q gate, 0.1–100 µs: ±0.7 %.

### 8.3 Factory latency and P

- The listing charges `magic_state_latency_ns` = 1 µs. The `factory` and `factory_ccz` specs have `latency: 1000
  ns` (L171-174). There is no `240000000` literal and no batch option. The 240 ms batch existed only in the legacy
  R2 compiler (`compiler/lib/legacy_r2/rules2.ml:1998`), which the withdrawn kernel used. The 1 µs is our machine
  choice and favours the paper (OURS).
- Every CCZ request has at least 30.66 ms of slack before its patch is first used. Above that, the latency costs
  +0.08 % at 100 ms, +0.25 % at 240 ms (the paper's factory time, unpipelined) and +1.2 % at 1 s.
- P = 1,160 appears only as `factories: 1160 total`; no loop bound uses it. Changing P therefore does not change
  this listing. The paper's time does change with P (97 days at 1,160, 870 days at 100). The gap is 661,173× at
  P = 1,160 and 73,717× at P = 100 for the same compiled program. That change says nothing about our compile.

### 8.4 Rounds per surgery

| Rounds | Factor | Runtime | Gap vs 97 d |
|---:|---:|---:|---:|
| 13.33 (paper: 2d/3 at d = 20, `main.tex:211, 766`) | 0.559 | 3.58×10⁷ d | 369,399 |
| 16 (2d/3 at our d = 24) | 0.669 | 4.29×10⁷ d | 442,000 |
| 20 | 0.835 | 5.36×10⁷ d | 552,000 |
| 24 (listing) | 1 | 6.41×10⁷ d | 661,173 |

### 8.5 Joint scenarios

| Scenario | Round | Runtime | Gap vs 97 d | Gap vs paper\* |
|---|---:|---:|---:|---:|
| `Full/CainXu2026.machine` (compiled) | 0.951 ms | 6.41×10⁷ d | 661,173 | 695,240 |
| optimistic: 0.2 µs CZ, 10 µs readout, 1 µs reset, 0.1 µs 1q and route, 10 µs decoder | 15.6 µs | 673,024 d | 6,938 | 444,769 |
| optimistic + 13.33 rounds | 15.6 µs | 376,090 d | 3,877 | — |
| pessimistic: 200 µs per 2q incl. transport, 1 ms readout, 500 µs reset, 100 µs route, 10 ms decoder | — | 6.24×10⁸ d | 6.4×10⁶ | — |

### 8.6 Capacities

All capacities are 10¹² in the machine file, so C6 capacity is vacuous for qubits, gates and decoders. The data
register alone (211,120) exceeds the paper's 102,000. So at the paper's atom count there is no schedule without a
narrower program (section 6). Because the schedule is serial, the gate, decoder and factory demands are those of
one unit plus maintenance. Nothing binding can be derived without a capacity-checked replay. The withdrawn kernel's
capacity sweep (1 M atoms → 18×, etc.) does not carry over.

### 8.7 What this listing cannot answer without recompiling

- Factories P: only a capacity; the listing has no batching.
- Every capacity: all are unlimited.
- Rounds per surgery: the literal 24 is in every merge and round loop.
- A real factory latency.
- The pitches the compiler would choose at other latencies.
- Transport as its own field.
- `decoder_window_rounds`, `decoder_bandwidth`, `classical_memory`: unset.

## 9. Small machines and ECC (the title claim)

We have no program for these, in any dimension of the audit. The full-program listing above is the time-efficient
program on an LP24 stand-in with no memory/processor split. It bears on neither small machine. Our data register is
19× and 16× their atom counts, but that is not a finding against the paper.

- The Gidney 2025 circuit that the small machines run is already an audited program in this repo. The missing
  piece is only the architecture lowering: memory–processor teleport, low-rate `Z_i P` surgery, and the bb18
  factory.
- The only capacity-checked number is one LP24 extraction round: 8,147 qubits and 3.83 s, on a component machine
  whose 16 gate slots and serial 1 ms routes are our placeholder. It says nothing for or against the paper.
- The assembled title point, which the paper never states in one place: ECC-256 compilation (1),
  space-efficient, lp20, 9,739 atoms, 1,000 days at a 1 ms cycle, p ≈ 0.062 %, with all 1,200 of 1,200
  addressable logical qubits in use.
- For the balanced design, the authors' follow-up (arXiv 2607.28605) supplies a fixed, distance-certified extractor
  for the lp 3×5 processor that is smaller than the paper's own count. That closes the "dynamic surgery is not
  constructed" gap there. bb18 and lp24 are not treated.

**Cycle time against simultaneous two-qubit gates G** (MODEL; balanced lp24 machine, about 67,700 CNOTs per
stabiliser cycle; a 1 ms cycle with the paper's 20-layer colouring needs about 3,400 gates per layer):

| Primitive times (2q / readout / reset), ancilla policy | G = 150 | 500 | 1,000 | 2,000 | 3,400+ |
|---|---:|---:|---:|---:|---:|
| 20 / 400 / 100 µs, both bases held (not the paper's atom count) | 9.5 ms | 3.2 | 1.9 | 1.2 | 0.90 |
| 20 / 400 / 100 µs, one basis reused (the paper's atom count) | 10.0 | 3.7 | 2.4 | 1.7 | 1.40 |
| 50 / 550 / 250 µs, one basis reused | 24.2 | 8.4 | 5.0 | 3.3 | 2.60 |
| 200 µs per layer (today's cadence, `main.tex:175`), one basis | 91 | 28 | 15 | 7.8 | 5.0 |

The paper's one-basis atom count and its 1 ms cycle are jointly consistent only if readout plus reset take well
under 250 µs per pass. "A few hundred qubits" of high-fidelity gate region corresponds to the G = 150 column.

**Balanced RSA-2048 runtime** (MODEL; paper: 10,031 days = 27.5 years; one shot is 1/9.2 of each row):

| Change from the paper's setting (10 PPM per Toffoli, 13.33 rounds, 1 ms) | Days | Factor |
|---|---:|---:|
| 6 PPM per CCZ teleport instead of 4 (`main.tex:576` vs `:583`) | 12,037 | 1.20 |
| rounds = d = 20 | 15,046 | 1.50 |
| cycle 1.4 ms | 14,043 | 1.40 |
| cycle 4 ms | 40,123 | 4.00 |
| factory in series (+12 cycles per Toffoli) | 10,934 | 1.09 |
| reaction 10 ms per Toffoli | 10,783 | 1.07 |
| reaction 10 ms per PPM | 17,554 | 1.75 |
| moderate combination (12 PPM, 20 rounds, 1.4 ms, serial factory, 10 ms per Toffoli) | 27,294 | 2.7 |
| harsh combination (12 PPM, 24 rounds, 4 ms, serial factory, 10 ms per PPM) | 99,306 | 9.9 |

For the small machines the dominant knobs are cycle time and rounds per surgery. Reaction time matters only if
every PPM blocks.

**Slips in the paper** (AUTHOR, PAPER):
- 0.5·25 + 0.5·71 = 48 τ_s, but the paper prints 43. So the space-efficient RSA runtime is 4.8×10⁴ days, not
  4.3×10⁴.
- τ_s is 12, 13.33 or 15 cycles in different sections, for the same bb18 processor.
- The abstract says "a few days" for ECC on 26,000 qubits; the figure says 10 days.
- 67,000 (text) vs 68,000 (figure) atoms at P = 100.
- "5.3×10⁹ Toffolis" for Gidney–Ekerå 2019, which states 2.7×10⁹.
- Load-bearing references absent from `Library/`: Babbush 2026, Zhu 2024, Sahay 2025, Zhang 2025, Ismail 2025.

## 10. Decisions for the owner

1. **Order of the OURS fixes.** By yield (MODEL):
   - S2: phase fix-up once per unlookup. This is a `.prog` change or a general pass. It removes 61 %, and it is
     open whether the language can express a run-time-combined table.
   - S1: `fuse-fanout` on multi-logical blocks in the staged compiler, with sequential in-block ladders and C2
     instances on shared blocks.
   - S3 and the doubled row pitch: pitch loops per trip or level, and charge exclusive case arms at their maximum.
   - S4: a parallel or low-weight logical-measurement lowering, with no heaviest-arm charge.
   - S5: port the fork's patch-fold, transversal-readout and CCZ-twist ideas as verified passes.

   Which first?
2. **Parallel same-block surgery (A1).** Should it stay a named hypothesis with the result reported as
   conditional, or should we build a high-rate surgery primitive? It is the largest premise left after our fixes
   (×46–105).
3. **Lookup.** Implement the cited log-depth lookup, or keep the unary lookup and attribute A3 to the author's
   uncosted proxy?
4. **Code stand-in and rounds.** Keep LP24 at 24 rounds, or switch to a d = 20 code with 2d/3 rounds, so that the
   ×2.25 is separated from the paper's rule? Rounds carry 99.3 % of the runtime.
5. **Layout.** Shrink to one shared address zone and reuse `acc`/`add` (211,120 → 68,614 data qubits, MODEL)?
   Without this, no schedule fits the paper's atom count.
6. **Factory model.** Add a factory batch time as a machine field instead of the 1 µs latency? Also delete or
   refresh the stale kernel-era `System/CainXu2026.{inputs,machine,vm.json}` and the README link.
7. **Runtime contracts.** The sysspec contracts (4×10¹⁸ ns) would make any VM replay refuse. Set real contracts,
   or record the refusal as expected?
8. **Provenance.** Commit the compiler state that produced the listing, and track the `CainXu2026.sysprog/` stage
   folder.
9. **Open checks and proofs.** Close C5 (40) and C6 trips (35 loops). Instantiate `cx_top_semantic` at the paper
   point. Link `.qppm → .qec → .sysprog` in Lean.
10. **Heavy runs.** A VM replay of a 362.7 MB listing is untested for memory. Past CainXu replays took about 30 GB
    each, one at a time. Also wanted: compiled sensitivity points for `gate2q_ns` and rounds per surgery.
11. **Scope.** Build the balanced or space-efficient architecture, and decide whether ECC-256 is in scope. Without
    that, nothing compiled bears on the title claim. Add Babbush 2026, Zhu 2024, Sahay 2025 and Zhang 2025 to
    `Library/`.
12. **Noise convention.** Per shot or over all shots? Memory only (the paper's rule), or all blocks plus CCZ?

## 11. Files

- Listing: the installed stage folder `FormalRV/Audit/CainXu2026/CainXu2026.sysprog/` (362.7 MB joined, md5 `939f3f31…`; installed, not committed). Its
  stage folder is `FormalRV/Audit/CainXu2026/CainXu2026.sysprog/`, which is untracked.
- Provenance and verdicts: `System/README.md`, `System/Full/README.md`, `System/Full/final_compile_run3.report.txt`,
  `final_compile_run3.stderr.log`, `final_compile_run3.compiler_head.txt`, `final_compile_run3.compiler_dirty.txt`.
- Runtime at the point: `System/Full/runtime_at_paper_point.txt`, `System/Full/runtime_breakdown_at_paper_point.txt`,
  `System/Full/CainXu2026.paper_point.inputs`, `System/Full/CainXu2026.machine`.
- Evaluators: `FormalRV/Audit/GidneyEkera2021/Resource/Tools/sysprog_span.py` (program level),
  `Resource/Tools/gap_audit_2026_10_02/span_tree.py` (call chain).
- 2026-10-05 notes and verifier reports, `gap_audit_notes_2026_10_05/`; scripts and outputs, `../Tools/gap_audit_2026_10_05/`:
  - `breakdown_notes.md` / `breakdown_verify.md`: call tree, component table, looseness;
  - `attribution_notes.md` / `attribution_verify.md`: the ladder, with the S4/S5 split;
  - `space_checks_notes.md` / `space_checks_verify.md`: layout, physical qubits, checker verdicts, proof links;
  - `sensitivity_notes.md` / `sensitivity_verify.md`: the calibrated model and sweeps.

  Scripts: `breakdown_work/`, `attribution_*.py`, `space_checks_work/`, `sensitivity/`.
- 2026-10-02 notes: `gap_audit_notes_2026_10_02/`. The paper-side ones still hold: paper claims, paper
  assumptions, noise budget and time-gap floor. Their kernel-based time, space and sensitivity figures are
  withdrawn.
- Proofs: `Semantic/FullState/Top/Semantic.lean` (`cx_top_semantic`), `Semantic/Compilation/PrintedSpec.lean`,
  `Semantic/Validation/PaperPointRequires.lean`.
- Old scratch ledger, for history only: `compiler/_scratch/cainxu-sys-20260926/te/GAP_LEDGER.md`.
