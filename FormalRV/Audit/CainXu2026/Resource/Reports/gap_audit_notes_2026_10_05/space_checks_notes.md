# CainXu2026 full listing: space, what the checks establish, proof links (key: space_checks, 2026-10-05)

Paths: `R` = `FormalRV/Audit/CainXu2026/Resource`, `F` = `R/System/Full`, `LST` = the listing
`scratchpad/final3/CainXu2026/CainXu2026.sysprog` (md5 939f3f31d6de7d8fc09334d940f6acf4, matches
`R/System/README.md:15`), `W` = `scratchpad/report2/space_checks_work` (my scripts and outputs).
Read-only on the repo; no compile, lake or VM. Labels: COMPILED = text or checker verdict of the accepted
listing; MODEL = my arithmetic or simulation on that text; PAPER = main.tex.

## 1. Space

### 1.1 Data register (COMPILED)

- `F/final_compile_run3.report.txt:6`: "the data register (ctrlWire + 1480)/1480*5278 is 211120 of the
  machine's 1000000000000 qubits (the live ancillas on top are the VM's peak)". 40 LP24 blocks x 5,278.
- LP24 numbers in the listing: `spec maintenance` block_qubits 5278, measure_qubits 3822, round 951,000 ns
  (LST line 169-170); `spec factory_ccz` output_qubits 15834 (= 3 x 5278), workspace 257 (LST 173-174).
- Logical width at the point = ctrlWire + 1 = 57,865 (`CainXu2026.prog/main.prog:1`, inputs `ctrlWire=57864`).
  Layout from `F/CainXu2026.paper_point.inputs` and `cxLayout` (`CainXu2026.prog/CainXu2026.prog:215`):

| Zone | Logical qubits | Share | Owner of the size |
|---|---:|---:|---|
| p coset register (regWidth = 2*pieceLen+1) | 4,173 | 7.2 % | program (lookup target is part of it) |
| w coset register | 4,173 | 7.2 % | program |
| ancZone (QCLA ancillas) | 4,173 | 7.2 % | in-place QCLA needs about 2n; paper counts n - 2 lg n = 2,026 (AUTHOR side omission, old report 4.2) |
| addrZone = numWinMul*zoneStride = 418 x 84 | 35,112 | 60.7 % | OURS |
| acc (coset-prep work) | 2,086 | 3.6 % | OURS (idle after coset prep, never reused) |
| add (coset-prep work) | 2,087 | 3.6 % | OURS (same) |
| exp register (numMults*wExp) | 3,030 | 5.2 % | OURS (coherent, unrecycled exponent; the cited GE2019 form recycles) |
| rec copy (cxExpMeasure CX target) | 3,030 | 5.2 % | OURS |
| ctrl | 1 | | |
| total | 57,865 | | |

- addrZone: `zoneStride(5,5) = 2*(10)+2^5+2^5 = 84` (`CainXu2026.prog:81`). `cxMultiplyAdd` loops `k < numWinMul`
  sequentially and each `cxLaAt` computes and uncomputes its window zone `addrZone + k*84`
  (`CainXu2026.prog/cxLaAt.prog`, `cxMultiplyAdd.prog`), so one 84-qubit zone would serve all 418 windows.
  The 418 disjoint zones are a layout choice of our `.prog`, not a property of the paper or of the compiler.
- Paper's processor logical count (PAPER main.tex:782): GE2019 count + (n - 2 lg n) = 3n + 0.002 n lg n + n - 22 =
  8,215 at n = 2048. Ours is 7.0x that.
- MODEL counterfactuals (blocks = ceil(L/1480), 5,278 each): one shared address zone: 22,837 logicals, 16 blocks,
  84,448 data qubits; plus reusing acc/add: 18,664 logicals, 13 blocks, 68,614 (the old kernel also had 13 blocks).

| Quantity | Value | vs 102,000 | Level |
|---|---:|---:|---|
| paper total, P = 1,160 (gamma = 2; range 98k-130k) | 102,000 | 1.00 | PAPER main.tex:230, 788 |
| our data register, 40 LP24 blocks | 211,120 | 2.07 | COMPILED (report line 6) |
| same, paper convention n + (n-k)/2 per block (7,177) | 287,080 | 2.81 | MODEL |
| data + one extraction band per block (both bases, 9,100) | 364,000 | 3.57 | MODEL (maintenance service sizes) |
| one shared address zone, data only | 84,448 | 0.83 | MODEL |
| + acc/add reuse, data only | 68,614 | 0.67 | MODEL |

### 1.2 Ancilla demands

Header `ancilla:` totals (W/header_eval.py, output W/header_eval.out; loop variables of callers at 0, frame
bases 0). These are SSA address frames: `P5 allocate: virtual groups -> ancilla indices (SSA cursor...)`
and C5 checks allocations "inside the frame it declares, [rv_anc, rv_anc + width)"
(`docs/design/QEC_TO_SYS_PASSES.md:68, 1018-1029`). They are the number of distinct ancilla addresses, NOT
simultaneously live qubits; the VM reuses physical ancillas (memory: .qec is SSA for ancillas).

| Unit | ancilla frame | c records | syndrome bits |
|---|---:|---:|---:|
| program | 3.90e18 | 1.20e16 | 1.35e19 |
| cosetPrepFromZero | 5.11e13 | 1.59e11 | 1.20e14 |
| cxModExp | 3.89e18 | 8.95e15 | 3.84e18 |
| cxLaAt (one lookup-addition) | 7.67e12 | 3.21e10 | 5.35e13 |
| unaryQROMSegCoh (d = 10) | 2.35e12 | 1.13e10 | 2.16e13 |
| cxUnlookup | 4.67e12 | 1.29e10 | 1.23e13 |
| qclaRunwayAddC | 6.50e11 | 2.47e9 | 2.40e12 |
| cxIQFT | 1.09e16 | 3.63e13 | 1.32e16 |
| qclaInitG per Toffoli trip | 2,515,940 | 6,639+720 | 2,201,472+275,184 |

The frame of one Toffoli trip (2.5 M addresses) is about 100x its live peak (24k, below): every surgery round
gets a fresh 3,822-address band. The program frame (3.9e18) exceeds the machine's 1e12 qubits; this is legal
because C6 checks live counts, not frames.

Peak live ancillas (MODEL on COMPILED text; W/live_sim.py, outputs W/live_sim.out). The listing does not
report it (report line 6 defers it to the VM; no VM ran). The simulator expands an authored unit at a point:
request/release_ancilla counts, request_magic workspace, round helpers as +3,822 for 951,000 ns (their
bodies: 3,822 requests at 0, 3,822 releases at 951,000; LST 2033334-2136533), loops at `every P`, trip clocks,
case arms, nested authored calls.

| Leaf | Peak live ancillas | Composition at the peak |
|---|---:|---|
| qclaInitG (any n; QCLA Toffoli) | 24,029 | CCZ patch 15,834 + workspace 257 + 2 round bands 7,644 + 6x(1+48) |
| qclaInPlace n = 8 (whole QCLA) | 24,029 | same; trips serial |
| cuccaroMAJ | 29,357 | |
| cuccaroUMA / relocAdder | 34,879 | CCZ patch 15,834 + 2 logical-ancilla LP24 blocks 10,556 + 2 round bands 7,644 + 257 + 12x(1+48) |
| unaryQROMSegCoh d=1 W=2048, d=3 W=8 (T all ones) | 29,197 | independent of d and W |
| cxPhaseFixup W=4 w=10 / powerProduct k=3 | 23,977 | |
| hadamards | 27,349 | |
| cxIQFTRead (2 reads) | 23,772 | |
| synthItemZ7 / synthItemZZ6 | 18,653 / 12,923 | |
| cxExpMeasure | 3,871 | |

Why the peak does not grow: every authored loop's period equals its body's full span and composites place
calls back to back (W/structure.txt; e.g. `qclaInitG ... for 0 <= k < n every 7030869000 ns` with span
`7030869000*n`; `qclaGLevel spans 7030869000*(n/2^s)`; `cxMultiplyAdd` loop period = cxLaAt span). The listing has
11 `request_magic` sites (grep of the authored part), all inside such loops. So the compiled schedule runs
about one Toffoli at a time: the 1,160 factories and the paper's parallel surgery are never exercised.

Estimated machine peak (MODEL): data 211,120 + maintenance bands for 40 data blocks 152,880 (if the VM's
`spec maintenance` charges 3,822 per live block, `QEC_TO_SYS_PASSES.md:1350`) + leaf peak about 35k (part of
which overlaps the maintenance bands of the blocks in the merge) = about 365k-400k physical qubits,
3.6-3.9x the paper's 102,000, at an effective parallelism P = 1 instead of 1,160.

What dominates and why:
1. The address zones (61 % of logicals, 24 of 40 blocks): OURS, program layout.
2. Exponent register + record copy + idle coset work registers (13 % of logicals): OURS.
3. One CCZ state = 3 whole LP24 blocks (15,834 qubits for 3 logicals in 4,440 slots, 0.07 % use): OURS lowering
   (`request_ancilla count=15834 patch`, authored_tail line 3 of qclaInitG); the paper packs P states into
   shared factory blocks at rate r (main.tex:784).
4. Extra logical-ancilla LP24 blocks per merge (5,278 each, up to 2 live in the Cuccaro UMA) and a fresh 3,822
   band per surgery round: OURS lowering.
5. Not charged at all: the factory itself (only the 15,834 output patch and 257 workspace are qubits; the
   240 ms batch is a compiler constant), the paper's resource zone (5 factory blocks x P/r + P/2 cultivation
   surface codes). Our figure is therefore a lower bound on that axis: OPEN.
6. Paper side (unchanged from the 2026-10-02 report): one stabilizer basis counted; CLA ancillas n - 2 lg n
   beside an in-place depth; operation zone gamma*6P/r unconstructed.

### 1.3 Small machines
11,033 (space-efficient) and 13,255 (balanced) RSA-2048 (PAPER main.tex:69-70, 618). Nothing in this
listing bears on them: it is the time-efficient program on an LP24 stand-in with no memory/processor split.
Our data register alone is 19x / 16x them. Not comparable, not a finding against the paper.

## 2. What the checks establish

Report `F/final_compile_run3.report.txt` (line numbers below), timings `F/final_compile_run3.stderr.log`.

| Check | Verdict | Plain meaning | Limits |
|---|---|---|---|
| C2 templates (l.1) | 7,644 helper checks, 287 merges match LP24 | each syndrome-extraction round and each lattice-surgery merge, simulated on stabilizers, measures what the .qec says | |
| C2 families (l.2) | **0 instances** | nothing to check: no family merges emitted (fuse-fanout off) | vacuous |
| C2 representatives (l.3) | 13,320 alternatives; 174 symbolic-index merges at one representative (5 for every block identification) | merges on `(...)%1480` logicals checked at one logical | 169 rest on template uniformity |
| side condition (l.66) | synthItemZZ20 commuting=required | a symbolic-index ZZ merge is defined only where factors commute; deferred to source preconditions | not checked by this chain |
| C4 (l.4, 67) | 83 units; group bounds in range | route before every 2q gate, request before use, release after | |
| C6 capacity (l.5) | 10,221 segments within every service and the live-ancilla budget | | machine capacities are 1e12 (unlimited): vacuous for qubits, gates, decoders; factories (1,160) never approached (serial schedule) |
| C6 qubits (l.6) | 211,120 <= 1e12 | data register fits | live ancillas and maintenance excluded |
| K4-K6 (l.7) | 249 unit comparisons | P4, P5, P6 keep each unit's operations | passes between C2 and P4 (decide_presences, peel-first, unroll-small) only via L2 census (design doc 1009-1011) |
| C5 (l.8-20) | 11,146 proved, **40 not proved** | distinct live ancillas get distinct addresses | open: QCLA P/G/C rounds trip separation and frame width (qclaPRounds, qclaPRoundsInv, qclaGRounds, qclaGRoundsInv, qclaCRounds, qclaCRoundsInv), cxIQFTRead pairs; searched at the paper point with no violation (handoff doc 2026-10-02 file, lines 229, 270): a point search, not a proof; record bands not covered by C5 |
| L1 (l.21) | helpers measure their rows; Y+ encoder 453,389 gates | emitted helper bodies are the checked templates | |
| L2 (l.22-62) | 285 census entries equal, 38 exceed, 2 compiler units without demand; synthRotnZ, synthRotpZZ unchecked | nothing demanded is missing; extra work is cat-band decodes (conservative for time) | counts work, not where it lands (F22) |
| L3 (l.63) | 929 decode bands tiled, 939 decode-after-write proved, 0 open | record discipline | |
| C6 trips (l.64) | 464,007 pairs ordered; **35 loops not compared** | cross-trip dependences | 35 loops unchecked |
| C6 spans (l.65) | 3,911,983 ends within declared spans, 0 open | the declared spans are proven upper bounds of the listing's own timing | bound, not the time a machine needs (no VM) |
| tables (stderr l.481) | "unbindable table reads: T, Tbar, synthAnc, synthBits" | contents of the lookup and synthesis tables are not in the listing | checks are symbolic over them |

Remaining unverified for this listing: C5 40; C6 trips 35 loops; C2 at one representative for symbolic
indices and the deferred commuting side condition; 2 walk units outside L2; pass-pairs before P4; no VM replay
of any kind (System/CainXu2026.vm.json is the deleted kernel's count-only report: `source ...pk20_m1234/cx.sysprog`);
no Lean certificate of this listing (prover-certificate export exists for GE2021 729 and Gidney2025 1,261 leaves
only, handoff 10-03); two missing passes (pipeline-carry refused, fuse-fanout refused downstream; F/README.md:21-31),
conservative for time only.

Provenance gaps (OURS): compiler working tree `03d76a3f` plus 47 modified and 1 untracked compiler files
(`F/final_compile_run3.compiler_dirty.txt`): the compiler that made the listing is not a commit. The
`CainXu2026.sysprog/` stage folder is untracked in git. Stale kernel-era files in `R/System`: `CainXu2026.inputs`
(bits=2077, cm=29), `CainXu2026.machine` (differs from Full), `CainXu2026.vm.json`; `R/README.md` still links
"Stage folders CainXu2026Kernel...".

## 3. Proof side

PROVED (READMEs; not rebuilt here):
- `CxTop.cx_top_semantic` (Semantic/FullState/Top/Semantic.lean): the `.prog` program meets its row, with the
  success bound `Pr >= 1 - ehTail - 1/2^ehB`.
- `.prog -> .qppm`: `gadgets_are_the_compilation`, `program_is_the_compilation` (58 gadgets + program verbatim the
  pass chain's output), `artifact_meets_spec_e2e` (Clifford+T budget <= 2e-9 per request, every point meeting
  `requires`, layout hypotheses), `artifact_meets_printed_spec` with located noise
  (Semantic/Compilation/README.md).
- `PaperPointRequires`: the top `requires` holds at the RSA-2048 point (bits 2086, cm 38, numMults 606,
  numWinMul 418) and the exact part of the success bound is >= 0.99. Same point as `F/CainXu2026.paper_point.inputs`.
- General SysPasses soundness lemmas (FormalRV/Compile/SysPasses: Allocation, Spans, Order, Census, Trips, Chain,
  Certificate, Capacity, ...): judgement-level, standard axioms per the handoff.

NOT linked:
- No theorem is instantiated at the paper point (only PaperPointRequires.lean exists; Gidney2025 has an
  end-to-end instantiation). Unchanged since 2026-10-02 (CainXu Semantic commits since: 632abacf, 7f621e65,
  ef3b6dd0 only).
- `.qppm -> .qec`: no Lean theorem relates `CainXu2026.qec` to `CainXu2026.qppm` (no Lean file names the .qec;
  grep). The general rulebook is not applied to this artifact.
- `.qec -> .sysprog`: no Lean statement about this listing; the checkers are OCaml, and the only Lean mentions of
  `CainXu2026.sysprog` are historical parser comments (QParamSys/Parser.lean:827, QParamSpecSys/Core/Spec.lean:253).
- Hence nothing proves that the 6.41e7-day span or the 211,120-qubit register belongs to a circuit that
  implements the proved semantics; the chain is PROVED to `.qppm`, checker-certified (unproved) below.
