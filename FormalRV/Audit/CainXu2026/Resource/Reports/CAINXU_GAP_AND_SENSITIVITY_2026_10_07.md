# Cain–Xu 2026: gap report and machine-spec sensitivity (2026-10-07)

[Resource index](../README.md) · [System stages](../System/README.md) · [milestones](../System/Milestones) ·
[parallel-surgery plan](plan_2026_10_06_parallel_surgery/README.md) · [previous report (2026-10-05)](CAINXU_GAP_AND_SENSITIVITY_2026_10_05.md)

Paper: *Shor's algorithm is possible with as few as 10,000 reconfigurable atomic qubits*, arXiv 2603.28627
(`Library/2603.28627/source/main.tex`, cited as `main.tex:LINE`).

This report supersedes the 2026-10-05 report for every time figure. That report measured the listing of
2026-10-04 (6.41×10⁷ days); this one measures milestone M6, the same full program after the fixes S1–S4 of
the 10-05 plan, S2's program edit, and the S-CCX front end. Sections 6, 7 and 9 of the 10-05 report (space,
noise, small machines and ECC) are not repeated here and still apply, with the correction in section 9 below.

## Evidence levels

| Label | Meaning |
|---|---|
| COMPILED | A declared span or checker verdict of a full-program listing that every refusing checker of the staged compiler accepted. The C6 span check proves the static schedule ends inside the declared span. Not a VM measurement. |
| DUMP-CHECKED | A listing whose compile was refused by a checker defect, re-checked from its dump with the fixed checker. Not an accepted compile. |
| VM-VALIDATED | Accepted by the independent resource VM. **No CainXu figure in this report is VM-validated yet** (section 2.3). |
| MODEL | Arithmetic or a model on COMPILED constants or on the paper's numbers. |
| PAPER | Text or figure of the paper. |

Owners: **AUTHOR** (the paper omits, assumes or mis-accounts), **OURS** (our program, compiler, VM or machine
file is weaker than achievable, or unfinished), **OPEN**.

All times are at the Lean-proved RSA-2048 point (`System/Full/CainXu2026.paper_point.inputs`: bits 2,086,
606 multiplications, 418 lookup-additions per multiply-add, W = 2,048, windows 5 + 5), 506,616
lookup-additions in all.

## 1. Summary

1. **The whole program compiles, and every refusing checker accepts it.** Milestone M6 (2026-10-07) is
   the full `CainXu2026` program through `.prog → .qppm → .qec → .sysprog`, nothing pruned, in 3,722 s
   (the first full compile, on 2026-10-04, took 12,521 s). COMPILED.
2. **Declared runtime: 5.72×10⁵ days** (COMPILED), down from 6.41×10⁷ days on 2026-10-04 (×112). One
   lookup-addition takes 96,735 s (1.12 days); the 506,616 of them are 99.2 % of the program.
3. **Against the paper.**

   | Paper figure | Architecture | Circuit | Our compiled figure is |
   |---|---|---|---:|
   | 97 days | time-efficient, P = 1,160, parallel surgery **assumed** | Gidney–Ekerå 2019 | 5,900× |
   | 1.0×10⁴ days | balanced, sequential surgery **constructed** | Gidney 2025 | 57× (different circuit) |
   | 4.3×10⁴ days | space-efficient, sequential | Gidney 2025 | 13× (different circuit) |

   Our program is the Gidney–Ekerå 2019 windowed circuit, the circuit of the 97-day figure, so that is the
   like-for-like comparison. The sequential figures use a different circuit and are given for orientation.
4. **What the 97 days rests on.** The paper constructs only one-operator-at-a-time ("low-rate") surgery
   (`main.tex:194, :446`). The 97 days assumes that "up to P Toffoli gates are executed in parallel using
   high-rate surgery" (`:218`) and declines to give circuits (`:755`). We designed that construction for
   LP24 and checked its first questions (section 8); none of it is compiled yet. **AUTHOR** (unsupported
   assumption), with our construction in progress.
5. **The remaining gap per lookup-addition is 96,735 s against the paper's allowance of 16.54 s**
   (5,850×). Its three parts are the lookup (39,814 s), the adder (28,319 s) and the unlookup (28,596 s).
   All three are sequences of single-operator surgeries of 24 rounds each. Parallel surgery (the paper's
   assumption) and the product ladders of S1 phase 2a (ours, in progress) are what would shrink them.
6. **Sensitivity (COMPILED, two points so far on the M6 pipeline).** The runtime is linear in the
   two-qubit gate time: 4,000 days + 26,480 days per µs (exact to 4 digits on three points). At the
   machine's 20 µs that is 99.3 % gate-bound. Measurement-time and decoder-latency points are compiling.
7. **Not yet verified:** the independent VM (waiting for three VM changes, section 2.3); the C5 report-only
   separations (32 not proved); the paper-faithful factory contract (M7, section 9).

## 2. What was compiled and checked

### 2.1 Provenance (M6, `System/Milestones/M6_s2_sccx_all/`)

| Stage | What | md5 (joined) |
|---|---|---|
| `.prog` | S2: `cxPhaseFixup` uses one record-parity grid per unlookup (`maskedPhaseParity`, GE2021's gadget) instead of one masked pass per word bit; Lean re-proof installed (6e7c9741) | — |
| `.qppm` | S-CCX front end (formalrv-53): each Toffoli through one \|CCZ⟩ state, Lean-pinned (f6a1f1a9) | `796da879` |
| `.qec` | R1 with the installed option list plus `fuse-fanout`; family merges on LP24 are extracted per block of the members' block range (`over`), their table-selected bits stated as host input (`mask=input`) | `e26221a8` |
| `.sysprog` | staged compiler at `b7453179`; options: GE2021's set + `adaptive-pitch, independent-trips, fan-ladders, presence-split, dyadic-clocks, min-arms, reserve-maintenance`; background maintenance | `588bc66b` (491 MB) |

Machine `System/Full/CainXu2026.machine` as it was for M6 (kept in the milestone folder): qubits, gates and
decoders at 10¹², classical, ancilla and routing bandwidths at 10⁶ per µs, gate 10 / 20 µs, readout 400 µs,
reset 100 µs, decoder 1 ms, 1,160 factories with the earlier factory contract (section 9). The 10-05 report
called this machine "unlimited"; the three bandwidths are finite (VM owner's correction, 2026-10-06).

### 2.2 Checker verdicts (`compile.report.txt`)

| Check | Verdict |
|---|---|
| C2 templates | 7,644 helper checks, 287 merges match the declared LP24 code |
| C2 families | 59 emitted family-merge instances measure the declared product, 44 with members sharing a block |
| C4, K4–K6 | every unit; 252 unit comparisons keep the operations |
| C6 capacity | 12,408 segments within every service and the live-ancilla budget |
| C6 trips | 227,645 conflicting trip pairs proved in order; 0 not proved, 0 unverified |
| C6 spans | 5,584,416 ends proved within their unit's span; 0 not proved |
| L1 | every round helper measures its declared rows; 14,800 representative alternatives |
| L2 | 290 census entries equal the `.qec` demand, 38 exceed it |
| L3 | 927 decode bands tiled exactly; 939 orders proved, 0 open |
| C5 (report-only) | 11,917 separations proved, 43 not proved; 11 of the 43 closed since by prover facts (397617d6); the 32 left are in `cxIQFTRead`, and a search at the paper point finds no violation |

### 2.3 What is not verified

- **The VM.** The installed resource VM has two confirmed soundness holes (found 2026-10-06, fixes in their
  gate), and it does not yet hold a magic request for its own factory's latency. The CainXu run waits for all
  three. Until then every figure here is compiler-checked only.
- **Fault tolerance** is out of scope (owner rule): the checks are for the ideal circuit.
- **C5** is report-only; 32 separations are open (above).
- **The paper-faithful factory contract** (M7) is queued (section 9).

## 3. The paper's claims

| Architecture | Benchmark | Atoms | Runtime | Circuit | Surgery |
|---|---|---:|---:|---|---|
| space-efficient | RSA-2048 | 11,033 | 4.3×10⁴ days | Gidney 2025 | sequential, constructed |
| balanced | RSA-2048 | 13,255 | 1.0×10⁴ days | Gidney 2025 | sequential, constructed |
| time-efficient, P = 1,160 | RSA-2048 | 102,000 | 97 days | Gidney–Ekerå 2019 | parallel, **assumed** |

(`main.tex:79-80, :218, :226, :230, :780`; the ECC-256 rows and the reproduction notes are in the 10-05
report, section 3.)

- **The 97 days is an adder proxy.** The appendix has no lookup, coset or QFT term and builds the speed-up
  from adder depths only (`:751, :780`). At our 506,616 lookup-additions it allows **16.54 s per
  lookup-addition** (MODEL).
- **Its parallel surgery has no construction in the paper.** "Our goal is not to specify concrete circuits
  or instruction sets" (`:755`). The cited high-rate-surgery construction (Zheng et al., arXiv 2510.08523)
  gives a merged code for same-type logicals; the paper itself says no low-overhead construction is known
  for mixed X/Z layers (`:439`), and 78 of 84 adder Toffoli layers of our program are mixed. Details in
  section 8 and in the plan folder.

## 4. Where the 5.72×10⁵ days go (COMPILED)

| Component | Calls | Each | Total | Share |
|---|---:|---:|---:|---:|
| `cxModExp` | 1 | 567,214 d | 567,214 d | 99.22 % |
| ↳ `cxMultiplication` | 606 | 936.0 d | | |
| ↳↳ `cxMultiplyAdd` | 2 per multiplication | 468.0 d | | |
| ↳↳↳ `cxLaAt` (lookup-addition) | 418 per multiply-add | **96,735 s** | | |
| ↳↳↳↳ lookup `unaryQROMSegCoh` | 1 | 39,814 s | | 41 % |
| ↳↳↳↳ adder `qclaRunwayAddC` | 1 | 28,319 s | | 29 % |
| ↳↳↳↳ unlookup `cxUnlookup` | 1 | 28,596 s | | 30 % |
| `cxIQFT` | 1 | 4,086 d | 4,086 d | 0.71 % |
| `cosetPrepFromZero` | 2 | 174.5 d | 349 d | 0.06 % |
| `cxExpMeasure`, Hadamards | | | < 0.01 d | |

Source: `System/Milestones/M6_s2_sccx_all/runtime_breakdown_at_paper_point.txt`.

## 5. Attribution ladder (what each fix bought)

| Step | Program | Lookup-addition | Evidence |
|---|---:|---:|---|
| 2026-10-04 listing (installed then) | 6.41×10⁷ d | 126.6 d | COMPILED |
| + S3 (adder: `presence-split`, `dyadic-clocks`) + `min-arms` | 5.96×10⁷ d | 117.7 d | DUMP-CHECKED (M2b) |
| + S1 phase 1 (`fuse-fanout`) + S4 (`fan-ladders`) | 7.78×10⁶ d | 15.36 d | DUMP-CHECKED (M3/M4) |
| + S2 (one parity grid per unlookup) + S-CCX + per-block family extraction + `reserve-maintenance` | **5.72×10⁵ d** | **1.12 d** | **COMPILED (M6)** |

Per component of a lookup-addition:

| Component | 2026-10-04 | M4 | M6 | What moved it |
|---|---:|---:|---:|---|
| lookup | 38.5 d | 0.91 d | 0.46 d | S4 fan ladders; per-block extraction (one parent round per block, not per member: 70.4 s → 23.9 s per merge) |
| adder | 10.75 d | 0.33 d | 0.33 d | S3 |
| unlookup | 77.4 d | 14.1 d | 0.33 d | S2 (the phase fix-up no longer loops over 2,048 word bits) |

The milestone folders record every refused attempt and its cause: four checker defects of the staged
compiler (all fixed, each found by a refusal, none accepted a wrong listing), one missing system-spec entry
of ours, and one memory kill. The compile time went from 12,521 s to 3,722 s on the way.

## 6. The remaining gap

Per lookup-addition: 96,735 s compiled against the 16.54 s the 97 days allows (5,850×).

| Item | Owner | Status | Effect |
|---|---|---|---|
| A1 parallel surgery: P Toffolis per 3 surgery cycles | **AUTHOR** (assumption without construction) | our construction designed and in phase 1 (section 8) | MODEL ×3.8–4.5 on the program after S2 and S1 phase 2 |
| S1 phase 2a/2b: product ladders (one guarded ladder per block instead of one fan ladder per member; then a guarded-leaf fan tree) | OURS | approved; 2a's lowering in progress; needs R1 source frames (mine, next) | the lookup's member ladders, 0.985 s per merge round today |
| A2 rounds per surgery: 24 (code distance, our rule) vs the paper's 2d/3 | AUTHOR / OPEN | 2d/3 as a sensitivity folder (to compile) | ≤ ×1.5 |
| IQFT 4,086 days | OURS | not yet studied | 0.7 % of the program |
| Factory contract | — | paper-faithful contract applied, M7 queued (section 9) | expected small |

The previous report's model ladder (S1–S5) is now replaced by compiled steps up to S4 and S2; S1 phase 2 and
S5 remain.

## 7. Machine-spec sensitivity (COMPILED on the M6 pipeline)

Each point is a full compile with M6's `.qec`, compiler and options, one machine field changed
(`System/Sensitivity/<point>/M6/`). The 10-05 report's points were on the old pipeline and are superseded.

| Machine change | Runtime | vs M6 | Gap to 97 d |
|---|---:|---:|---:|
| base (2q gate 20 µs) | 5.72×10⁵ d | ×1 | 5,900× |
| 2q gate 100 µs | 2.69×10⁶ d | ×4.71 | 27,700× |
| 2q gate 5 µs | 1.74×10⁵ d | ×0.305 | 1,800× |
| readout 400 µs → 1 ms | compiling | | |
| decoder 1 → 10 ms | compiling | | |

- **Linear in the gate time:** 4,000 d + 26,480 d per µs, on all three points (MODEL fit, residual < 0.1 %).
  The remaining program is gate-bound: the surgeries' ladders and fan trees are long sequences of two-qubit
  gates. On the old pipeline the same ratio was ×4.84, so the fixes did not change the character, only the
  scale.
- The 2q gate point with the earlier factory contract is kept as `gate2q_100us/M6_old_factory_contract` when
  the paper-contract rerun lands.

## 8. Parallel surgery (gap A1)

Owner decisions (2026-10-06): try parallel lattice surgery on LP24, follow the authors' cited construction,
design and verify a general pass, and express high-rate surgery **syntactically at the `.qec` layer**; fault
tolerance is out of scope ("focus on a correct compilation"). Design: `plan_2026_10_06_parallel_surgery/
DESIGN_parallel_surgery.md` (revision 4); phase 0: `phase0/GATE_rev4.md`.

- **Construction followed:** the support hypergraph of the cited high-rate surgery paper, one layer
  (no thickening), bridges for two-block products, mixed X/Z layers split into letter-consistent windows
  (×1.04).
- **Real windows** (COMPUTED, 64 products, one layer): 54,000–106,000 ancilla qubits and 19–35 million
  syndrome bits per window.
- **Blocker:** text size. With LP24's declared logical basis, 1,228 distinct parts at 64 products per window
  would be gigabytes of `.qec`. LP24 has a shift symmetry of order 91 (1,456 of 1,480 logicals in 16 orbits);
  an orbit-aligned basis would make each part one family of rows (0.43 MB for the adder's Z side). A study
  of that basis is the next step before any decision to adopt it.
- **Gap statement.** Asserted by the paper: one window of 2d/3 rounds per layer and an ancilla ratio γ = 1–3
  (`:766, :778`). Provided by the cited constructions: same-type windows (H), with our own lemma for one
  letter per block. Unsupported: the "1–2×" figure attributed to Zhang–Li is not in that paper; no reference
  read supports 2d/3 rounds for a parallel layer; γ for mixed ZX layers; bridges, reaction time, the Pauli
  frame and run-time gadget construction are not charged by the paper.

## 9. Factory contract and the other sections of the 10-05 report

- **Factory (owner decision 2026-10-07: as consistent as possible with the paper).** `spec factory_ccz` now
  has the paper's batch latency, 240 ms (8 × 15 × 2 cycles at 1 ms, `:763, :780`), and a workspace of 46
  qubits per state (five factory blocks of 5,220 and 580 cultivation patches of 73, `:270, :614, :626,
  :774, :776`, less the three output blocks). The CCZ output stays in three LP24 blocks (our layout,
  labelled OURS, an overcharge), and the T factory of our IQFT synthesis stays (no paper counterpart, OURS).
  Derivation: `System/Full/README.md`. The staged compiler holds each request for its own factory's latency
  with the option `factory-holds` (now in CainXu's list). **M7**, M6 on this contract, is queued; it
  replaces M6 as the base figure when it lands.
- **Space, noise, small machines and ECC** (10-05 sections 6, 7, 9): unchanged as findings. The space
  section's live-ancilla figures were of the old listing and are re-measured with the VM run.

## 10. Open items and decisions

| Item | State |
|---|---|
| VM run of M6/M7 | waits for the VM owner's fixes (two soundness holes, per-kind magic holds) |
| M7 (paper factory contract) | queued after the sensitivity chain |
| Sensitivity: readout, decoder points; then all points on the factory contract | compiling |
| S1 phase 2a (product ladders) | staged lowering in progress (formalrv-89); R1 source frames for `mask=input` cells next (mine) |
| `prefetch-magic` (owner decision 2026-10-07) | `.qec` syntax and admission done (6591f030); the pass is formalrv-89's |
| Parallel surgery | orbit-basis study, then phase 1 (`.qec` syntax) |
| Small machines and ECC | not started (formalrv-70 after its Gidney results) |

## 11. Files

- `System/Milestones/M6_s2_sccx_all/`: command inputs, compile report and log, runtime and breakdown, the
  machine and system spec it used; earlier milestones M1–M5 beside it with their refusals.
- `System/Sensitivity/<point>/M6/`: the sensitivity compiles.
- `plan_2026_10_06_parallel_surgery/`: parallel-surgery design, phase 0 and its gate.
- `plan_2026_10_05/`: the S1–S5 plan.
