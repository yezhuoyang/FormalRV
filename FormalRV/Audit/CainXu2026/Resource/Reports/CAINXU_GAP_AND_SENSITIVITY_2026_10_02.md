> **Superseded on 2026-10-05** by [CAINXU_GAP_AND_SENSITIVITY_2026_10_05.md](CAINXU_GAP_AND_SENSITIVITY_2026_10_05.md). Its time and space
> numbers came from a reduced one-lookup-addition kernel and are withdrawn; its paper-side findings are carried over.

# Cain–Xu 2026: gap report and machine-spec sensitivity (2026-10-02)

[Resource index](../README.md) · [System stages](../System/README.md) · [reader and verifier notes](gap_audit_notes_2026_10_02) · [scripts](../Tools/gap_audit_2026_10_02)

Paper: *Shor's algorithm is possible with as few as 10,000 reconfigurable atomic qubits*, arXiv 2603.28627
(`Library/2603.28627/source/main.tex`, cited below as `main.tex:LINE`).

## 1. Summary

1. **The paper is a cost model, not a circuit.** It multiplies published Toffoli counts by an amortised time per
   Toffoli on one lumped 1 ms cycle. It states no gate, readout, reset, transport, decoder, reaction or bandwidth
   parameter, and no decoder or parallel-gate count (`main.tex:177, 755`).
2. **The time-efficient point (97 days, 102,000 atoms, P = 1,160) is the one we audit.** The full Shor program
   exists as `CainXu2026.prog` and `CainXu2026.qppm`. The stages below that, `CainXu2026Kernel.qppm/.qec/.sysprog`,
   are not the full program: their `main` is a single call `cxLaAt(...)`, one lookup-addition. The full program's
   `main` calls `cosetPrepFromZero` twice, `cxModExp` (504,192 lookup-additions), `cxIQFT` and `cxExpMeasure`;
   no `.qec` or `.sysprog` of it exists in the working tree. The kernel takes 186.9 s per lookup-addition
   against the 16.62 s the claim allows: **11.2×**, or 1,091 days for the modular exponentiation by
   multiplication. That figure is conditional (section 3.4). Compiling the whole program is open work.
3. **The paper derives its 97 days without a schedule; ours is the schedule that measures the gap.** The
   paper's number is a serial baseline of about 1×10⁴ days divided by an adder-only speed-up of about 103. It
   sits at 1.0–1.2× a compiler-independent floor built from the paper's own cited constructions, with no room
   for Cliffords, reaction time, lookups, coset preparation or the QFT.
4. **The title claim (about 10,000 atoms) is untested by us.** We have no program, compile or VM run for the
   space-efficient or balanced architectures, and none for ECC-256. The 9,739-atom point is an ECC-256 point; the
   paper itself gives 11,033 atoms and about 118 years for RSA-2048 on the small machine.
5. **RSA-2048 does not meet the paper's 90 % success criterion at its headline error rate p = 0.1 %.** By the
   paper's own fits it needs about 0.065–0.07 %; with processor and factory blocks counted, about 0.07 % per shot.
6. **Machine-spec sensitivity of the gap (audited time ÷ the paper's 97 days).** The gap is 11.2× on the
   baseline machine and grows with every slower field: 17× at a 10 ms decoder and 78× at 100 ms; 12× at 100 µs
   transport and 22× at 1 ms; 33× at a 100 µs gate layer; 18× at 1 M atoms, and no schedule at the paper's
   102,000 (section 5). The two largest sensitivities are not machine fields: whether parallel surgery inside
   one code block is granted, and rounds per surgery.
7. **Almost all of the sensitivity is model-level.** Two compiled sensitivity points exist, both on a kernel
   generation that was later withdrawn. None exists for the current kernel, for any capacity, or for the small
   machines.

Completion for this paper: about 40 % of the end-to-end proof obligation for the time-efficient point (a
judgement, basis in section 6); 0 of 3 architectures compiled as a whole program; 0 of 2 small-machine benchmarks
started; 2 of 16 machine fields with a compiled sensitivity point.

## 2. Method and evidence levels

Nine independent readers covered: paper claims, paper assumptions, program fidelity, proof status, time gap, space
gap, noise budget, compiled sensitivity evidence, and a sensitivity model. Each was then checked by an
adversarial verifier against the primary sources, and a completeness critic resolved contradictions between them.
Of 138 findings, the verifiers corrected 55; this report uses the corrected versions.

Nothing was compiled, built or replayed for this report: the machine had too little free memory, and other
sessions held the shared build. All new numbers come from reading sources and from small Python scripts.

| Label | Meaning |
|---|---|
| PROVED | Lean theorem in the working tree (not rebuilt here) |
| COMPILED | OCaml compiler output on disk |
| VM count-only | VM replay that computes bounds and demands but **skips capacity checks** |
| VM checked | VM replay with capacities enforced |
| MODEL | arithmetic or a Python model |
| PAPER | text or figure of the paper |

Owner labels: **AUTHOR** (the paper omits, assumes or mis-accounts), **OURS** (our program, compiler or VM is
weaker than achievable, or unfinished), **OPEN** (not yet attributable).

## 3. What the paper claims and what we have

### 3.1 The paper's claims

| Architecture | Benchmark | Atoms | Runtime at 1 ms cycle | Circuit used | Reproduces from the paper's inputs? |
|---|---|---:|---:|---|---|
| space-efficient | ECC-256 (1) | 9,739 | 1.0×10³ days | Babbush 2026 | yes (72 τ_s × 9.0×10⁷) |
| space-efficient | RSA-2048 | 11,033 | 4.3×10⁴ days (118 years) | Gidney 2025 | atoms yes; time only with 43 τ_s, and the printed mix sums to 48 |
| balanced | ECC-256 | 11,961 | 264 days | Babbush 2026 | yes |
| balanced | RSA-2048 | 13,255 | 1.0×10⁴ days (27 years) | Gidney 2025 | yes (10 τ_s × 6.5×10⁹) |
| time-efficient, P = 100 | RSA-2048 | 67,000–68,000 | 870 days | Gidney–Ekerå 2019 | space yes (64.7k model); time not derivable |
| time-efficient, P = 1,160 | RSA-2048 | 102,000 | 97 days | Gidney–Ekerå 2019 | space 105,408 (+3.3 %, unexplained); time not derivable |

- The four small-machine atom counts reproduce exactly from N = n + ⌊(n−k)/2⌋ and the surgery table
  (`main.tex:213, 270, 466–481, 612–626`).
- Runtimes reproduce only with τ_s = 13.33 cycles (2d/3 at d = 20), although the bb18 processor has d ≤ 18 (12
  cycles) and the only surgery simulation used 15 (`main.tex:211, 452, 489`).
- For the time-efficient point: "Our goal is not to specify concrete circuits or instruction sets, but to provide
  an approximate resource estimate" (`main.tex:755`). The codes, their low-weight logical basis and the parallel
  surgery are "in preparation".

### 3.2 What the audit holds

| Item | Status | Level |
|---|---|---|
| `.prog`, `.qppm` of the time-efficient RSA-2048 program (58 gadgets + main) | present | — |
| Semantic top theorem `cx_top_semantic`, printed spec ‖Tr_anc(·)‖₁ ≤ E, success bound | proved in general form; **not instantiated at the paper point** | PROVED |
| `.prog → .qppm` compilation theorems | proved for the program artifact | PROVED |
| Logical resource counts | 27 of 49 gadget columns; program count at two toy points only | PROVED |
| Kernel `.qppm → .qec → .sysprog` (one lookup-addition `cxLaAt`) | compiled by a **scratch compiler fork** | COMPILED |
| Kernel VM replay | bounds only | VM count-only |
| Whole-program `.qec` / `.sysprog` | deleted in the working tree; predate the current `.qppm` | missing |
| Coset preparation | compiled once with an older fork: 2 × 27.9 days | COMPILED (old) |
| Inverse QFT | not compiled; about 20 days estimated | MODEL |
| LP24 and BB18 syndrome extraction components | 8,147 and 436 qubits per round | VM checked |
| Space-efficient or balanced architecture, ECC-256, factories as circuits | nothing | missing |

### 3.3 The headline number and its conditions

186.9 s per lookup-addition = lookup 162.6 + unlookup 13.38 + adder 10.64 (`te/sw/pk20_m1234/end.txt`; the VM
runtime bound is the same 186,888,087,444 ns).

### 3.4 Conditions on the 11.2×

Each of these must be stated beside the number.

- **Reduced program (a defect of ours, forbidden by the owner on 2026-10-02).** The Kernel stages were made by
  `compiler/_scratch/cainxu-sys-20260926/te/kernel_qppm.py`, which rewrites `program` to one `cxLaAt` call and
  prunes all other gadgets before compiling; the script's own header says "Not an audit artifact". The Kernel
  `.qppm` has no `.prog` source. Every number below the `.qppm` layer in this report is therefore one
  lookup-addition multiplied by the call count, not a schedule of the Shor circuit. The whole `CainXu2026.qppm`
  must be compiled to `.qec` and `.sysprog` with the compiler in `compiler/`; that work started on 2026-10-02
  (`compiler/_scratch/cainxu-full-20261002`).
- **Scratch compiler.** The stages come from `compiler/_scratch/pbc/tree`, not the canonical compiler. Nine of the
  R2 flags exist only in the fork. No Lean theorem covers this `.qec` or `.sysprog`.
- **Count-only VM.** `CainXu2026.vm.json` has `status: LOCATION_COUNT_ONLY` and "capacity and budget checks
  skipped". Its `scope` string says "Checks machine capacities", which is wrong. The system README's
  "VM-admitted" means count-only.
- **Unlimited machine.** `CainXu2026.machine` sets qubits, parallel gates and decoders to 10¹².
- **Parallel surgery granted.** The schedule runs up to 1,160 surgeries on logical qubits of the same LP24 blocks
  at once. The checking VM refused such loops (`LOOP_BORROW_OVERLAP`) on an earlier gadget test; no checked replay
  of this kernel exists.
- **Stand-in code.** LP24 [[5278, 1480, 24]] replaces the paper's unpublished time-efficient codes (d = 20, rate
  20–30 %). Each PPM is one extra check of weight in the hundreds with a single ancilla, `distance=unclaimed`.
- **Different parameter point.** The kernel inputs (cm = 29, 504,192 lookup-additions) are not the proved point
  (cm = 38, 506,616), and they fail the top `requires`. The effect on the headline is 0.5 % (1,090.6 vs 1,095.8
  days).
- **Factory time is a compiler constant.** The 240 ms / 1,160 batch time enters through
  `FORMALRV_MAGIC_BATCH_NS`, not through a machine field, and the VM does not check it. It is charged (4.3 s of
  the adder), not omitted.
- **Three machine files for one paper** disagree in every field (section 5.1).

## 4. Gaps, ranked

| # | Gap | Owner | Size | Level |
|---:|---|---|---|---|
| 1 | The 97-day point is a proxy, not a schedule; it sits at the floor of its own cited constructions | AUTHOR | floor 1.0–1.2× | PAPER + MODEL |
| 2 | Parallel same-block surgery for about 1,160 PPMs is assumed, not constructed | AUTHOR (assumption) + OURS (no primitive) | ×14.7 when withheld, on the older kernel | COMPILED (old) |
| 3 | Serial unary lookup is 87 % of our time; the paper cites a log-depth lookup and costs none | AUTHOR (not costed) + OURS (not implemented) | 162.6 of 186.9 s; 127–287 days under the paper's own rules | COMPILED + MODEL |
| 4 | No audited small-machine or ECC result: the title claim is untested | OURS | — | inventory |
| 5 | RSA-2048 misses 90 % success at p = 0.1 %; CCZ and non-memory blocks are outside the budget; the time-efficient point has no budget | AUTHOR | needs p ≈ 0.07 % | MODEL from the paper's fits |
| 6 | Block error rates are one-point extrapolations over about 5 decades, slope d/2 on an upper-bound distance, from d/2-cycle single-basis runs; surgery simulated for one bb18 gadget at p ≥ 0.4 % | AUTHOR | unknown | PAPER |
| 7 | Small-machine runtimes rest on an assumed 1 ms cycle with no decoder or reaction term | AUTHOR | 2.7×–9.9× bracket | MODEL |
| 8 | Our kernel space: 45.7 M (listing) to 72.6 M (VM bound) atoms against 102,000 | OURS (size), on an AUTHOR premise | 448×–712× | VM count-only |
| 9 | The 11.2× carries the conditions of section 3.4 | OURS | — | COMPILED |
| 10 | Rounds per surgery: 24 (ours) vs 13.33 (paper's rule, benchmarked once at 15 on d ≤ 18) | OPEN | ×1.8 = ×1.5 (rule) × 1.2 (stand-in code) | COMPILED |
| 11 | Time-efficient codes, basis and surgery are unpublished; we substitute LP24 | AUTHOR + OURS | — | PAPER + COMPILED |
| 12 | Our program is wider and longer than the cited circuit | OURS | 57,865 or 18,610 wires vs 8,215; QFT 2.55 M rotations; coset preparation 55.8 days | PROVED / COMPILED / MODEL |
| 13 | Space-accounting omissions in the paper | AUTHOR | +28 % if both ancilla bases are held; about 2,047 logical qubits for the in-place adder; reservoir atoms uncounted | PAPER + MODEL |
| 14 | Sensitivity evidence is model-level | OURS | 2 compiled points, both on a withdrawn kernel | inventory |
| 15 | Arithmetic and citation slips in the paper | AUTHOR | up to +12 % | PAPER |

### 4.1 Time: the 97-day point

**How the paper gets 97 days.** The appendix has no lookup, coset or QFT term. It says the speed-up is "compared
to the balanced architecture" (`main.tex:780`), and 1×10⁴ / 97 = 103. So the number is a serial baseline divided
by the adder's speed-up. Neither the baseline nor the factor is printed. The figure labels the circuit
"≈ 6,144 logical qubits, 5.3×10⁹ Toffoli gates", which is twice Gidney–Ekerå's own 2.7×10⁹ with no derivation.

**Floor.** From the paper's own inputs (Draper in-place adder 20,342 Toffolis at n = 2048, 1,024 lookup
Toffolis, factory 240 ms per 1,160, 3 τ_s per parallel layer), one lookup-addition needs at least 16.4–20.3 s:
0.99–1.22× the 16.62 s allowance. A stricter 1.94× figure exists in our earlier ledger; it applies the serial
architectures' "1 τ_s per measurement" rule to the parallel architecture and should not be quoted as a floor.

**Unary lookup under the paper's rules.** 1,023 serial Toffolis at 1–3 τ_s give 13.6–40.9 s for the lookup alone.
With the adder and factory batches: 21.6–48.9 s, or 127–287 days. The claim therefore needs the cited log-depth
lookup, whose qubits and Toffolis the paper does not cost. The reference is not in `Library/`.

**Ladder from the paper's 16.62 s to our 186.9 s.**

| Step | To (s) | Factor | Owner | Level |
|---|---:|---:|---|---|
| paper allowance | 16.62 | — | — | PAPER |
| realistic Pauli-based lookup-addition at the paper's clock: every surgery charged, leaf fan-outs 1 τ_s, 1 ms reaction, 21,743 CCZ at the paper's factory rate | 51.4 | ×3.09 | AUTHOR, but the step includes our 1 ms reaction constant (2.1 s) | MODEL |
| our residual at the paper's clock | 88.9 | ×1.73 | OURS | MODEL from COMPILED |
| rounds per surgery 13.33 → 24 | 156.5 | ×1.76 | OPEN | COMPILED |
| round period 1.0 → 1.01–1.52 ms | 186.9 | ×1.19 | OURS (cat and merge rounds) | COMPILED |

The product is 11.2. The earlier ledger's "×3.84 ours" belongs to the older 462.3 s kernel. Textual basis for
charging Cliffords to the author: "The Clifford cost for the carry-lookahead adder is minimal—at most six layers
of CNOTs in the entire adder—and therefore we neglect it" (`main.tex:760`). The lookup's 1,024 fan-outs are not
few, and are not costed.

**Toffoli count.** Ours is 21,743 CCZ per lookup-addition; the paper's own construction implies 21,366. So the
1.1×10¹⁰ total (4.2× Gidney–Ekerå's 2.6×10⁹) follows from the author's choice of adder. Only 1.8 % is ours. The
missing total and its error budget are the author's.

**Whole program.** 1,091 days (kernel × 504,192) + 55.8 days coset preparation + about 20 days inverse QFT
≈ 1,166 days, 12.0×. This sum mixes three compiler generations.

**Our own defects inside the 186.9 s.**

- Each leaf issues 2·W = 4,096 `pauli_frame_update` in sequence: 4.2 s. They are independent.
- The syndrome round uses 25 two-qubit layers; the lower bound from the check degrees is 14.
- Our Toffoli layer is 66.2 ms against the paper's 40 ms; the adder has 86 layers against Draper's Toffoli depth
  of 48.
- Coset preparation is a full multiplication (the cited paper calls its cost negligible), and the inverse QFT is
  coherent over an unrecycled exponent register (2,553,828 controlled rotations against about 3,029 classically
  controlled ones in the cited semiclassical form).

### 4.2 Space

| Quantity | Value | Level |
|---|---:|---|
| paper, P = 1,160 | 102,000 | PAPER |
| our reproduction of the paper's model | 105,408 | MODEL |
| our data blocks alone (23 × 5,278) | 121,394 | COMPILED |
| listing's real concurrency | 45,665,060 (448×) | MODEL on COMPILED text |
| VM `peak_qubits_upper_bound` | 72,582,860 (712×) | VM count-only |
| time-averaged occupancy (qubit-ns / runtime) | 834,487 (8.2×) | VM count-only |

- The VM figure is a loop envelope: it charges two overlapping rounds where the listing's check ancillas of
  consecutive rounds never coexist.
- The peak decomposes exactly as 23 blocks plus 1,160 adder trips. It lasts only during the adder's layers.
- About 99.7 % is our lowering: three whole LP24 blocks per CCZ state (15,834 atoms, where the paper packs P
  states into shared blocks at rate r), and a full block round for each of three merges per Toffoli.
- The premise is the author's: 1,160 simultaneous surgeries need ancilla systems the paper sizes at γ·6P/r for a
  joint surgery it does not construct.
- Our schedule cannot fit 102,000 atoms even before any check ancilla.
- Paper-side omissions: one basis of check ancillas counted (holding both adds 28 %; reusing one basis costs a
  second readout and reset inside the 1 ms cycle); an out-of-place ancilla count (2,026) beside an in-place adder
  depth (in place needs 4,073); reservoir and reload atoms not counted although more than 50 % of realistic
  errors are said to be atom loss (`main.tex:192`).
- Classical side: the paper budgets no decoders and no classical memory. Our kernel reports 6,983 concurrent
  decode jobs and 9.88×10⁹ bits; the latter is still under investigation on our side.

### 4.3 Noise and success probability

Physical error rate needed for 90 % success, lp24 memory, from the paper's own fits (MODEL):

| Convention | balanced RSA-2048 | space-efficient RSA-2048 |
|---|---:|---:|
| memory only, all shots (the paper's rule; figure legend says 0.065 %) | 0.065–0.069 % | 0.061 % |
| memory only, per shot (9.2 shots) | 0.079–0.083 % | 0.074 % |
| memory + idle processor + five factory blocks, all shots | 0.052–0.055 % | 0.042–0.047 % |
| memory + processor + factory, per shot | 0.066–0.070 % | 0.054–0.059 % |

- None reaches 0.1 %. The text calls this "slightly reduced physical error rates" (`main.tex:224`); it is a 35 %
  reduction in p, about 176× in block error rate.
- The factory code has slope 9 and the memory slope 12, so lowering p to rescue RSA makes the factory blocks
  dominate (about 10× the memory term at 0.065 %). "We take the memory zone error rate as an approximation for
  the total architecture error rate" (`main.tex:209`) holds for ECC on lp20 and fails for RSA on lp24.
- CCZ error p_CCZ ≈ 1.1×10⁻¹⁰ is outside the budget: 0.73 expected faulty states over 6.5×10⁹ Toffolis (0.08 per
  shot). With storage until consumption the effective rate is nearer 10⁻⁹.
- The time-efficient point has no error budget. Borrowing rates from the paper's other codes gives 0.35–0.46
  expected block failures in 97 days and 0.53 faulty CCZ on the paper's own count; 3.5–4.2 block failures at
  d = 20.
- At our measured volume (about 100× the paper's block-rounds: 11× runtime × 9× blocks), 90 % success needs
  p ≈ 0.055 % on the lp24 fit. Counts are VM count-only; the rate is MODEL.
- The repo's location-based noise bound (`LocationNoise.lean`) is proved but is used only by the Gidney2025
  printed spec, not by CainXu.

### 4.4 The small machines (title claim)

No dimension of our audit has a program for these. What can be said:

- The Gidney 2025 circuit they run is already an audited program in this repo. The missing piece is the
  architecture lowering only: memory–processor teleport, low-rate `Z_i P` surgery and the bb18 factory.
- The only capacity-checked number is one LP24 extraction round: 8,147 qubits and 3.83 s, on a component machine
  whose 16 gate slots and serial 1 ms routes are our placeholder. It says nothing for or against the paper.
- The assembled title point, which the paper never states in one place: ECC-256 compilation (1),
  space-efficient, lp20, 9,739 atoms, 1,000 days at a 1 ms cycle, p ≈ 0.062 %, with 1,200 of 1,200 addressable
  logical qubits used.
- For the balanced design, the authors' follow-up (arXiv 2607.28605) supplies a fixed, distance-certified
  extractor for the lp 3×5 processor that is smaller than the paper's own count. That closes the "dynamic
  surgery is not constructed" gap there; bb18 and lp24 are not treated.

### 4.5 Slips in the paper

- 0.5·25 + 0.5·71 = 48 τ_s, printed as 43: the space-efficient RSA runtime is 4.8×10⁴ days, not 4.3×10⁴.
- τ_s is 12, 13.33 or 15 cycles in different sections for the same bb18 processor.
- The abstract says "a few days" for ECC on 26,000 qubits; the figure says 10 days.
- 67,000 (text) vs 68,000 (figure) atoms at P = 100.
- "5.3×10⁹ Toffolis" for Gidney–Ekerå 2019, which states 2.7×10⁹.
- Load-bearing references absent from `Library/`: Babbush 2026, Zhu 2024, Sahay 2025, Zhang 2025, Ismail 2025.

## 5. Sensitivity to the machine spec

### 5.1 Which machine

The paper's runtime depends on two quantities only: the cycle time (linearly) and P. Our repo has three
inconsistent instantiations:

| Field | Kernel machine (`System/CainXu2026.machine`) | Component machine (`LP24/input.machine`) | `MachineSpectable.md` proposal |
|---|---|---|---|
| qubits | 10¹² | 11,033 | 9,739 / 102,000 |
| max parallel gates | 10¹² | 16 | 1 / 1,160 |
| decoders | 10¹² | 4 | 5 / 1,160 |
| 1q / 2q / measure / reset | 10 / 20 / 400 / 100 µs | 25 / 50 / 550 / 250 µs | 25 / 50 / 550 / 250 µs |
| route latency | 1 µs | 1 ms | 1 ms |
| magic-state latency | 1 µs (batch time via env flag) | 120 ms | 120 ms |
| resulting LP24 round | 1.01 ms | 3.83 s (2.075 ms with unlimited gates) | never compiled |

The kernel machine is the most favourable in every field, and the 11.2× is on it.

### 5.2 Latency fields (MODEL, calibrated to the compiled kernel)

The model (`../Tools/gap_audit_2026_10_02/sens_model.py`) reproduces every `every N ns` round constant of the
listing exactly and 93.3 % of the 186.9 s structurally; the rest is carried as average surgery. Off-baseline
error is unbounded by evidence, since no compiled point exists for this kernel.

"Gap vs fixed 97 d" is the gap: audited time divided by the paper's claim. "Gap vs paper\*" is a secondary
column: the paper's 97 days rescaled by the memory-round length, for fields that also change the cycle time the
paper assumes.

| Field | Baseline | Range swept | Gap vs fixed 97 d | Gap vs paper\* | Elasticity (ours) | +10 % at | 2× at | Moves the paper too? |
|---|---|---|---|---|---:|---|---|---|
| `gate2q_ns` (gate layer incl. transport) | 20 µs | 0.2–500 µs | 5.8–142 | 11.4–11.0 | 0.50 | 24 µs | 62 µs | yes |
| `measure_ns` | 400 µs | 1 µs–5 ms | 7.7–52 | 12.7–9.4 | 0.32 | 529 µs | 1.67 ms | yes |
| `reset_ns` | 100 µs | 1 µs–5 ms | 10.1–66 | 11.2–11.3 | 0.10 | 204 µs | 1.12 ms | yes |
| `gate1q_ns` | 10 µs | 0.1–100 µs | 11.0–12.6 | 11.1–11.6 | 0.01 | 81 µs | 719 µs | yes |
| `decoder_latency_ns` | 1 ms | 10 µs–100 ms | 10.6–78 | same | 0.05 | 2.7 ms | 17.6 ms | **no** |
| `route_latency_ns` | 1 µs | 0.1 µs–1 ms | 11.2–21.7 | same | 0.001 | 110 µs | 1.07 ms | **no** |
| `pauli_frame_update_ns` | 1 µs | 10 ns–100 µs | 11.0–36 | same | 0.02 | 5.5 µs | 46 µs | **no** |
| `frame_update_ns` | 1 µs | 10 ns–100 µs | 11.2–11.5 | same | 0.00 | 419 µs | 4.2 ms | no |
| `magic_state_latency_ns` | 1 µs | 1 µs–10 ms | 11.2–11.9 | same | 0.00 | 16 ms | 161 ms | no |
| factory batch (240 cycles; env flag) | 240 | 60–960 | 11.0–12.1 | — | 0.02 | 1,237 | 10,210 | yes, form unknown |

Reading:

- **Gate, readout and reset times.** A 100 µs gate layer makes the audited time 3,212 days, a gap of 33×
  against the 97 days. These fields also set the cycle time, which the paper fixes at 1 ms by assumption; the
  secondary column shows that the same slow-down applied to the paper's formula leaves a ratio of 9.4–12.7×.
- **Decoder latency.** At 10 ms the audited time is 1,676 days (17.3×); at 100 ms, 7,588 days (78×). The paper
  has no reaction-time term, so nothing offsets this. The omission of any reaction time is the author's; the number of decodes that block the
  schedule (about 9,200 on the critical path) is ours.
- **Route latency.** The 1 µs baseline is not physical; the paper quotes motion at "100 µs to several ms"
  (`main.tex:177`). At 100 µs the gap is 12.2×, at 1 ms 21.7×. Our fan rounds contain two routes each, which is
  why the current kernel is about ten times more sensitive than the old one. The memory round contains no route:
  transport there is folded into `gate2q_ns`.
- **The 1 ms cycle itself** needs a gate layer of at most about 20 µs with our 25-layer round (35 µs at the
  14-layer lower bound), with 400 µs readout and 100 µs reset.
- **`pauli_frame_update_ns`** sensitivity is entirely our serial frame loop.

### 5.3 Factories P

| P | Ours (MODEL) | Paper | Gap |
|---:|---:|---:|---:|
| 1,160 | 1,091 days | 97 days | 11.2× |
| 100 | 1,439 days | 870 days (figure 3b) | 1.65× |

Our time is nearly flat in P, because 87 % of it is the serial lookup, which uses one CCZ at a time. The paper's
is steep, because it scales the whole circuit by the adder's speed-up. The gap ratio therefore shrinks at small P
for a reason unrelated to the quality of our compile. P = 1,160 is literal in the kernel's loop bounds
(`(n + 1159)/1160`), so changing `factories` in the machine file does not re-batch the compiled kernel; all 85
scratch runs use 1,160.

### 5.4 Capacity fields (MODEL on VM count-only demand)

| Field | Declared | Demand reported | Real demand | Binding? |
|---|---:|---:|---:|---|
| `qubits` | 10¹² | 72.6 M | 45.7 M | not at 10¹²; at 102,000 there is no schedule |
| `max_parallel_gates` | 10¹² | 38.3 M | about half of that | not at 10¹² |
| `decoders` | 10¹² | 6,983 | 6,983 | not at 10¹² |
| `qubit_routing_bandwidth` | 10⁶ qubits/µs | 1.44 M | 1.44 M | **exceeded ×1.44** |
| `classical_data_bandwidth` | 10⁶ bits/µs | 53.9 M | about 0.13 M | not exceeded (rounding artifact) |
| `ancilla_bandwidth` | 10⁶ qubits/µs | 53.3 M | about 0.53 M | not exceeded (rounding artifact) |

- The VM charges ⌈1000 × count / duration⌉ per instruction, so a one-bit 400 µs measurement counts as 1 bit/µs.
  The two "54 M" figures are instruction counts. A checked replay would nevertheless refuse the listing on its
  own machine, because it compares the same inflated numbers. This is a VM rule to fix before any capacity sweep.
- With the real rates only routing binds on the declared machine: 807 of 1,160 trips, 187.6 s, 11.3×.
- Serialisation model, one field at a time (the least reliable rows of this report; the adder loses parallelism
  while the lookup stays at 162.6 s):

| Capacity | Gap +10 % below | Gap 2× below | Examples |
|---|---:|---:|---|
| `qubits` | 4.3 M | 749,000 | 1 M → 18×; 500k → 32×; 250k → 137×; 102k → no schedule |
| `max_parallel_gates` | 2.15 M | 264,000 | 1 M → 14×; 100k → 39×; 10k → 415× |
| `decoders` | 391 | 48 | 100 → 16×; 36 → 28×; 6 → 109× |

These thresholds use the VM envelope and should be read as upper estimates of the demand.

### 5.5 Assumptions that are not machine fields

| Assumption | Paper | Ours | Effect | Level |
|---|---|---|---|---|
| parallel surgery in one block | assumed (`main.tex:766`); external benchmark on about 10 PPMs, extrapolated to 1,160 | granted | ×14.7 when serialised (462.3 → 6,792 s), on the **older** kernel; tighter uncompiled bounds 75×–225× of the claim | COMPILED (old) |
| rounds per surgery | 2d/3 = 13.33 at d = 20 | 24 | ×1.8 on every surgery; 13.3 / 20 / 24 rounds give roughly 106 / 157 / 187 s | MODEL from COMPILED |
| lookup construction | log-depth, cited, not costed | unary, serial | 87 % of our time | COMPILED |
| factory pipelining | time model pipelined, space model not (operation zone reuses freed factory atoms) | amortised batch | +46k atoms if pipelined | MODEL |

### 5.6 Small machines (MODEL; no compiled counterpart)

Balanced lp24 machine: about 67,700 CNOTs per stabiliser cycle. With the paper's 20-layer coloration, a 1 ms
cycle needs about 3,400 simultaneous two-qubit gates per layer.

Cycle time in ms against the number G of simultaneous two-qubit gates:

| Primitive times (2q / measure / reset), ancilla policy | G = 150 | 500 | 1,000 | 2,000 | 3,400+ |
|---|---:|---:|---:|---:|---:|
| 20 / 400 / 100 µs, both bases held (not the paper's atom count) | 9.5 | 3.2 | 1.9 | 1.2 | 0.90 |
| 20 / 400 / 100 µs, one basis reused (the paper's atom count) | 10.0 | 3.7 | 2.4 | 1.7 | 1.40 |
| 50 / 550 / 250 µs, one basis reused | 24.2 | 8.4 | 5.0 | 3.3 | 2.60 |
| 200 µs per layer (today's cadence, `main.tex:175`), one basis | 91 | 28 | 15 | 7.8 | 5.0 |

The paper's one-basis atom count and its 1 ms cycle are jointly consistent only if readout plus reset take well
under 250 µs per pass. "A few hundred qubits" of high-fidelity gate region corresponds to the G = 150 column.

Balanced RSA-2048 runtime (paper: 10,031 days = 27.5 years; one shot is 1/9.2 of each row):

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

The dominant knobs for the small machines are cycle time and rounds per surgery. Reaction time matters only if
every PPM blocks.

### 5.7 Joint scenarios for the time-efficient point (MODEL)

| Scenario | Round | Ours | Paper\* | Gap vs 97 d | Gap vs paper\* |
|---|---:|---:|---:|---:|---:|
| paper's stated machine, capacities unbounded (= compiled kernel) | 1.01 ms | 1,091 d | 97 d | 11.2 | 11.2 |
| declared capacities with real rates (routing binds) | 1.01 ms | 1,095 d | 97 d | 11.3 | 11.3 |
| pessimistic near-term: 100 µs layer, 1 ms readout, 500 µs reset, 100 µs route, 10 ms decoder | 4.01 ms | 4,853 d | 385 d | 50 | 12.6 |
| optimistic: 5 µs layer, 10 µs readout and reset, 100 µs decoder | 0.146 ms | 186 d | 14 d | 1.9 | 13.2 |
| 1 M atoms, other capacities unbounded | 1.01 ms | about 1,750 d | 97 d | 18 | 18 |
| 102,000 atoms (the paper's count) | — | no schedule | 97 d | — | — |

### 5.8 Sensitivity to the physical error rate

Runtime at fixed p multiplies the expected failures linearly; the block rate goes as p^(d/2). To absorb a factor
f more block-rounds at fixed success, p must fall by f^(−1/12) on lp24: 0.82 for our 11.2× runtime, 0.68 for
the full 100× volume. The lp 3×7 and 3×5 families have no distance headroom beyond d ≤ 24 (`main.tex:303–307`).
The paper gives no scaling formula for the time-efficient codes.

### 5.9 What is compiled

| Point | Kernel generation | Result | Standing |
|---|---|---|---|
| decoder 1 → 10 ms | 1,338 s (tb5) | 1,735 s (+30 %) | schedule later found inadmissible on two grounds |
| route 1 → 100 µs | 1,338 s (tb5) | 1,348 s (+0.7 %) | same |
| parallel trips serialised | 462.3 s (g33) | 6,792 s (×14.7) | older kernel; an assumption, not a machine field |
| any field, current kernel | 186.9 s (pk20) | — | none exists |

Fourteen of sixteen machine fields have no compiled point on any kernel.

## 6. Proof status

- `cx_top_semantic` (`Semantic/FullState/Top/Semantic.lean:50`) and the printed-spec theorem
  (`Semantic/Compilation/PrintedSpec.lean:265`) are proved in general form, with named hypotheses (record base,
  synthesis budgets, layout chain, noise tables). The source scan finds no `sorry` in 101 files.
- `PaperPointRequires.lean` proves that the `requires` holds at an RSA-2048-shaped point and that the success
  bound evaluates to at least 0.99 there. **No theorem is instantiated at that point**, and the context as
  written cannot meet three other hypotheses (record base, synthesis table, layout room). Gidney2025 has such an
  instantiation file; CainXu does not.
- The proved point is "RSA-2048-shaped; it is not a particular RSA challenge modulus".
- Resource counts: 28 `*_R_count_parsed_holds` theorems (27 gadgets and the program). The adder leaf holding
  95 % of the Toffolis is proved for all arguments; the composition up to `cxModExp` (the multiplicity 506,616)
  is proved only at two toy points. Closed form: 1.108×10¹⁰ Toffolis, 57,865 wires (MODEL).
- A general Lean rulebook for `.qppm → .qec` exists (`FormalRV/Compile/Passes`); nothing is applied to the kernel
  artifact behind the timing figure. Nothing covers `.qec → .sysprog` for this paper.
- One stale object file sits under the top theorem's imports: `Semantic/Arithmetic/QCLA/QclaBands.lean` was
  edited on 10-02 08:41 after its last build. Whether a statement changed is not known.
- The 40 % completion figure weighs: program semantics and `.prog → .qppm` largely done; point instantiation,
  resource composition, `.qppm → .qec` on the artifact, `.qec → .sysprog`, and noise for CainXu not done.

## 7. Decisions needed

1. **Scope.** Build the balanced or space-efficient architecture (the Gidney 2025 program on an lp24 memory with
   an lp 3×5 or bb18 processor and bb18 factory)? Without it nothing compiled can be said about the title claim.
   Is ECC-256 in scope?
2. **Canonical machine.** Which of the three machine files is the paper's machine: primitive times, one or both
   ancilla bases, and the transport and parallel-gate limits?
3. **Parallel surgery.** Keep granting it as a named hypothesis and report 186.9 s as conditional, implement a
   high-rate surgery primitive, or report the serialised figure as the audited one?
4. **Lookup.** Implement the cited log-depth lookup, or keep the unary lookup the paper names and attribute the
   87 % to the author's un-costed proxy?
5. **Code stand-in.** Keep LP24 at 24 rounds, or switch to lp 3×5 at d = 20 with 2d/3 rounds so the ×1.8 is
   separated from the paper's rule?
6. **Space headline.** Report 448× (listing) or 712× (VM bound)? Fix the VM's loop-envelope and bandwidth-rounding
   rules before any capacity sweep?
7. **Noise convention.** Per shot or all shots; memory only (the paper's rule) or all blocks plus CCZ?
8. **Parameter point.** Unify the kernel inputs with the proved point and instantiate the theorems there.
9. **Heavy runs.** Three recompiles of the current kernel (decoder 10 ms, route 100 µs, gate layer 100 µs), a
   serialised compile, and a capacity-checked replay would turn section 5 into evidence. Each replay needs about
   30 GB.
10. **Library.** Add Babbush 2026, Zhu 2024, Sahay 2025, Zhang 2025 so the ECC and factory inputs can be checked.

## 8. Files

- Reader and verifier notes, one pair per dimension, plus the critic: [gap_audit_notes_2026_10_02](gap_audit_notes_2026_10_02).
  Where a reader and its verifier disagree, the verifier and the critic's resolution table are the ones used here.
- Scripts and their outputs: [../Tools/gap_audit_2026_10_02](../Tools/gap_audit_2026_10_02). In `sens_model.py`
  the bandwidth rows of the capacity table and scenario (a2) use the VM's inflated rates and are superseded by
  section 5.4; its P = 100 "paper rule" is superseded by the figure's 870 days.
- Earlier scratch ledger, partly stale (its section 3 describes the 462.3 s kernel):
  `compiler/_scratch/cainxu-sys-20260926/te/GAP_LEDGER.md`.
