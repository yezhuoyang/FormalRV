# Completeness critic notes: Cain-Xu 2026 audit

Scope: I read `Library/2603.28627/source/main.tex` lines 136-791 in full, the nine readers' digests and
verifier corrections, and went back to primary sources where two dimensions disagreed
(`CainXu2026.vm.json`, `CainXu2026.machine`, `components/CainXu2026Codes/README.md` and `LP24/input.machine`,
`MachineSpectable.md`, Gidney 2025 `main.tex` and `assets/gen/logical-cost-table.tex`, rendered figure 3).
Nothing was compiled, replayed or built. My own numbers are MODEL level (script `critic_calc.py`, output
`critic_calc.out`, same folder) unless marked otherwise.

Evidence levels: PROVED (Lean), COMPILED (OCaml output on disk), VM (and mode), MODEL (arithmetic), PAPER_TEXT.

---

## 1. What no dimension covered

### 1.1 The small-machine headline has no audited counterpart at all (largest hole)

The paper's title and abstract rest on the space-efficient and balanced architectures
(9,739 / 11,033 / 11,961 / 13,255 atoms). Every compiled, VM and proof result in the repo is for the
time-efficient 102k point, and only one lookup-addition of it. The nine dimensions all say so, but none
attempted even a model-level audited estimate of the small machines against a machine spec. What exists:

| Evidence on the small machine | Level | Source |
|---|---|---|
| LP24 extraction, 1 round: 8,147 qubits peak, 3.828 s | COMPILED + VM with capacities | `components/CainXu2026Codes/README.md` table |
| BB18 extraction, 1 round: 436 qubits, 0.250 s | COMPILED + VM with capacities | same |
| Machine used: 11,033 qubits, 16 gate slots, 4 decoders, 1 qubit/us routing, route 1 ms, 50/550/250 us | authored | `LP24/input.machine` |
| Memory-processor transfer, bridge surgery, factory, any workload | missing | `OCAML_RESOURCE_STATUS.md` Cain-Xu row |

So the only capacity-checked number for the headline machine is a syndrome round 3,828 times the paper's
1 ms, on a machine whose 16 gate slots and serial 1 ms routes are our own placeholder (OURS). It says
nothing for or against the paper; it says we have no justified transport/parallel-gate model.

The Gidney 2025 circuit that the small machines run already exists as an audited program in this repo
(`FormalRV/Audit/Gidney2025`). No dimension noted that the missing piece is therefore only the
architecture lowering (memory-processor teleport, low-rate `Z_i P` surgery, bb18 factory), not the algorithm.

### 1.2 Machine-spec sensitivity of the small machines (done here, MODEL)

Nobody swept the spec for the headline architectures. Two tables, from `critic_calc.py`.

CNOTs per stabilizer cycle on the balanced lp24 machine (checks x weight; operation zone at table degree):
memory 38,220; processor 7,792; five factory blocks 7,140; ten d=7 patches 1,680; operation zone up to 12,830;
total about 67,700. With the paper's coloration circuit (20 CNOT layers for weight-10 checks, main.tex:534)
a 1 ms cycle needs about 3,400 simultaneous two-qubit gates per layer.

Cycle time in ms as a function of the number G of simultaneous two-qubit gates and the primitive times:

| Primitive times (2q layer / measure / reset) and ancilla policy | G=150 | 500 | 1000 | 2000 | 3400 | unlimited |
|---|---:|---:|---:|---:|---:|---:|
| Kernel machine 20/400/100 us, both bases of ancillas (not the paper's atom count) | 9.5 | 3.2 | 1.9 | 1.2 | 0.90 | 0.90 |
| Kernel machine, one basis reused (the paper's atom count) | 10.0 | 3.7 | 2.4 | 1.7 | 1.40 | 1.40 |
| Component machine 50/550/250 us, both bases | 23.4 | 7.6 | 4.2 | 2.5 | 1.80 | 1.80 |
| Component machine, one basis reused | 24.2 | 8.4 | 5.0 | 3.3 | 2.60 | 2.60 |
| 200 us per layer (today's cadence, main.tex:175), one basis | 91 | 28 | 15 | 7.8 | 5.0 | 5.0 |

Reading: the paper counts one basis of ancillas (main.tex:213) and assumes 1 ms (main.tex:177). Those two
are jointly consistent only if readout plus reset take well under 250 us each pass; with our own kernel
machine's primitives the one-basis cycle is 1.4 ms. "A few hundred qubits" of high-fidelity gate region
(main.tex:175) corresponds to the G=150 column.

Balanced RSA-2048 runtime, `days = 6.5e9 x (PPM per Toffoli x rounds x cycle + reaction + factory)`:

| Change from the paper's setting (10 PPM, 13.33 rounds, 1 ms) | days | factor |
|---|---:|---:|
| paper | 10,031 | 1.00 |
| 6 PPM per CCZ teleport instead of 4 (main.tex:576 vs :583) | 12,037 | 1.20 |
| rounds = d_p = 20 | 15,046 | 1.50 |
| rounds = 24 | 18,056 | 1.80 |
| cycle 1.4 ms | 14,043 | 1.40 |
| cycle 2.075 ms | 20,814 | 2.07 |
| cycle 4 ms | 40,123 | 4.00 |
| factory in series (+12 cycles per Toffoli) | 10,934 | 1.09 |
| reaction 10 ms per Toffoli | 10,783 | 1.07 |
| reaction 10 ms per PPM | 17,554 | 1.75 |
| moderate combination (12 PPM, 20 rounds, 1.4 ms, factory, 10 ms per Toffoli) | 27,294 | 2.7 |
| harsh combination (12 PPM, 24 rounds, 4 ms, factory, 10 ms per PPM) | 99,306 | 9.9 |

One shot is 1/9.2 of these (1,090 days in the paper's setting). The dominant knobs for the small machine
are cycle time and rounds per surgery; reaction time matters only if every PPM blocks.
The earlier "roughly 8x" of the paper_assumptions reader sits inside the 2.7x-9.9x bracket.

### 1.3 The Gidney 2025 Toffoli mix (left unconfirmed by three readers) - checked

From Gidney 2025's own tallies table (`Library/2505.15917/source/main.tex:1047-1068`), operation costs
(:989-997: addition n-1, lookup 2^n-n-1, phaseup sqrt(2^n)) and the n=2048 parameters
(`logical-cost-table.tex`: s=8, l=21, w1=6, w3=3, w4=5, f=33, m=1280):

| Lookup cost used | per-shot Toffolis | x 9.2 shots | additions | lookups | phaseups |
|---|---:|---:|---:|---:|---:|
| 2^a - a - 1 (Gidney) | 5.52e8 | 5.08e9 | 49.6% | 49.6% | 0.9% |
| 2^a (Cain-Xu's formula) | 5.96e8 | 5.48e9 | 45.9% | 53.3% | 0.8% |

My tally reproduces 78-84% of the printed 6.5e9 (I used |P| = nm/(l w1) = 20,805, an approximation), so the
split is confirmed only approximately: Cain-Xu's "approximately 50% lookups on roughly 6 address bits with
word size at most 33, 50% adders on at most 33 bits" (main.tex:721) is consistent with the source.
Owner NONE. Two small remarks: loop1, which dominates, is 65% lookup; and Cain-Xu charge 64 Toffolis per
6-bit lookup where Gidney counts 57. Neither moves tau_toff by more than about 5%.

Consequence for PC-04 (the 43 vs 48 slip): with the checked split the space-efficient figure is 48-50 tau_s,
i.e. 4.8e4-5.0e4 days, not 4.3e4.

### 1.4 Spacetime-volume plausibility (nobody compared architectures on one scale)

Using only numbers quoted in the paper (main.tex:164, 179, 232 and figure 3b):

| Design | stabilizer cycles | qubit-cycles | cycles per Toffoli |
|---|---:|---:|---:|
| Cain-Xu space-efficient RSA | 3.7e12 | 4.1e16 | 572 |
| Cain-Xu balanced RSA | 8.6e11 | 1.15e16 | 133 |
| Cain-Xu time-efficient P=100 | 7.5e10 | 5.1e15 | 14.2 |
| Cain-Xu time-efficient P=1,160 | 8.4e9 | 8.5e14 | 1.6 (0.76 with the 1.1e10 Toffolis a carry-lookahead adder needs) |
| Gidney 2025 (about 9e5 qubits, 4.96 days at 1 us) | 4.3e11 | 3.9e17 | 66 |
| Pinnacle (98,000 qubits, 1 month at 1 us), as quoted | 2.6e12 | 2.5e17 | n/a |

The 97-day point claims one Toffoli per 0.8-1.6 code cycles at d = 20, about 40-90 times fewer cycles per
Toffoli than Gidney's surface-code design and about 300-450 times less spacetime volume than either
comparison, with a tenth of the qubits. That is the size of the claim that rests on the unconstructed
parallel surgery and the un-costed log-depth lookup. The balanced point, by contrast, is slower per Toffoli
than Gidney (133 vs 66 cycles) and is not implausible on this metric. AUTHOR, MODEL.

### 1.5 ECC-256: the abstract's main quantitative claim, examined by nobody

- The abstract says "just a few days for a system with 26,000 physical qubits" (main.tex:141); the macro and
  figure 3c say 10 days (`\tecctime`, main.tex:84; figure "1.0 x 10^1 days").
- The title point is ECC-256 compilation (1), 9,739 atoms, 1.0e3 days (figure 3c); balanced 264 days on 11,961.
  Both reproduce: 9.0e7 x 72 (or 19) x 13.33 ms. With tau_s = 12 for the d = 18 bb18 processor it would be 900 days.
- The ECC mix is "assumed" from five older compilations (main.tex:733), not from the cited Babbush 2026
  circuit whose Toffoli count is used. 10% of 9e7 Toffolis in 2^16-address lookups is about 137 lookups.
  Babbush 2026 is not in `Library/`, so the mix, the 1,200/1,450 qubits and 9.0e7/7.0e7 Toffolis are UNCONFIRMED.
- In the space-efficient compile each 256-bit lookup is repeated ceil(256/7) = 37 times (main.tex:691), so the
  title point consumes 4.6 times the CCZ states (4.1e8) the Toffoli count suggests. At p_CCZ = 1.12e-10 that
  is 0.05 expected faulty states, so harmless for the budget, but it is +6% runtime if the factory runs in series.
- The repo has no ECC program, no ECC point-addition circuit, and no ECC row in any ledger. OURS (scope).

### 1.6 Three incompatible machine instantiations for one paper (cross-file contradiction, OURS)

| Field | Kernel machine (`Resource/System/CainXu2026.machine`) | Component machine (`LP24/input.machine`) | Proposed in `MachineSpectable.md` (lines 829-840) |
|---|---|---|---|
| qubits | 1e12 | 11,033 | 9,739 / 102,000 |
| max_parallel_gates | 1e12 | 16 | 1 / 1,160 |
| decoders | 1e12 | 4 | 5 / 1,160 |
| gate1q / gate2q / measure / reset | 10 / 20 / 400 / 100 us | 25 / 50 / 550 / 250 us | 25 / 50 / 550 / 250 us |
| route latency | 1 us | 1 ms | 1 ms |
| magic-state latency | 1 us (batch time charged by env flag) | 120 ms | 120 ms |
| LP24 round that results | 1.01 ms | 3.83 s (2.075 ms if gates were unlimited) | not compiled |

The kernel machine is the most favourable in every field. The 186.9 s / 11.2x figure is on it. No dimension
put these side by side; sens_compiled noted the MachineSpectable machine was never compiled. A report that
quotes "our machine" must say which.

### 1.7 Smaller paper statements nobody examined

- Memory experiment length: block error rates come from d/2 cycles (12 for lp24) with ideal preparation and
  readout, X basis only (main.tex:539), then divided per cycle. A 12-round experiment is then extrapolated to
  8.6e11 cycles. PAPER_TEXT, AUTHOR, effect unknown.
- "Noise on the Clifford operations ... can be neglected to good approximation" in the factory
  (main.tex:511). By the paper's own bb18 fit (4.5e-12 per block-cycle at p = 0.1%), five blocks for 120
  cycles give up to 2.7e-10 per CCZ against p_CCZ = 1.12e-10, and storage until consumption adds
  8.9e-10 (balanced) to 1.3e-9 (space-efficient) per CCZ. So the effective CCZ error is nearer 1e-9. This is
  the same physics as the "factory blocks are outside the budget" finding, expressed per CCZ; upper bound,
  since not every block fault reaches an output. MODEL, AUTHOR.
- Cultivation numbers (p_T about 1e-6, under 2 attempts) are quoted "for physically motivated noise models"
  (main.tex:518), while every code number uses uniform depolarizing noise (main.tex:526-531). The source
  (Sahay 2025) is not in `Library/`. UNCONFIRMED, AUTHOR.
- Figure 3b says about 68,000 qubits at P = 100; main.tex:780 says 67,000.
- Reference availability: Babbush 2026, Zhu 2024 (log-depth lookup), Sahay 2025, Zhang 2025 (parallel T
  injection), Ismail 2025 are cited for load-bearing numbers and are absent from `Library/`.

---

## 2. Cross-dimension contradictions, resolved against primary sources

| # | Quantity | Values quoted | Resolution |
|---|---|---|---|
| 1 | Peak physical qubits of the kernel | 72,582,860 (time_gap, noise_budget, sens_model, space_gap) vs 45,665,060 (space_gap verifier) | `vm.json` field is `peak_qubits_upper_bound = 72582860`. The verifier shows it is a loop envelope (overlap factor 2 on per-round quantities). Report 72.6 M as the VM bound and 45.7 M as the listing's own concurrency: 712x and 448x of 102k. Neither is capacity-checked. |
| 2 | Bandwidth excess over the declared 1e6 | x53.9 classical, x53.3 ancilla "real" (sens_model, sens_compiled readers) vs rounding artifact (three verifiers) | Artifact: the VM charges ceil(1000 x count / duration) per instruction. Only routing x1.44 is real. The sens_model "15.0x declared capacities" scenario should read 11.3x. |
| 3 | p needed for balanced RSA-2048 | 0.065% (paper figure 3a), 0.069%, 0.055%, 0.070%, 0.083% | All correct under different conventions: 0.065-0.069% memory only, all shots; 0.079-0.083% memory only, per shot; 0.052-0.055% with processor and factory blocks, all shots; 0.066-0.070% with them, per shot. None reaches 0.1%. The per-shot-with-all-blocks figure (about 0.07%) is the fair one. |
| 4 | Who owns the 4.2x Toffoli count (1.1e10 vs GE2019's 2.6e9) | AUTHOR (program_fidelity), OURS (proof_status verifier), "paper's own construction needs 21,366 per lookup-addition" (time_gap verifier) | The count follows from the paper's choice of Draper's in-place carry-lookahead adder (about 10n). Ours is 21,743, 1.8% above. So: the count is implied by the author's construction; the missing total and error budget are AUTHOR; only the 1.8% is OURS. Figure 3b still labels the point "5.3e9 Toffolis", which fits neither GE2019 (2.7e9) nor a carry-lookahead count. |
| 5 | Number of lookup-additions | 504,192 (kernel inputs) vs 506,616 (Lean-proved point) | Two different parameter points (cm 29 vs 38). 1,090.6 d vs 1,095.8 d. Neither point is the RSA challenge modulus with a valid witness. OURS. |
| 6 | "OURS" residual in the time ladder | x1.77 (reader), x1.73 (verifier), x3.84 (ledger, stale) | x1.73 on the current kernel; the ledger's section 3 describes the 462.3 s kernel. |
| 7 | Compiler-independent floor | 1.94x (reader) vs 1.0-1.2x (verifier) | 1.0-1.2x. The 1.94x applies the serial rule to an architecture the paper says is parallel. |
| 8 | Factory time in the 186.9 s | "omitted, +4.5 s" (program_fidelity) vs "charged, 4.29 s inside the adder" (verifiers) | Charged, via env flags `FORMALRV_MAGIC_BATCH=1160`, `..._NS=240000000`; not a machine field, not VM-checked. |
| 9 | Cost of withholding parallel surgery | x14.7 quoted beside 186.9 s | Measured only on the older 462.3 s kernel (6,792 s). No such compile exists for the current kernel. |
| 10 | Our gap at P = 100 | 14.8x / 4.76x (reader) vs 1.65x (verifier) | The paper prints 870 days at P = 100 (figure 3b, confirmed in the rendered figure). Our modelled 1,439 d gives 1.65x. Not compiled. |
| 11 | Block failures in the paper's 97 days | 1.3 (ledger) vs 0.35-0.46 (noise_budget) | 0.35-0.46 with the paper's own footprint; the 1.3 mixes our block count with the paper's time. |
| 12 | Surgery rounds | 12, 13.33, 15, 20, 24 | Paper: tau_s = 2d_p/3; runtimes use 13.33 for both processors; the only simulation used 15 on d <= 18; factory text uses d_p = 20; our kernel runs 24. |
| 13 | VM report self-description | `scope`: "Checks machine capacities" vs `location.mode`: "capacity and budget checks skipped" | Confirmed in `vm.json`: `status = LOCATION_COUNT_ONLY`, `full_resource_validation = False`. The `scope` string is wrong. OURS. |
| 14 | Lookup-phase footprint | 235,635 qubits (reader, from a depth-4 pre-M3/M4 replay) vs 1.54 M (earlier M1-M4 build) | Unknown for the shipped kernel. |
| 15 | 102k atom model | 102,000 (paper) vs 105,408 (our reproduction) | Unreproduced at P = 1,160 (+3.3%); P = 100 reproduces. OPEN. |

---

## 3. Ranked gaps (most significant first)

| Rank | Gap | Owner | Evidence |
|---:|---|---|---|
| 1 | The 97-day / 102k RSA point is not a schedule. It is a serial baseline divided by an adder-only speed-up; it sits at 1.0-1.2x of a compiler-independent floor with no room for Cliffords, reaction, lookups or QFT; it claims 0.8-1.6 cycles per Toffoli. | AUTHOR | PAPER_TEXT + MODEL (main.tex:751, 755, 780) |
| 2 | Parallel same-block surgery for about 1,160 PPMs is assumed, not constructed. Our kernel grants it; the checking VM refuses such loops; withheld it cost x14.7 on the older kernel. | AUTHOR (assumption) + OURS (no primitive, per-PPM whole-block lowering) | COMPILED on old kernel; VM count-only on current |
| 3 | Serial unary lookup is 87% of our 186.9 s; the paper cites a log-depth lookup and costs none. Under the paper's own step rules a unary lookup gives 127-287 days. | AUTHOR (not costed) + OURS (not implemented) | COMPILED (162.6 of 186.9 s) + MODEL |
| 4 | No audited program, compile or VM run for the space-efficient or balanced architecture, or for ECC-256: the title claim is untested by us. | OURS | repo inventory |
| 5 | RSA-2048 does not meet the paper's 90% criterion at p = 0.1%: about 0.07% per shot once processor and factory blocks are counted; CCZ error (1.1e-10, effectively about 1e-9 with storage) is outside the budget; the time-efficient point has no budget at all. | AUTHOR | MODEL from the paper's fits (figures 2-4) |
| 6 | Block error rates are one-point extrapolations over 4-7 decades with slope d/2 on an upper-bound distance, from d/2-cycle single-basis experiments; surgery simulated for one bb18 gadget at p >= 0.4% only. | AUTHOR | PAPER_TEXT |
| 7 | Small-machine runtimes are 27 and 118 years at an assumed 1 ms cycle; the cycle is 1.4 ms with one-basis ancillas on our primitive times and 5 ms at today's gate cadence; no decoder or reaction term. Realistic bracket 2.7x-9.9x. | AUTHOR | PAPER_TEXT + MODEL (section 1.2) |
| 8 | Our space for the kernel: 45.7 M (listing) to 72.6 M (VM bound) atoms against 102k. 99.7% is our lowering: three whole LP24 blocks per CCZ state and a full block round per merge. | OURS (size) on an AUTHOR premise | VM count-only |
| 9 | 186.9 s per lookup-addition (11.2x) is from a scratch compiler fork, count-only VM, unlimited machine, a different parameter point from the proved one, with no Lean coverage below `.qppm`. | OURS | COMPILED / VM count-only |
| 10 | Rounds per surgery: we run 24 on LP24 where the paper charges 13.33; the paper's rule is benchmarked once, with 15 rounds on d <= 18. Factor 1.8 on every surgery. | OPEN (x1.5 rule, x1.2 our code stand-in) | COMPILED |
| 11 | Time-efficient codes, low-weight logical basis and LP surgery are "in preparation"; we substitute LP24 with a heavy basis and a one-ancilla product check with no distance claim. | AUTHOR (unpublished) + OURS (stand-in) | PAPER_TEXT + COMPILED |
| 12 | Our program is wider and longer than the cited circuit: 57,865 (proved) or 18,610 (kernel) logical wires vs 8,215; coherent 2.55 M-rotation inverse QFT, uncompiled; coset preparation as a full multiplication (55.8 days). | OURS | PROVED / COMPILED / MODEL |
| 13 | Space accounting omissions: one basis of ancillas (+28% if both), reservoir and reload atoms, factory-injection ancillas, bridges (about 80), operation zone sized from sampled X-type operators; carry-lookahead ancillas short by about 2,047 logical qubits. | AUTHOR | PAPER_TEXT + MODEL |
| 14 | Machine-spec sensitivity is almost entirely model-level: two compiled points, both on a withdrawn kernel; none on the current kernel, none on any capacity, none on the small machines; three inconsistent machine files. | OURS | repo inventory |
| 15 | Paper arithmetic and citation slips: 43 vs 48 tau_s (4.3e4 vs 4.8e4 days), tau_s 12/13.33/15, "5.3e9 Toffolis" for GE2019, "few days" vs 10 days, 67k vs 68k. | AUTHOR | PAPER_TEXT |

Completion of the audit for this paper (my judgement): about 40% of the end-to-end proof obligation for the
time-efficient point (proof_status), 0 of 3 architectures compiled as a whole program, 0 of 2 benchmarks
(RSA small-machine, ECC) started, 2 compiled machine-sensitivity points out of roughly 15 spec fields.

---

## 4. Decisions the user must make

1. **Scope.** Do we build the balanced / space-efficient architecture (Gidney 2025 program on an lp24 memory,
   lp 3x5 or bb18 processor, bb18 factory)? It needs a memory-processor teleport and low-rate `Z_i P` surgery
   lowering. Without it the report cannot say anything compiled about the title claim. Is ECC-256 in scope at all?
2. **Canonical machine.** Which of the three machine files is "the paper's machine"? In particular: the
   primitive times (20/400/100 us or 50/550/250 us), whether one basis of ancillas is reused (1.4 ms cycle) or
   both are held (+28% atoms), and what the transport / parallel-gate limit is.
3. **Parallel surgery.** Keep granting it as a named hypothesis (and report 186.9 s as conditional), implement
   a high-rate surgery primitive, or report the serialised figure as the audited one?
4. **Lookup.** Implement the cited log-depth lookup (reference missing from `Library/`), or keep the unary
   lookup the paper names and attribute the 87% to the author's un-costed proxy?
5. **Code stand-in.** Accept LP24 at 24 rounds as the stand-in for unpublished processor codes, or switch to
   lp 3x5 d = 20 with 2d/3 rounds so the x1.8 is separated from the paper's rule?
6. **Space headline.** Report 448x (listing) or 712x (VM bound), and should the VM loop-envelope and
   bandwidth-rounding rules be fixed before any capacity sweep?
7. **Noise convention.** Per shot or all shots; memory only (the paper's rule) or all blocks plus CCZ.
8. **Parameter point.** Unify the kernel inputs (cm = 29, 504,192) with the proved point (cm = 38, 506,616)
   and instantiate the theorems there, as Gidney2025 has.
9. **Heavy runs.** A capacity-checked replay of the current kernel and a serialised compile do not exist;
   both need authorisation (about 30 GB each).
10. **Library.** Add Babbush 2026, Zhu 2024, Sahay 2025, Zhang 2025 so the ECC and factory inputs can be checked.
