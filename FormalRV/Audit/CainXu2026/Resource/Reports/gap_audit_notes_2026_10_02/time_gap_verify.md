# time_gap_verify — adversarial check of the `time_gap` reader

Verifier, 2026-10-02. Read-only on the repo. No compiler, VM or Lean build was run.
Paths are relative to `C:\Users\yezhu\Documents\FormalRV`; "paper" = `Library/2603.28627/source/main.tex`.

What I did:

- Re-read the paper at lines 177, 211, 218, 226–230, 452, 489, 520, 575–700, 749–780.
- Re-read GE2019 (`Library/1905.09749/source/main.tex:78, 696–714, 1005–1009`) and Draper (`Library/quant-ph.0406142/source/log-adder.tex:455–468, 648–657`).
- Re-ran `time_gap_rederive.py` (output identical to what the notes quote).
- Read `Resource/System/{README.md, CainXu2026.machine, .inputs, .vm.json}`.
- Counted round loops in the member files of `CainXu2026Kernel.sysprog/` with a streaming regex.
- Read `te/GAP_LEDGER.md`, `te/VM_STATUS.md`, `te/paper_floor.py`, `te/waterfall.py`, `te/g33_b_waterfall.txt`, every `te/sw/*/end.txt` head and `cx.machine`.
- Read `docs/design/CLIFFORD_FRAME_PBC.md` §16a, §16i–§16k.
- Grepped the canonical `compiler/lib`, `compiler/bin` and the fork `compiler/_scratch/pbc/tree` for the flags.

## Verdict table

| ID | Verdict | Short reason |
|---|---|---|
| TG-01 | CORRECTED | Quotes are exact. The reconstruction is not unique and its baseline has a unit slip. |
| TG-02 | CONFIRMED | Counts and division re-derived. |
| TG-03 | CORRECTED | Conclusion holds; "0.24 τ_s" and "3.28 s" depend on the unconfirmed reconstruction. |
| TG-04 | CORRECTED | Arithmetic exact. The 1.94× is not the firm one; the firm statement is the 1.0–1.2× floor. |
| TG-05 | CONFIRMED | Draper quotes exact; small note on 2,026 vs 2,036. |
| TG-06 | CORRECTED | Totals exact. Node/leaf literals are not where stated; owner should be mixed. |
| TG-07 | CONFIRMED | 112 loops of 24 rounds re-counted; one wording fix. |
| TG-08 | CONFIRMED | Period counts re-counted exactly. |
| TG-09 | CORRECTED | Ladder labels are scrambled; the AUTHOR ×3.09 includes our own modelling choices. |
| TG-10 | CORRECTED | Owner is mixed, and the "lookup does not use parallel trips" claim is not true of the current kernel's listing. |
| TG-11 | CORRECTED | Numbers exact; "4.2× the paper's Toffolis" should read "4.2× GE2019's". |
| TG-12 | CONFIRMED | Only the oldest kernel has decoder/routing sweeps; share on pk20 is unknown. |
| TG-13 | CONFIRMED | Program text and `cp33_b/end.txt` agree. |
| TG-14 | CONFIRMED | README and ledger lines agree; totals mix compiler generations. |
| TG-15 | CONFIRMED | Flags re-grepped; the reader undercounts (9 fork-only flags, not 5). |

## Per-finding notes

### TG-01 (CORRECTED)

Quotes at `main.tex:751, 755, 780` are verbatim and in context. The appendix has no lookup, coset or QFT cost term.

Corrections:

1. **The baseline is ambiguous in the paper itself.** `main.tex:780` says the speedup is "compared to the balanced architecture". The balanced RSA figure is 1×10⁴ days (`main.tex:80`) and uses the Gidney 2025 circuit (`main.tex:218`), while the time-efficient point "uses the circuit in Ref. gidney2019how". 1×10⁴ / 97 = 103, the same factor the reader needs. So "balanced days ÷ ≈103" reproduces 97 d as well as the reader's "GE2019 Toffolis × 25 τ_s ÷ 104".
2. **Unit slip in the reader's baseline.** The paper's 25 q_A τ_s (`main.tex:641`) is per adder bit for the Gidney adder, which has one Toffoli per bit ("q_A Toffoli gates, and q_A mid-circuit measurements", `main.tex:630`). GE2019 counts 2n Toffolis per addition (`1905.09749 main.tex:712`). Multiplying GE2019's Toffoli count by 25 τ_s double-charges the adder and applies the adder rate to lookup Toffolis. Per lookup-addition the paper's own balanced formulas would give 25n τ_s = 682.7 s for the adder plus a lookup term, not 5,196 × 25 τ_s = 1,732 s. The reader's total lands near 1×10⁴ d by coincidence of these two errors with the balanced figure.
3. The 83–103 d bracket only arises for the in-place Toffoli count with a serial factory (18 batches). The out-of-place count gives 53 d. That is evidence the authors used an in-place-sized adder, but it is inference.

The finding's core (97 d is a proxy; neither baseline nor factor is printed) stands as PAPER_TEXT. The reconstruction stays UNCONFIRMED and should not be quoted as "GE2019 × 25 τ_s".

### TG-02 (CONFIRMED)

- `CainXu2026.inputs`: numMults=606, numWinMul=416, bits=2077, cm=29, wExp=wMul=5. 2·606·416 = 504,192.
- GE2019 formula at `1905.09749 main.tex:701–706` is quoted correctly; 2·2048·3029/25·1025/1024 = 496,756.
- 97·86,400/504,192 = 16.622 s.
- `Semantic/Validation/PaperPointRequires.lean` exists with `requires_holds` (line 179) and `success_bound_at_point` (line 169). I did not build it.
- Note: the committed witness has nA=2020, ehM=ehL=1010; the ledger (§6b) says the paper point is ehM=1023, ehL=1003. Both give 606 multiplications.

### TG-03 (CORRECTED)

- `main.tex:751` and `:774` quotes are exact. The paper does premise its proxy on log-depth lookups and its space model lists only the original compilation plus n − 2 log n.
- "3.28 s = 0.24 τ_s per lookup Toffoli" comes from the 1,024/5,196 split of the TG-01 reconstruction, so it inherits that uncertainty.
- A reconstruction-free version: 16.62 s minus the paper-model in-place adder (6.2–7.7 s) leaves 8.9–10.5 s for lookup plus unlookup, i.e. at most 0.65–0.77 τ_s per lookup Toffoli. Still below 1 τ_s. The conclusion survives; the specific number should be given as "below 1 τ_s (0.24–0.77 depending on how the budget is split)".
- ×5.9 = 51.37/8.677 is from `g33_b_waterfall.txt` and is a model line, as labelled.

### TG-04 (CORRECTED)

Arithmetic re-run: 18.57 s / 1.12×, 32.21 s / 1.94×, 16.41 s / 0.99×; with adder layers 20.33, 33.97, 17.29 s. `paper_floor.py` matches.

Correction on which number is firm:

- The "paper's own accounting" row charges 1 τ_s per mid-circuit measurement in sequence. That rule is Eq. `time_general` (`main.tex:583`) and the lookup formula (`:680`), both written for the **serial low-rate** architectures. The time-efficient appendix says nothing about mid-circuit measurements, and it explicitly assumes "logical gadgets capable of measuring many logically disjoint PPMs on high-rate codes in parallel" (`main.tex:753`). Under that assumption an AND ancilla's X readout can overlap the next coupling.
- So 1.94× applies a serial-architecture rule to the parallel architecture. It is a legitimate "if their serial accounting carried over" number, not a floor.
- The defensible compiler-independent statement is the generous one: 0.99–1.22×, i.e. the 97 days is at the floor with no room for Cliffords, reaction, coset preparation or QFT. The reader's sentence "the firm statement is about 1.8–2.0×" should be reversed.
- At 1.12× the result is also sensitive to the count (±1.5 %) and to rounding of "97 days".

### TG-05 (CONFIRMED)

- Draper `log-adder.tex:460–466` and `:652–655` quoted exactly. 2n − 2 − w(n−1) − ⌊log(n−1)⌋ = 4,073 and 10n − 6w(n−1) − 6⌊log(n−1)⌋ − 12 = 20,342 at n = 2048.
- Small note: Draper's out-of-place ancilla count is n − w(n) − ⌊log n⌋ = 2,036; the paper's n − 2 log n is 2,026. The paper's formula is an approximation of the out-of-place figure, not an exact copy.
- `time_gap_rederive.py` prints 20,374 from a different (carry-out) formula; the finding uses 20,342. Both give 18 batches.

### TG-06 (CORRECTED)

Confirmed:

- `te/sw/pk20_m1234/end.txt`: 186.9 / 162.6 / 13.38 / 10.64 s. `vm.json`: `runtime_upper_bound_ns` 186,888,087,444.
- `qclaGLevel.sysprog` line 4: `240000000*(...)/1160 + 66243000 ns`. 20,668 × 240/1160 ms = 4.276 s.
- 162.6/1,023 = 158.9 ms; 13.38 s / 0.85–0.93 s = 14–16×; 10.64 / (6.16–7.68) = 1.4–1.7×.

Corrections:

- **The literal 135,639,000 ns is not a lookup-node period.** It occurs only in `powerProductRelease.sysprog`, `cxUnlookup.sysprog`, `cxLaRunwayAt.sysprog`, `cxLaAt.sysprog`, `main.sysprog` (the unlookup), with multiplicity 2^(w/2−1) − 2. It does not occur in `unaryQROMSegCoh.sysprog` or `unaryQROMSegCohTop.sysprog`. The node loop's period there is symbolic (line 99); evaluating its constant part by hand gives about 131.4 ms for d ≥ 2.
- 64,783,000 ns does occur in the lookup files, guarded by a d ≥ 2 indicator; I could not confirm it is the leaf span.
- From the breakdown's rounded spans, S(9) − 2·S(8) = 80.89 − 80.76 = 0.13 s, which cannot distinguish 131 from 136 ms.
- The nearest documented values are for the previous kernel (`CLIFFORD_FRAME_PBC.md` §16j, pk17): 135.4 ms (d ≥ 2), 52.8 ms (d = 1), leaf 64.6 ms. The reader's 135.6 / 51.3 / 64.8 ms agree with those to 3 %, so the per-level table is approximately right, but it is a derivation, not a reading of the listing.
- **Owner.** The finding is tagged OURS, yet its own ladder (TG-09) assigns the serial lookup itself to the author and only the excess to us. "Mixed" is the consistent label.

### TG-07 (CONFIRMED)

- Regex over all member files: `< 24 every` appears 60 + 29 + 11 + 6 + 4 + 2 = 112 times; no other surgery round count. (There are also 4 loops `< 28 every 1010000` and 11 `< 3 every 10000`, not surgeries.)
- `main.tex:766`, `:452`, `:489` quotes are exact.
- Wording fix: "nothing is benchmarked for parallel high-rate surgery" is true of this paper's own numerics, but `main.tex:228` cites an external benchmark "on ≈ 10 PPMs" (zheng2025high). That is 10, against the 1,160 assumed.
- 126 s at 16 rounds assumes all non-factory time scales with the round count; it is an estimate.
- OPEN is reasonable. The ×1.5 part (d rounds instead of 2d/3) is our choice not to follow the author's stated rule; the ×1.2 part comes from the unpublished code.

### TG-08 (CONFIRMED)

Period counts re-counted exactly as stated. `CainXu2026.machine`: gate2q 20 µs, measure 400 µs, reset 100 µs, route 1 µs. `main.tex:177` "Here we assume a 1 ms stabilizer measurement cycle". The ledger's ×1.09/×1.21 split (`GAP_LEDGER.md:111`) was written for the 1.32 ms kernel; the reader says so. The time-weighted period is unmeasured, as the reader states.

### TG-09 (CORRECTED)

- W2 formula re-computed: 3,070 × 13.33 ms + 2,046 ms + 0.932 + 2.96 + 4.50 = 51.37 s. Correct.
- Normalisations re-computed: (186.9 − 4.5)/1.2 + 4.5 = 156.5; × 13.33/24 → 88.9. Correct.
- **Label slip.** 88.9 s is the kernel normalised to the paper's clock, so 88.9/51.4 = 1.73 is the OURS residual, 156.5/88.9 = 1.76 is the rounds factor and 186.9/156.5 = 1.19 the period. The forward table labels 51.4 → 88.9 as "rounds" and 105.8 → 186.9 as "OURS ×1.77". The product is unaffected (11.2) and the two factors are nearly equal, but the OURS residual is 1.73, not 1.77.
- **The AUTHOR ×3.09 is partly our modelling.** W2 contains (a) 1 τ_s per leaf fan-out, 13.65 s; (b) a 1 ms reaction per feed-forward, 2.1 s, which is our machine constant; (c) 21,743 CCZ at the paper's factory rate. Only the 1.0–1.2× floor (TG-04) is compiler-independent. The step from the floor to 3.09 is a MODEL of what a realistic Pauli-based lookup costs.
- Support for charging the leaf to the author, which the reader did not cite: `main.tex:760` "The Clifford cost for the carry-lookahead adder is minimal—at most six layers of CNOTs in the entire adder—and therefore we neglect it". The time-efficient scheme therefore executes Cliffords and neglects them only because the adder has few. The lookup's 1,024 fan-outs are not few and are not costed.
- The ledger's §3 table is indeed stale (it shows 462.3 s, ×3.84) while §2 ends at 186.9 s. `CLIFFORD_FRAME_PBC.md:967–968` words the same fact as "81 % of that gap is recovered".
- Whole ladder is MODEL except the endpoint; the reader says so.

### TG-10 (CORRECTED)

Confirmed numbers: `g35_bser/end.txt` 6,792 s; `g33_b/end.txt` 462.3 s; `GAP_LEDGER.md:156–162` table; `vm.json` peak 72,582,860 qubits, 38,294,070 gates, 6,983 decoders; machine caps 10¹².

Corrections:

1. **Owner is mixed, not AUTHOR.** `VM_STATUS.md` §2 gives two causes of `LOOP_BORROW_OVERLAP`: the paper's parallel-PPM assumption, and "Each trip also runs a maintenance round of every block ... This is our listing's defect." It also says admitting a parallel layer "needs a parallel-surgery primitive ... a VM and language decision ... out of scope". The 6,792 s is what **our** per-PPM-ladder lowering costs when serialised; the 72.6 M-qubit peak is what **our** lowering demands when not serialised. The author's part is that the joint surgery is assumed and not constructed for these codes; the size of both numbers is ours.
2. **"The lookup does not use parallel trips" is established only for the old kernel.** In g33_b the lookup is 434.5 s in both columns. In the current kernel `unaryQROMSegCoh.sysprog` has 22 lines with `__par` loops (range fans `for 0 <= rv_range..__par < r + 1 every 0 ns`) and `unaryQROMSegCohTop.sysprog` has 12. Whether `PAR_SERIAL_SHARED` would keep them concurrent (the M3 patch blocks may be provably distinct) was never compiled. The sentence "the serial-lookup gap does not rest on this assumption" is UNVERIFIABLE for pk20.
3. The capacity-mode refusal evidence (`VM_STATUS.md` §2) is from the `copyWindowTo` test of 2026-09-27 on VM v42, not from a capacity-mode run of the pk20 kernel.
4. The ledger also gives two tighter, uncompiled bounds the reader omits (`GAP_LEDGER.md:167–176`): per-qubit schedules give ≥ 3,733 s (≈ 225×) with LP24's declared representatives and ≥ 1,245 s (≈ 75×) with balanced ones.

### TG-11 (CORRECTED)

- `vm.json` `"magic |CCZ>":21743`; `waterfall.py` splits it 1,023 + 20,668 + 52. 21,743 × 240/1,160 ms = 4.499 s. 21,743 × 504,192 = 1.096·10¹⁰; × 0.2069 ms = 26.25 d.
- `VM_STATUS.md` quote is exact.
- **Title fix.** "We use 4.2× the paper's Toffolis" is wrong. 5,196 is GE2019's ripple-based count. The paper's own time-efficient construction is the Draper adder, which in place needs 20,342 Toffolis at n = 2048, plus 1,024 for the lookup: 21,366. Ours is 21,743, 1.8 % more. The extra Toffolis are the paper's, and its omission of their error budget is an AUTHOR item.
- The amortised charge k·240/1160 ms per layer lets a small layer wait a fraction of a batch. That is at least as favourable as the paper's own "another batch is produced" rule.

### TG-12 (CONFIRMED)

- `sw/base` 1,338 s (decoder 1 ms), `sw/dec10ms` 1,735 s (10 ms): (1,735 − 1,338)/9 = 44.1 s per ms. `sw/route100us` 1,348 s.
- Every `pk*` run directory has decoder_latency 1 ms and route_latency 1 µs. No sweep exists on any M1–M4 kernel.
- `vm.json`: decode_syndrome 366,828; decoded rounds 8,823,786; decoders 6,983.
- The machine also sets classical_data_bandwidth, routing and ancilla bandwidth to 10⁶ per µs, so no bandwidth binds either.

### TG-13 (CONFIRMED)

- `CainXu2026.prog/main.prog:3–4` calls `cosetPrepFromZero` twice. `mulFromLowConst.prog` is `mulAccConstLow` + `accYSwapG` + `mulAccConst(bits, …)`.
- `te/sw/cp33_b/end.txt`: program 27.91 d; `mulAccConst` 27.51 d; `ctrlAddConst: span 1144 s (x2077 in program)`. 2,077 × 1,144 s = 27.5 d.
- GE2019 `main.tex:1007`: "The cost of this preparation is negligible".
- Compiled with the pre-M1 fork (same date as g33_b); no VM replay found. "Minutes to a day" for a better design is the reader's estimate.

### TG-14 (CONFIRMED)

- `README.md:102–106` quoted correctly; the audit root holds only `CainXu2026.prog`, `CainXu2026.qppm` and the three kernel stages.
- `GAP_LEDGER.md:129`: "about 20 d, estimated, windowed form; not compiled".
- 186.888 × 504,192 / 86,400 = 1,090.6 d. 1,090.6 + 55.8 + 20 = 1,166 d = 12.0×.
- The sum mixes three compiler generations (pk20 kernel, cx33 coset preparation, an uncompiled IQFT for a form the `.prog` no longer has). "The 97 days nominally covers the whole algorithm" rests on the TG-01 reconstruction and is unverifiable.

### TG-15 (CONFIRMED)

- README quote exact. `PATCHES.md:26`: "Two manual fixes ... not captured by their scripts".
- Flags with zero hits in canonical `compiler/lib` and `compiler/bin`: the five the reader lists, and also `FORMALRV_FAN_MERGED_ROUND`, `FORMALRV_GROUP_IDLE_CONCURRENT`, `FORMALRV_FAN_PARENT_CELLS`, `FORMALRV_RECURSION_PEEL1`. Nine of the README's flags are fork-only, not five.
- `vm.json`: `"status":"LOCATION_COUNT_ONLY"`, `"full_resource_validation":false`, `"mode":"count_only: capacity and budget checks skipped"`.
- Note the design doc's own wording "VM-admitted" (`CLIFFORD_FRAME_PBC.md` §16k) also means count-only.

## Things the reader missed

1. **Expected time per success.** The time gap is per run. The ledger (§6b) computes ≈ 1.1 expected faulty CCZ per run at the paper's p_CCZ ≈ 10⁻¹⁰ (`main.tex:520`) for 1.1·10¹⁰ CCZ, i.e. success ≲ 0.33 from magic states alone, and ≈ 1.3 expected block failures in 97 days. The paper states no success probability for the time-efficient point. A retry factor of about 3 or more multiplies both the paper's 97 days and ours; it is absent from the time ledger.
2. **Baseline ambiguity in the paper** (`main.tex:780` "compared to the balanced architecture" vs `:218` circuit choice), see TG-01.
3. **`main.tex:760`** shows Cliffords are executed and neglected in the time-efficient scheme; this is the textual basis for charging the lookup fan-outs to the author (TG-09).
4. **Tighter no-parallel-surgery bounds** in the ledger: 225× and 75× (TG-10).
5. **H4 dependence of the current lookup** is unknown because the current lookup contains `__par` loops (TG-10).
6. **The factory charge is amortised per layer**, i.e. a pipelined factory. The ledger lists a non-pipelined factory as a hidden space condition (H2, +46.4k atoms). Time and space are therefore taken under different factory assumptions.
7. **The reaction time enters the AUTHOR model step.** 2.1 s of W2's 51.4 s is our uniform 1 ms constant; the project rule forbids treating it as given.
8. **Inputs mismatch.** The breakdown was run with `te/rsa2048_zr.inputs`, not the committed `CainXu2026.inputs`. The reader lists this as open item 6; it should be stated beside the 186.9 s decomposition.

## Bottom line

The reader's numbers are almost all reproducible from primary sources, and the reader is honest about evidence levels. What needs changing before the report:

- Do not present 1.94× as the firm floor; the firm floor is 1.0–1.2×.
- Do not present the 97-day reconstruction as "GE2019 × 25 τ_s"; say only "a serial baseline of about 1×10⁴ days divided by about 103".
- Re-own TG-10 as mixed and drop the claim that the lookup is independent of parallel surgery for the current kernel.
- Re-title TG-11: our CCZ count matches the paper's own construction; it is 4.2× GE2019's.
- State the OURS residual as ×1.73 and mark the AUTHOR ×3.09 as a model that includes our 1 ms reaction and a leaf-surgery charge.
