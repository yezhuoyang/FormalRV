# CainXu2026 attribution: from the paper's 97 d to the compiled 6.41e7 d

Key: attribution. Date 2026-10-05. Read-only on the repository; everything below is in this scratch folder.

Levels: COMPILED = declared span of the accepted listing (joined single file
`scratchpad/final3/CainXu2026/CainXu2026.sysprog`, md5 939f3f31…; "L:n" = 1-based line of that file).
MODEL = arithmetic on COMPILED constants. PAPER = `Library/2603.28627/source/main.tex:n`.
Owners: AUTHOR / OURS / OPEN.

Scripts and outputs (this folder): `attribution_index.py/.txt` (declaration index of the listing),
`attribution_headers.py/.txt` (gadget headers and tables), `attribution_extract.py` + `attribution_g_*.txt`
(gadget bodies), `attribution_eval.py/.out` (span decomposition along the call chain),
`attribution_tight.py/.out` (adder: packed and parallel-layer models), `attribution_ladders.py/.out`
(logical-operator ladder weights), `attribution_eval2.py/.out` (coset prep, IQFT), `attribution_model.py/.out`
(the ladder). Arithmetic is `sysprog_span.py`'s (`FormalRV/Audit/GidneyEkera2021/Resource/Tools`).

## 0. Declared spans: what they are and how loose

- The C6 check proves that the schedule stays within the declared spans: 3,911,983 ends were proved within their
  unit's span, with 0 not proved (`final_compile_run3.report.txt`, "C6 spans").
- The listing is a static schedule. A caller starts the next item at the callee's declared span, so the
  program's declared span is the listing's makespan. The looseness is slack the static schedule actually
  waits through; a faster finish would need a different listing. All items below are OURS (compiler):
  - **Loops are charged at their longest trip.** The QCLA rounds loops run every `7030869000*(n/2-1)` ns while
    level s has only n/2^s−1 Toffolis (L:3888375 `qclaPRounds`; the GRounds/CRounds/…Inv loops are the same).
    The adder's declared span is 928,798 s; packed, it is 159,017 s, i.e. **5.84×** (`attribution_tight.out`).
    The declared Rounds spans are also about 10 % above their own block end (e.g. 73,191 vs 65,879 s).
  - **Logical-operator ladders are charged at the heaviest representative.** `logicalLadderZ` (L:2142973) spans
    30,641,000 ns: it is a `case sel` over 1,480 representatives, and by design "exactly one arm runs, so its
    services are a maximum" (`docs/design/QEC_TO_SYS_PASSES.md:165-171`). Weights (`attribution_ladders.out`):
    Z mean 710 (128–1,532), X mean 442 (124–1,486), Y mean 1,058 (245–2,081). Mean-weight rounds are shorter than
    the charged ones by 2.09× (Z) and 3.14× (X).
  - **Conditional work is charged whether or not it runs.** Table-bit-guarded fan-out CXs run in fixed 1.576 s
    slots (L:3911161–3911162; about half are empty). The CCZ fix-ups in `when` arms are always reserved, so a
    Toffoli takes 7.03 s against 4.65 s expected (1.51×). The masked phase flips cost per grid cell whatever the
    table bit (L:3919943).
  - IQFT uses exact per-trip steps (L:3925930 `step (Σ …)`), so it carries no longest-trip charge.

## 1. Count and allowance

- The listing's loops are `cxModExp` (m < 606, L:3924398), then 2 × `cxMultiplyAdd` per multiplication
  (L:3924394–3924395), each looping k < numWinMul = 418 (L:3924390). That gives **506,616 lookup-additions**,
  matching `numMults=606`, `numWinMul=418` in `CainXu2026.paper_point.inputs:21-22`.
- The paper's 97 d gives **16.543 s per lookup-addition** at this count; 16.622 s at the old kernel's 504,192
  (cm 29 vs 38) is a 0.48 % difference.
- The spans compose exactly: cxModExp = 606 × cxMultiplication; cxMultiplication = 2 × cxMultiplyAdd;
  cxMultiplyAdd = 418 × cxLaAt (`runtime_breakdown_at_paper_point.txt:19-22`). There is no overlap between
  lookup-additions.
- Total compiled/paper = 64,133,806 d / 97 d = **661,173×**. The modular exponentiation is
  10,936,445 s per lookup-addition / 16.543 s = 661,092×. Coset preparation, IQFT and the rest add 6,744 d
  (0.0105 %).

## 2. Additive shares of the compiled 6.41e7 d (COMPILED)

| Component (one cxLaAt = 10,936,445 s) | Evidence | s per lookup-addition | days | share |
|---|---|---:|---:|---:|
| Phase fix-up per word bit: W·2^w masked CZs at 3.1788 s, serial | L:3924366 `for i < W every 3178816000*2^w`; `.prog` `cxPhaseFixup.prog` loops over i < W with `maskedPhaseFlips` | 6,666,460 | 39,089,531 | 60.95 % |
| Lookup fan-out per word bit: W·2^w CXs at 1.5764 s, serial | L:3911161; `rv_span` argument at L:3924378 | 3,306,001 | 19,385,103 | 30.23 % |
| Adder, longest-trip slack (declared − packed) | §0 | 769,782 | 4,513,701 | 7.04 % |
| Adder, packed but serial (20,758 Toffolis at 7.031 s, plus CX loops) | `attribution_tight.out` | 159,017 | 932,412 | 1.45 % |
| Unary iteration: 1,023 nodes at 17.549 s | `rv_span` at L:3924378 | 17,953 | 105,267 | 0.16 % |
| Word X-readout (logical H via \|Y+>): W at 7.317 s, serial | L:3922823 | 14,986 | 87,871 | 0.14 % |
| Unlookup power products and the rest | `attribution_eval.out` | 2,216 | 12,993 | 0.02 % |
| Coset prep ×2, IQFT, Hadamards, readout | `runtime_at_paper_point.txt` | — | 6,744 | 0.0105 % |

Unit costs, from the listing:

| Operation | Cost | Composition / evidence |
|---|---|---|
| Logical CX | 1.576 s | ZZ merge + XX merge |
| ZZ merge | 758 ms | 24 × (30.641 ms ladder + 0.951 ms round) |
| XX merge | 736 ms | 24 × (29.721 ms ladder + 0.951 ms round) |
| Toffoli | 7.031 s | 3 serial CCZ merges (2.29 s) + 3 serial CX-surgery fix-ups (4.74 s); L:3866409 arm timeline |
| \|Y+> encoder | 4.07 s | 453,389 gates; L:3151 |
| Surface round | 0.951 ms | L:2033334 |

The paper's figure is 3 τ_s = 40 ms per Toffoli layer, with the fix-ups in two parallel PPM layers
(`main.tex:766`).

## 3. Ladder, top down (sequential removal; factors are T_before/T_after)

S1–S3 remove additive components, so their factors depend on the order. The product S1·S2 = 11.29 is the same
in either order (S1 then S2: 1.43, 7.88; S2 then S1: 2.56, 4.40). S4 scales almost every component, so it
commutes with S1–S3. A-steps are applied on top of the OURS-removed state.

| Step | Owner | Factor | After (d) | Level |
|---|---|---:|---:|---|
| Compiled listing, declared spans at the proved point | — | — | 64,133,806 | COMPILED |
| S1 fuse-fanout: one fused multi-target CX per address (1,024 × 1.576 s) instead of W·2^w serial CXs. `prepare_qec` accepts `fuse-fanout`; the staged compiler refuses the fused family on a multi-logical block (`Full/README.md:21-31`) | OURS compiler | 1.43 | 44.75 M | COMPILED size, MODEL cost |
| S2 one phase flip per address (2^w), not per word bit (W·2^w). The scratch `interchange/skew` qopt rule did this on the old kernel (`te/GAP_LEDGER.md` §1a) | OURS `.prog` (or a missing general pass) | 7.88 | 5.68 M | COMPILED + MODEL |
| S3 adder trips packed (no longest-trip pitch) | OURS compiler | 4.87 | 1.17 M | COMPILED (`attribution_tight.out`) |
| S4 PPM lowering: rounds of 1.0–1.5 ms (cat or parallel logical-operator measurement, no heaviest-arm charging, short \|Y+> encoder) instead of 31.6 ms serial single-ancilla ladders. The old fork's FAN_PRODUCT / FAN_FIXED_CAT / RREF_ENCODER reached 1.09–1.32 ms rounds and a 26.95 ms encoder | OURS lowering, on the LP24 premise | 25 (21–31) | **46,691 (37,654–55,585)** | MODEL from COMPILED |
| = **OURS-removed** (AUTHOR premises not granted) | — | ×1,373 in total | 46,691 = 481× 97 d | MODEL |
| A1 H4: parallel PPMs on logicals of one block, so CCZ layers run in parallel (P = 1,160) and CZ fix-ups take 2 parallel layers. Adder: 20,758 Toffolis in 86 layers, 260× at compiled unit costs; Toffoli 3.07× its 3-merge core | AUTHOR assumption (`main.tex:766`, "in preparation") + OURS (no primitive) = OPEN | 46–105 | 445–1,012 | MODEL |
| A2 surgery time 24 rounds × 1.25 ms → 13.33 × 1 ms: d=24 stand-in vs d=20 (1.2) × rounds = d vs 2d/3 (1.5) × round period (1.25) | OPEN (stand-in code ours, codes unpublished by the authors) | 2.25 | 198–464 | MODEL |
| A3 uncosted serial unary lookup (1,023 Toffolis at 1–4 τ_s + 1,024 fused fan-outs at 1 τ_s, `main.tex:680`), unlookup and factory batches, absent from the adder-only proxy (`main.tex:751`). Equals 2.0–4.8× of 97 d; the old report's 1–3 τ_s gives 127–287 d | AUTHOR | 2.0–4.8 | ≈ 97 × (1.0–1.2) | MODEL |
| A4 the paper's own floor | AUTHOR | 1.0–1.2 | 97 | PAPER + MODEL (old notes TG-04) |

### Per-merge decomposition (the S4 + A2 core)

- Our ZZ merge takes 758 ms against τ_s = 13.33 ms, i.e. ×56.9:
  - rounds 24/13.33 = 1.80 = 1.2 (d) × 1.5 (rule) — OPEN;
  - round 31.6 ms against 1 ms = 31.6. This splits into:
    - heaviest-arm charging: 2.09 (Z), 3.14 (X) — OURS compiler;
    - mean-weight serial ladder: 15.1 — OURS lowering. It is magnified by LP24's weight-128–2,081
      representatives; the paper promises a low-weight basis, so this part rests on an AUTHOR premise.

### Cross-check against an older compile (obsolete numbers, used only as corroboration, not as results)

- The old scratch kernel with H4 withheld (`te/GAP_LEDGER.md` H4 table, `g35_bser`) took 6,792 s per
  lookup-addition: 39,826 d at 506,616.
- That run already had all the OURS fixes above: fused cat fan-outs, combined phase fix-up, RREF encoder,
  CCZ twist/batch.
- My OURS-removed model gives 7,963 s per lookup-addition (6,422–9,480). They agree within the model's range.
- With H4 granted the same kernel took 462.3 s (2,711 d), and 186.9 s after M1–M4.

## 4. OURS-removed versus AUTHOR residual

- **OURS-removed:** ≈ 4.7e4 d (3.8e4–5.6e4 d), MODEL. Adding the unfused upper bound on fan-out cost moves this
  by less than 3 %.
  - What remains per lookup-addition (7,963 s): serial adder 80 %, unary nodes 9 %, word readout 7.5 %,
    fix-up 1.6 %, power products 1.1 %, fan-out 0.8 %.
  - The program-choice fixes (coset preparation by cm additions, semiclassical IQFT) take about 9 d. Left
    unfixed, they would add about 270 d.
- **AUTHOR/OPEN residual from there:** about 480×.
  - H4 46–105× (OPEN: the assumption is the authors', the missing primitive is ours).
  - Rounds and code 2.25× (OPEN).
  - Uncosted lookup, unlookup and factory 2.0–4.8× (AUTHOR).
  - Floor 1.0–1.2× (AUTHOR).
- With every OURS item removed and the AUTHOR premises granted, the program is 198–464 d at the paper's τ_s.
  The paper's 97 d needs the uncosted log-depth lookup as well.

## 5. Program choices outside the modular exponentiation (OURS `.prog`)

**Coset preparation** costs 2 × 1,159.0 d.
- It is a full multiplication (`mulAccConst`, L:3902355): bits = 2,086 controlled constant additions, each a
  Cuccaro ripple (9.335–13.254 s per bit).
- It is 0.0036 % of the compiled total. Under S4 it is about 93 d, roughly the paper's whole budget.
- GE2019 calls this step negligible. Prepared by cm = 38 additions it would be about 5.6 d (MODEL).

**IQFT** costs 4,425.8 d.
- It is coherent over nE = 3,029 qubits: 2,553,828 controlled rotations, rotations beyond index 32 dropped
  (`tSynth`).
- It is 0.0069 % of the compiled total; about 177 d after S4.
- A semiclassical version would be about 3 d (MODEL). The cited circuit is semiclassical.

## 6. The old M1–M4 passes

They took the old kernel from 462.3 s to 186.9 s (2.47×), with H4 granted, on top of FAN_PRODUCT, CCZ_TWIST and
the rest of a scratch fork.
- **What they are:** scratch `.qppm → .qppm` Python rules in `compiler/_scratch/qopt` (pbcx, pbcm2, pbcm3,
  pbcm4), plus fork R1/R2 flags.
- **New `.qppm` syntax they require:** range product `Z q[e .. e+r]`, frame register `f[...]`, patch register
  `p[...]`, `prepare |CCZ>`.
- **How they were checked:** against an ideal-lookup simulator (24/24, mutants caught). They are not
  Lean-proved, not in the canonical compiler, and the new syntax has no Lean semantics.
- **What they act on:** the unary-iteration nodes. That is 0.16 % of the compiled total and about 9 % of the
  OURS-removed state, so they would be worth at most 1.1× there. They become about 2.5× only after H4 is
  granted, when the lookup dominates.
- Owner OURS (missing). Not to be quoted as audited.

## 7. Open, unquantified

- `pipeline-carry` is refused by `prepare_qec` on this program (`Full/README.md:23`). No compiled point exists.
  Its likely target (pipelined loop trips that carry one block) overlaps S1/S3. OPEN.
- The factory batch time was not traced in the listing. Its bound is 21,781 CCZ × 240 ms / 1,160 = 4.5 s per
  lookup-addition, against 10.9 M s. Negligible now, but it is part of A3.
- The fused fan-out's real cost under our lowering: the product operator spans up to 2 blocks, which could
  lengthen the ladder up to about 4×. That adds at most 249 s per lookup-addition after S4 (≤ 3 %).
