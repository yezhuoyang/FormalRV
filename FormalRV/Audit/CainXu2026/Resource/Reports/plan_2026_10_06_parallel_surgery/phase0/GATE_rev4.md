# Phase 0 gate, re-evaluated with fault tolerance out of scope (revision 4)

Date 2026-10-06. Owner rule of this date, verbatim: "We don't need to consider fault tolerance". It matches
the standing rule that compiler verification is for the ideal circuit. This file re-evaluates `GATE.md` under
that rule. `GATE.md` is kept unchanged as the record of the gate as first run. No compiler, lake or VM was
run. Numbers are copied from the item reports with their labels; the text-size numbers are from
`X7_text_size.md`, written for this revision.

Labels: COMPUTED (script) = printed by that script of this folder; MODEL = arithmetic on computed or read
values; QUOTED = file:line. D = `../DESIGN_parallel_surgery.md` (revision 4); CX, H, P as in D.

## 1. What the rule removes and what stays

| Subject | Under revision 3 | Under revision 4 |
|---|---|---|
| thickening (m layers) | m = d as the only cited distance rule; a folder beside every m = 1 figure | removed. The system with one layer is the artifact. No `layers=` field, no m = d figure |
| distance of the merged code | `distance=` field; "m = 1 has distance 1" as a finding | not claimed, not checked, not a finding. One fixed statement (D 2.7) |
| decoder of the merged code, rounds that suffice, hook errors | listed as not verified | outside the scope; stated once |
| weight and degree of merged checks | gate criterion G1, bound 64, refusal above it | not a criterion and not an obligation. Charged where it costs: gate layers per round, gates, routes, syndrome bits |
| measured set, return to the code space, records, frame | obligations | obligations (section 3) |
| allocation, capacity, trips, census, VM charges | obligations | obligations (section 3) |
| text size, A-S4 memory, V0 and D4, frame rule | gate criteria | gate criteria (section 2) |

## 2. Verdict per remaining criterion

| # | Criterion | Verdict | Evidence |
|---|---|---|---|
| G1 | bridge degree and new-check weight under 64 | **removed** | not a criterion under the rule; see 2.1 |
| G2 | part text and helpers under the text cap | **FAIL with the declared basis; a way under the cap exists and is not built** | see 2.2 |
| G3 | A-S4 on a real two-body window within 1 GB | **PASS** | at most 1.7 s per part and 1.9 s per step at t up to 64; 22.8 s for 4,174 bound blocks; process peak 728 to 730 MB (COMPUTED `X1_systems.py`) |
| G4 | V0 answered; D4 options ready | **PASS**; the choice itself is decision N1 | `V0.md` sections 1 and 8 (by reading the VM code) |
| G5 | the frame rule passes T2 and T3 | **PASS with the corrected rule**, once decision N2 is taken | all branches of 12 single-window instances and 3 two-window sequences (COMPUTED `v1_frame_tests.py`); no checker written, no LP24 row used |

### 2.1 Weights, as a cost

- Single-qubit rows: largest degree 48 and new-check weight at most 9 in 21 of 25 distinct sampled parts at
  t = 64 (COMPUTED `X1_systems.py`, `X1_verify.py`). Window time 47.4 ms at degree 48 (MODEL, `X6.md` W2, W3).
- For the other 4 of 25 parts no rows of one or two qubits exist; the rows found have degree up to 1,217
  (COMPUTED, same). That gives a round of 25.3 ms and a window of 0.61 s (MODEL). It is slower than a light
  window and still faster than the same products in series (0.138 s each in M3, MODEL).
- The pass decides by modelled time whether to emit a window. Nothing is refused for its weight.
- No existing checker needs a weight bound. A-S2, A-S3 and A-S6 are linear in the row weight. A-S4 keeps its
  memory bound in |Q| and |E|, which is a bound on the checker's own memory and not on the rows. The OCaml VM
  times a parity over more than 4,096 rows by its hull, which is a charge. Whether the round templates
  (`colour-rounds`, `layered-rounds`) have a degree limit is not known without a compiler run (start of
  phase 2).

### 2.2 Text size (the one blocker)

All from `X7_text_size.md`; counts COMPUTED (`X7_text_size.py`, `X7b_orbit_padding.py`), bytes MODEL unless
marked.

| Option | Data parts | `.qec` part text | Helpers | Program gain kept |
|---|---:|---:|---:|---:|
| baseline: program-order windows, t = 64, declared basis | 1,228 | 2.3 GB (4.6 GB with unsearched logical checks) | 3.2 to 6.8 GB | 1.00 (x3.94 to x4.53) |
| (1) parts up to an index translation | 167 classes, not available: the translation is not a symmetry of the declared rows | - | - | - |
| (2) residue grid, t = 64 | 352 | 0.59 GB | 0.86 to 1.9 GB | 1.00 |
| (3) the same with register bases on block boundaries | 319 | 0.61 GB | 0.79 to 1.7 GB | 1.00 |
| (5) t = 1 (single logicals) | 2,960 | 3.7 GB | 3.8 to 14.0 GB | 0.75 |
| (5) t = 256, residue grid | 226 | over 0.4 GB | 0.65 to 1.3 GB | 1.00 |
| (4) orbit basis, whole-orbit windows, rows as shift families | at most 62; 14 Z + 10 X today | Z side 0.43 MB COMPUTED, plus at most 0.3 MB of `by` seeds per part (bound); X side not built | Z side 0.4 MB as families, 34 to 79 MB literal | 0.76 to 0.79 with the rest serial; 0.97 to 1.00 with the rest as literal parts |

- Reference sizes: the joined `.qec` is 12.3 MB and the `.sysprog` stage 347 MB.
- With the declared basis nothing is under a cap near those sizes, at any t. The per-part costs that do not
  shrink are the `by` rows (1.2 to 2.1 MB per part, COMPUTED on 16 parts per configuration) and one round
  helper per part.
- The LP24 checks are exactly invariant under the shift of the lift group Z_91, and the logical classes hold
  16 free orbits of length 91 (COMPUTED). In a basis made of those orbits a whole-orbit window has every row
  as a family over the shift. This is option (4).
- Option (4) is not available today: it needs a new declared basis (X seeds not built), a layout in which a
  layer covers whole orbits (today 40 to 49 % of the products; 92 % by the shapes of the index sets, MODEL),
  family rows in the part grammar, and static fix-up windows.

## 3. Verification obligations that remain (ideal circuit)

| # | Obligation | Checked by |
|---|---|---|
| 1 | the window measures exactly the declared commuting set (and the stabilizers supported in Q) and nothing else | A-S2, A-S3, A-S4; lemma of D 2.2 steps 1 to 3 |
| 2 | the data returns to the code space: after the split every base check of every bound block is definite, with reference = reference at entry xor readout; every ancilla qubit is read and released | lemma step 4; A-S6 completeness; C4 |
| 3 | one outcome record per product, single-assignment, every bit of its parity followed | A-T1, A-T3, A-T4; L3 |
| 4 | the corrected frame rule of D 2.4: every `by` row satisfies z . d(q) = f_G(q) on the full boundary; the rows are complete on labels | A-S6; mutants of D section 4 |
| 5 | allocation, capacity, trips: requests before use, bands injective and inside the totals, bound blocks distinct, cross-trip separation | C4, C5, C6; A-T5, A-T6 |
| 6 | work census: every round, gate, site, syndrome bit, readout bit and parity is listed | L2; L1 (each helper check measures one printed row, acyclic order) |
| 7 | both VMs' charges on a machine file with finite, stated limits | the VMs; decisions N1 and N8 |
| 8 | the lemma proved once; the window-forming pass validated | decision D11; the Lean phase |

Scope note, stated once in the design and once in the report: fault tolerance of the window (the distance of
the merged code, its decoder, whether r rounds suffice, circuit-level faults) is outside what we verify.

## 4. Gap statement for the report (A1, parallel same-block surgery), filled

**Scope.** We verify the ideal circuit: that the listed operations measure the declared products, return the
data to the code space, and are all charged. Fault tolerance of the paper's parallel surgery is outside what
we verify and is not audited here.

**(a) Asserted by the paper.**
- Each layer of parallel two-body PPMs runs in one surgery window of 2d/3 rounds (QUOTED CX:766), with an
  ancilla of gamma x (6P/r), gamma = 1-3 (QUOTED CX:778).
- The assumption is made for unnamed d = 20 codes, not for LP24 (CX:758, :774).

**(b) What an explicit construction costs** (support hypergraph of H:935-938 for same-type sets; our own lemma
for one letter per block, checked per instance; one layer; r = 24, the declared distance of LP24, by the
existing rule for every extraction).
- A step of t = 64 on the adder as we compile it binds 3 to 6 data blocks and 192 to 355 ports: 54,096 to
  106,342 ancilla qubits, 36,614 to 73,372 new checks, 18.8 M to 35.0 M syndrome bits per window (COMPUTED
  `X1_systems.py`); 12.6 M to 23.4 M at r = 16 (MODEL, sensitivity).
- 2,040 two-body steps per addition at t = 64, of which 52 come from splitting mixed layers by letter
  (COMPUTED `X1_windows.py`).
- The window measures the products and the stabilizers in Q only, on the 8 steps checked (COMPUTED
  `X1_systems.py`).
- Frame: about 1,100 to 1,480 `by` rows per data part (COMPUTED `X1_systems.py`).
- Runtime effect: x3.94 to x4.53 on the program at t = 64 on M3 + S2 + S1 phase 2 (MODEL `X6.md`; nothing
  compiled).

**(c) Gaps (none of them about fault tolerance).**
1. The paper gives no construction for a parallel layer (CX:755) and says none is known for an arbitrary set
   "for any code with a guaranteed low overhead" (CX:439).
2. The size figure "ancilla overhead on the order of 1-2x the code size" is attributed to `zhang2025time`
   (CX:753) and is not in that paper, whose plotted costs are 4.3 n to 4.9 n for 30 to 50 operators (COMPUTED
   `REF_zhangli_fig_extract.py`). It matches H:743-747 (inference from the numbers).
3. 2d/3 rounds for a parallel layer: no reference read states it. Five state d or Theta(d); the paper's own
   support is one single-operator gadget (CX:452, :489). We use r = d = 24 and give 2d/3 as a sensitivity
   point.
4. gamma for layers with ZX products: no reference read gives a one-step construction at ancilla O(n).
   Zhang-Li needs two to four same-type rounds with ancilla logical qubits; P's one-step scheme has ancilla
   O~(k omega) (CX:439). We split such layers by letter (x1.043 on the adder at t = 64, COMPUTED
   `X4_verify.py`).
5. Not charged by the paper: bridges between blocks (CX:448); the decode and reaction between the teleport
   layer and the fix-up layers (no term in 3 tau_s); the classical frame after each window; the construction
   of gadgets at run time (CX:448). The fix-up layers are run-time subsets, so a static listing needs either
   one system per subset or a compilation in which their membership is fixed; the paper does not say which.

Not to be charged to the paper: the adder's placement on LP24 and the declared logical basis are ours; every
runtime figure of this feature is MODEL; the text-size problem of section 2.2 is ours.

## 5. Decisions for the owner (reduced list)

Moot under the rule:

| # | Was | Now |
|---|---|---|
| N3 (D7) | what the m = 1 artifact may be called | **closed by the rule**: the one-layer system is the artifact. No caveat beyond the scope note. No m = d folder, no `sampled(n)` point, no `distance=` field |
| N4 | weight bound 64 and refusal above it | **closed**: no bound. Weights are charged; the pass decides by modelled time |
| N6 | a delta_ij logical basis for LP24 | **superseded** by the orbit basis of N5 (a delta_ij pairing is part of it); no separate study |
| D2 | print every layer or expand in the reader | **moot** for layers (there is one). The question returns for shift families under N5 |
| phase 0b items Y1, Y2, Y4 | heavier rows under the bound; delta_ij study; thickened real step | Y4 dropped; Y1 kept only as a cost study (lighter rows for 4 of 25 parts); Y2 replaced by the X side of the orbit basis |

Remaining:

| # | Decision | Recommendation |
|---|---|---|
| N1 (D4) | Blocks inside a window: option A (keep the reservation, no VM change) or B (lift it)? | A, with the three conditions of `V0.md` 8.4. Read `V0_VM_OWNER_correction.md` first (the VM owner's note, which appeared during this revision): "no capacity binds on the CainXu machine" is wrong. The classical bandwidth is 10^6 bits/us, and a real step at t = 64 has 1.05 M to 1.45 M rows per round (COMPUTED `X1_systems.py`), above it if all are measured at once. Whether it binds depends on the helper's form: not established |
| N2 (D1, D3) | Amend the grammar and the frame rule as in `V1.md` 3.4? | approve; it is what makes G5 pass |
| N5 (D10) | Text cap and index option. (a) Cap: of the order of the present stages (parts and systems near the 12.3 MB `.qec`, helpers under 347 MB)? (b) Option (4): an orbit basis for LP24, the layout that goes with it, and family rows on part rows? | (a) yes. (b) approve a second small study first (X seeds and their weights, the frame and bridge families on one whole-orbit window, the layout with its extra blocks, the helper form with the staged-compiler and VM owners); adopt the basis only after it. Until then O1 (literal instances) through phase 3, and no program figure from this feature |
| N7 (D9) | Drop the basis-change pass on the teleport target; use letter-split windows? | yes |
| N8 (D5) | Who sets the fields of a finite CainXu machine file, and from what source? | the owner; existing linear decode fields; no VM change. This is a resource rule (no uniform reaction time), not a fault-tolerance claim |
| N9 | Lowering form B' with the L1 and helper-shape extension? | approve for the staged-compiler lane; read the route-rule prototype first |
| N10 (D11) | Phase 1 with no Lean edit; phase 4 re-estimated with a `requires` arm first? | yes |
| N11 (D16) | A port-side fan ladder with no window (x1.65 to x1.69 on the program, MODEL) before this feature; first window target t = 64? | yes to the fan ladder, after S2 and S1 phase 2. The window target becomes "whole orbits" if N5 (b) is adopted |
| N12 (D14) | Rewrite A1 of the report with section 4 above? Download the four single-shot-surgery papers? | yes to the rewrite. The papers are optional: they can bear only on gap (c)(3) |

## 6. Overall

- Under the rule three of the four remaining criteria pass (G3, G4, and G5 with N2). One fails: text size.
- Phase 1 in reduced scope (grammar with the corrected frame rule and without the removed fields, admission,
  generator, tiers T1 to T6, literal indices) is not blocked by anything in phase 0.
- A program-level figure from this feature needs N5 (b) or a larger cap.
- Order of work is unchanged: S2, S1 phase 2, then this feature.

## 7. Not checked by this file

- The item reports were taken as verified; `X7_text_size.md` has no second-pass verification yet.
- No VM verdict, no compiled figure and no LP24 frame exists for any window.
- `V0_VM_OWNER_correction.md` was read for decision N1 only. Its points a to g (printed contracts in default
  mode, classical memory, two open VM soundness defects that match the shape of a round helper called from
  loops) are not worked into G4 here; they bear on obligation 7 of section 3.
- `GATE.md` section 4 and decisions N3, N4, N6 of `GATE.md` are superseded by sections 4 and 5 here.
