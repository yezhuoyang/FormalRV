# Phase 0 gate: verdict, forced changes, gap statement, decisions

Date 2026-10-06. Written from the eight verified item reports of this folder (`X1.md` with X3, `X2.md` with X5,
`X4.md`, `X6.md`, `V0.md`, `V1.md`, `V2.md`, `REF.md`) and the two owner notes (`STAGED_COMPILER_OWNER_points.md`,
`VM_OWNER_points.md`). No compiler, lake or VM was run for this file; no script was run for it. Every number
below is copied from an item report and keeps that report's label.

Labels: COMPUTED (script) = printed by that script of this folder; MODEL = arithmetic on computed or read values;
QUOTED = file:line. D = `../DESIGN_parallel_surgery.md`; CX, H, L, P as in D.

**Items that failed to produce a result: none.** All nine items of D 7.2 (X1 to X6, V0 to V2) and the reference
study REF (decision D14) have a report, and each report has a second-pass "Verification" section. One check that
the staged compiler's owner asked for during phase 0 is not among those items and was not run, because it needs
a compiler run: one mid-scale mixed-letter part through P2 with `colour-rounds` and `layered-rounds`
(`STAGED_COMPILER_OWNER_points.md`, point 2). It is carried to the next phase (section 3, change 14).

## 1. Verdict per gate criterion (D 7.2)

| # | Criterion | Verdict | Evidence |
|---|---|---|---|
| G1 | bridge degree and new-check weight at t = 64 under the bound 64 | **NOT DECIDED** | see 1.1 |
| G2 | part text and helpers under the text cap for the chosen index option | **FAIL** for O2 and O5; O3 not available; holds only for O1 (one literal instance) | see 1.2 |
| G3 | A-S4 on a real two-body window within 1 GB | **PASS** | see 1.3 |
| G4 | V0 answered; D4 options ready for the owner | **PASS** (the decision D4 itself is open) | see 1.4 |
| G5 | the frame rule of D 2.4 passes T2 and T3 | **FAIL** as written; passes with the corrected rule of `V1.md` 3.4 | see 1.5 |

### 1.1 G1, weights at t = 64

- The program's windows are not the prefix sets of D tables A to C. They are strided, start anywhere in a block,
  and almost always contain logical classes outside the measured set: 22 of 25 distinct sampled parts, 16 of 16
  random parts, median 516 unwanted classes on the random parts. COMPUTED (`X1_verify.py`).
- Rows as D 2.3 step 4 would produce them without a search ("form D"): new-check weight up to 744, bridge degree
  up to 114, logical-check qubit degree up to 1,217; above 64 in new-check weight for 15 of 25 distinct parts
  (12 of 16 random). COMPUTED (`X1_systems.py`, `X1_verify.py`). These are upper bounds for one unsearched choice.
- Rows on single data qubits ("form F"): new-check weight at most 9 and bridge degree at most 48 in 21 of 25
  distinct parts (14 of 16 random). COMPUTED (same). Form F is not designed: its frame rows and the spreading of
  up to 541 port sites over the 182 qubits of a port row are not built.
- For the other 4 of 25 parts (133 to 424 stabilizers supported in Q) no basis of single-qubit rows exists, and
  rows of two qubits leave 381, 381, 16 and 389 rows missing of 416, 384, 504 and 1,480. COMPUTED
  (`X1_verify.py`, exact rank). Rows of weight 3 or more were not searched.
- Side evidence on the prefix window of D table B: bridge size at most 32, new-check weight at most 44. COMPUTED
  (`x2_lp24.py`).
- Why NOT DECIDED and not FAIL: no result shows that every choice of rows exceeds 64. Why not PASS: no
  construction within the bound is known for 4 of 25 sampled parts, the sample is 25 of 1,228 parts, and the
  construction that meets the bound elsewhere is not the one D specifies.

### 1.2 G2, text against the cap

- The cap has no value yet (D 3.1 leaves it to X3). Reference sizes: the LP24 code block is 11.5 MB and the
  installed `CainXu2026.sysprog` stage is 347 MB (QUOTED in `X1.md` 3.2).
- Distinct data parts the adder needs: 1,228 at t = 64 and 7,988 at t = 8. COMPUTED (`X1_windows.py`).
- O2 and O5 need the same parts and helpers. Part text 3.8 to 4.6 GB at t = 64 and 21.4 to 25.7 GB at t = 8;
  helpers 6.5 to 18.8 GB at t = 64. MODEL (part count x sample mean; one significant figure).
- O3 would need 167 parts (0.5 GB of text, 0.9 to 2.6 GB of helpers, MODEL) on a basis in which an index shift is
  a code automorphism. No such LP24 basis is known.
- A fixed index grid lowers the parts to 812 at t = 64 at 1.9 times the steps. COMPUTED (`X1_windows.py`).
- O1 (literal instances only) is within any cap: one data part is 0.6 to 8.5 MB, a port part 0.2 to 0.36 MB.
  COMPUTED (`X1_systems.py`). O1 fires nowhere in the program as written (D 3.7), so it moves no program figure.
- Verdict: no index option that yields a program figure is under a cap near the present stage size.

### 1.3 G3, A-S4

At most 1.7 s per part and 1.9 s per step at t up to 64 (up to 361 bound blocks); 22.8 s for 4,174 bound
blocks; peak process memory 728 to 730 MB for the whole run, of which 358 MB is the joined `.qec` text.
COMPUTED (`X1_systems.py`). The system-level check was exact on the 8 whole steps examined. No rule works on the
direct sum of the bound blocks.

### 1.4 G4, V0 and D4

- V0 has an answer, by reading the VM code (no VM was run). In background mode the OCaml VM keeps a maintained
  block as a constant reservation; a merged round is charged as listed operations on top of it. Qubits, service
  peaks, decoder buffers and `block_rounds` are over-counted; the VM-charged runtime is not. This is already the
  convention of every installed extraction. The Python VM cannot read a background listing.
- Size of the double charge for one ZZ window of 64 products (65 bound blocks): 248,430 qubits, x1.399 at m = 1
  and x1.122 at m = 24 on the bound blocks during the window. MODEL (`V0_double_charge_model.py`).
- Options ready: A (accept, no VM change), B1 (two new `.sysprog` statements), B2 (a contract field), B3 (explicit
  mode for the lane). `V0.md` 8.2 to 8.4. V0 recommends A with three conditions.
- D 7.2 asks that D4 "is decided". The approval of 2026-10-06 took D4 at its recommended option, which was
  "decide after V0". The choice between A and B is therefore still open (decision N1 below).

### 1.5 G5, the frame rule

- What passes on all 12 single-window instances and 3 two-window sequences: records equal the products, every
  base check is definite after the split, the lemma of D 2.2 step 4. COMPUTED (`v1_frame_tests.py`).
- E1: `by` rows cover declared rows only. On T2's own case (Z[0]Z[1] inside one block) the frame is wrong in 4
  of 8 branches. E2: the reference of a base check accumulates over windows; the printed rule fails in 16 of 32
  branches of a repeated window. E3: A-S6 accepts a `fix bridge` row with a wrong selector; "bridge bit alone" is
  wrong in 64 of 128 branches (T3a2). COMPUTED (`v1_frame_tests.py`, `v1_verify.py`).
- The corrected rule (`V1.md` 3.4) passes every branch of all 15 instances. It changes the `by` grammar (a
  product of slot-qualified logical rows), which amends D1 and D3. It was tested as lemma rows on the toy code
  and BB18; no checker for it was written and no LP24 row was used.

## 2. Overall recommendation

**Return to the owner, with the proposal to continue with changes.** D 7.2 says the plan continues only if all
five criteria hold. Two fail as designed (G2, G5), one is not decided (G1), and D4 is open. One finding outside
the criteria is as heavy as any of them: a window at m = 1 has distance 1 (section 3, change 6).

Proposed continuation, if the owner agrees:
1. Phase 1 in reduced scope: the grammar with the corrected frame rule, admission, the generator, the toy and
   mid-scale tiers (T1 to T6), literal indices only (O1). Nothing in phase 0 argues against this part.
2. A phase 0b before any LP24 commitment (phases 3 and 5), small Python only: (a) rows of weight 3 or more for
   the parts where single-qubit rows fail, and form F with its frame; (b) same-type window sizes, unwanted
   classes and part count in a delta_ij basis; (c) a way to bring the distinct parts and the `by` text down
   (fixed grid, unused port logicals, delta helpers); (d) the thickened system m = d on a real step, with sizes.
3. No program-level figure is promised from this feature until phase 0b shows an index option under the cap.
4. Order of work stays S2, S1 phase 2, then this feature (X6: windows are worth x1.02 on M3 as compiled, x1.33
   to x1.34 after S2, and x3.79 to x4.53 only after both; MODEL, parallel-round assumption).

## 3. Changes phase 0 forces on the design (applied to D as revision 3)

| # | Where in D | Change | Source |
|---|---|---|---|
| 1 | 2.4, 3.1, 3.4 (A-S6), 7.1, 4 | Frame rule replaced: reference after = reference at entry xor readout; one uniform row `by <product of slot-qualified logical rows> <readout bits>`; completeness on labels; A-S6 is z . d(q) = f_G(q) on the full boundary; `fix bridge` rows become `by` rows. T2 asserts the product-row frame; a two-window test and two mutants are added. | V1 |
| 2 | 3.5, 3.3 | Round form "open, bridge, close" replaced by form B': closed slot helpers plus one `surgeryBridge<SYSTEM>` helper of whole checks, serial against the slot helpers. L1 must take rows from the part and accept system-ancilla sites; the helper shape gets one more base. | V1, staged owner point 1 |
| 3 | 2.6, 5, summary | Tables A to C describe prefix sets and hold for windows that start at index 0 only. Real steps at t = 64 bind 3 to 6 data blocks: 54,096 to 106,342 ancilla qubits and 18.8 M to 35.0 M syndrome bits at m = 1. Unwanted classes are the normal case; rows per step are 2 to 6 times the products. | X1 |
| 4 | 2.3 step 4, 3.1 | Logical-check rows: the naive rows exceed the bound; single-qubit rows (several port sites per row) meet it where they exist. The grammar must allow a row with several port sites. A window whose rows exceed the bound is refused (serial fallback). | X1 |
| 5 | 3.7, 3.1 | O2 and O5 are infeasible at gigabytes; O3 has no basis; only O1 is available. The text cap gets a value by owner decision. A port part should not print `by` rows for unused logicals (383 or 719 rows today). | X1/X3 |
| 6 | 2.7, summary, 5, D7 | A window with a bridge has distance exactly 1 at m = 1; without a bridge, multi-row sets have weight-4 logical operators, and d(LP24) >= 5. Every m = 1 figure is labelled "skeleton, not fault tolerant". Rules (ii) and (iii) give no saving on program windows; rule (iii) at m = d - 1 is unsafe on a bridged system and the checker refuses it. Only rule (i), m >= d, remains, at 137 n for the table-B window (MODEL). H's hypotheses fail on LP24 (12 dependent checks per type). | X2/X5 |
| 7 | 2.5, D9 | A basis-change pass on the teleport target does not remove the mixed layers: with CCZ states and no logical Hadamard a Toffoli target is measured in X in any compilation. The pass is dropped. Letter-split windows cost x1.043 at t = 64 over the whole adder (x1.097 on the teleport). | X4 |
| 8 | 2.3 step 1 | The representative repair is one linear solve and fails on 20 of 20 random sets of 64 (one-sided cleaning). A delta_ij basis exists for LP24 (median row weight 138, 16 heavy rows up to 974) but is a new logical basis. | X4 |
| 9 | 3.6 | Rewritten from V0: reservation, not listed base rounds; double charge of qubits and services only; a merged round cannot be a maintenance `round_body`; explicit mode has no coverage check, so the compiler must cover bound blocks; the Python VM is a toy oracle only. A table mask in a parity position is accepted by the OCaml VM (by reading). | V0 |
| 10 | 0, D5 | A linear size-dependent decode cost exists in the OCaml VM (`decoder_bandwidth`, `decoder_window_rounds`); MACH declares neither. A steeper cost is a machine and VM language addition. | V0, VM owner point 3 |
| 11 | 5, summary | Runtime figures replaced by X6: three factors; program gain x3.79 to x4.38 (t = 8) and x3.94 to x4.53 (t = 64) on M3 + S2 + S1 phase 2, x5.46 to x7.70 with R4's fix-up-grid unit; all under a parallel-round assumption. With a round as serial as M3's port side, t = 8 falls to x3.30 to x3.84. First target t = 64. A port-side fan ladder with no window gives x1.65 to x1.69 on the program. | X6 |
| 12 | 3.3, 8.1, 8.2 | No Lean module reads the CainXu `.qec`; phase 1 needs no Lean edit and no lake build. "The Lean reader refuses by name" is not possible for an `Option` reader. Phase 4 needs a `requires` arm first and new cases in the pass soundness proofs; its 8 to 14 days need a re-estimate. OCaml sites: collect warning 8, walk wildcard arms by hand. | V2 |
| 13 | 1.2, 6, summary | The six references are read. "Subject to the unread references" is removed and replaced by the four findings of `REF.md` 5. Four single-shot-surgery papers remain unread. | REF |
| 14 | 7.2, 8.1 | Phase 0b added (section 2 above). The compiler-run check of mixed-letter rows through the round templates moves to the start of phase 2. | this gate |
| 15 | 9 | Q1 to Q8 get their answers; six new decisions N1 to N6 and the amendments of D1, D3, D7, D9, D10 are listed. | this gate |

## 4. Updated gap statement for the report (A1, parallel same-block surgery)

**(a) Asserted by the paper.**
- Each layer of parallel two-body PPMs runs in one surgery window of 2d/3 rounds (QUOTED CX:766), with an ancilla
  of gamma x (6P/r), gamma = 1-3 (QUOTED CX:778).
- No construction is given (CX:755); none is known for an arbitrary set "for any code with a guaranteed low
  overhead" (CX:439). The assumption is made for unnamed d = 20 codes, not for LP24 (CX:758, :774).
- "Hundreds of logical operators on distance-~10 codes with ancilla overhead on the order of 1-2x the code size"
  is attributed to `zhang2025time` (CX:753).

**(b) Provided by the cited constructions.**
- For a same-type set of a CSS code, the support hypergraph of H:935-938 gives a merged code that measures the
  set. For products with one letter per block we use our own lemma, checked per instance (15 toy and BB18
  instances pass, COMPUTED `v1_frame_tests.py`); H gives an outline only (H:2155-2161).
- Measured on LP24 at m = 1, r = 24, for the adder as we compile it (COMPUTED `X1_systems.py`, `X1_windows.py`):
  a step of t = 64 binds 3 to 6 data blocks and 192 to 355 ports, with 54,096 to 106,342 ancilla qubits and
  18.8 M to 35.0 M syndrome bits; 2,040 two-body steps per addition, plus 52 from splitting mixed layers by
  letter; the window is exact (measures the products and the stabilizers in Q only) on the 8 steps checked.
- What each reference read in phase 0 gives (`REF.md` 3 and 5): Zhang-Li, any same-type set at ancilla
  O(n_N d q), plotted 4.3 n to 4.9 n for 30 to 50 operators on codes of distance 16 and 5 (COMPUTED
  `REF_zhangli_fig_extract.py`), Theta(d) rounds, a code-distance theorem only; `gu2026`, gamma = 1 for same-type
  merges of restricted patterns on clustered-cyclic codes of rate at most 1/d, LP24 not in the family;
  `xu2025batched`, one round only for identical surgeries on many blocks under expander and
  phenomenological-noise hypotheses.

**(c) Unsupported.**
1. Distance. The skeleton (m = 1) of every two-body window has distance exactly 1: the bridge qubit is a logical
   operator (COMPUTED `x5_distance.py`, `x2_verify.py`). The only cited rule whose premises can be met on a
   bridged window is L rule (i), m >= d: 724,455 ancilla qubits (137 n) for one data block with 64 ports (MODEL).
   That rule is our substitution, its proof is unchecked, and it bounds a code distance, not a fault distance.
   H's distance statements certify no LP24 system examined. gamma = 1-3 rests on sampled distances at d of
   about 10 (CX:778, H:743-747).
2. The size figure at CX:753 is not in the paper it cites; it matches H:743-747, a sampled result for one Pauli
   type (inference from the numbers).
3. gamma <= 3 for layers with ZX products: no reference read gives a one-step construction at ancilla O(n).
   Zhang-Li needs two to four same-type rounds with ancilla logical qubits; P's one-step proof has ancilla
   O~(k omega) (CX:439).
4. 2d/3 rounds for a parallel layer: no reference read states it. Five state d or Theta(d); the paper's own
   support is one single-operator gadget (CX:452, :489).
5. Row weights. On the declared LP24 basis, unsearched rows reach new-check weight 744 and bridge degree 114 at
   t = 64; for 4 of 25 sampled parts no rows within 64 are known (COMPUTED `X1_verify.py`). The basis is ours;
   that a bounded-weight system exists for an arbitrary layer is the paper's assumption.
6. The decoder of the merged code; bridges (excluded by the paper); the decode between teleport and fix-ups; the
   classical frame (about 1,100 to 1,480 `by` rows per data part, COMPUTED `X1_systems.py`).
7. Not read: `cowtan2025fast`, `chang2026constant`, `baspin2025fast`, `zhang2025constant` (single-shot surgery,
   CX:238). They could bear on item 4 only.

Not established on our side, and not to be charged to the paper: the adder's placement on LP24 is ours (the
paper's time-efficient architecture uses unnamed codes, CX:758); every runtime figure of this feature is MODEL.

## 5. Decisions for the owner

| # | Decision | Recommendation |
|---|---|---|
| N1 (D4) | Blocks inside a window: option A (keep the reservation, no VM change) or B (lift it: VM and `.sysprog` or spec change)? | A, with the three conditions of `V0.md` 8.4: the kept reservation is its own report row and window figures are upper bounds; the compiler covers bound blocks in explicit mode; B is reopened only if the reservation decides a schedule on the finite machine. |
| N2 (D1, D3) | Amend the grammar and frame rule as in `V1.md` 3.4 (product `by` rows, slot-qualified; `fix bridge` folded into `by`; accumulating references)? | approve; without it T2 and T3 fail |
| N3 (D7) | The approved "m = 1 main" artifact is a window of distance 1. Keep it as the main artifact? | keep m = 1 only as a labelled skeleton ("not fault tolerant"); quote the m = d folder beside every m = 1 figure; drop rules (ii) and (iii) for program windows; the checker refuses `cited` at m = d - 1 on a bridged system |
| N4 (G1) | Weight bound and what happens above it. | keep 64; a window above it is refused and stays serial; run phase 0b (rows of weight 3 or more, form F with its frame) before phase 3 |
| N5 (G2, D10) | Text cap and index option. | set the cap at the order of the present stage (parts plus helpers of one program under 347 MB); O1 through phase 3; choose a program option only after phase 0b; accept that this feature gives no program-level figure until then |
| N6 | A delta_ij logical basis for LP24 (new; D does not list it). It shrinks consecutive windows away from its 16 heavy rows (\|Q\| x0.25 to 0.82) but replaces the header rows, the ladders and the installed listing. | study it in phase 0b only; no adoption now |
| N7 (D9) | Drop the basis-change pass on the teleport target; use letter-split windows. | yes |
| N8 (D5) | Finite CainXu machine file: who sets `decoders`, `decoder_bandwidth`, `decoder_window_rounds`, bandwidth and memory, and from what source? A cost steeper than linear needs a VM language design. | owner sets the values; start with the existing linear fields; no VM change |
| N9 | Lowering form B' and the L1 and helper-shape extension. | approve B' for the staged-compiler lane (formalrv-45); read the route-rule prototype before fixing the helper shape (VM owner point 2) |
| N10 (D11) | Phase 1 without any Lean edit; phase 4 re-estimated, with a `requires` arm first. | yes |
| N11 (D16) | A port-side fan ladder with no window gives x2.10 on the M3 adder and x1.65 to x1.69 on the program (MODEL). Schedule it before windows? | yes, as a general pass after S2 and S1 phase 2; it is far smaller than this feature. First window target t = 64, not 8. |
| N12 (D14) | Download the four single-shot-surgery papers still unread? Rewrite the report's A1 with section 4 above? | yes to both; `cowtan2025fast` and `chang2026constant` first |

## 6. What this gate did not check

- The item reports were taken as verified; their own "still doubtful" lists stand and are not repeated here.
- No VM verdict, no compiled figure and no LP24 frame exists for any window. Every VM statement is by reading.
- `../README.md` still describes revision 2 and says the phase 0 results are absent. It was not edited (this
  task may write only under `phase0/` and to the design). `docs/codemap/owners.json` was not edited either.
