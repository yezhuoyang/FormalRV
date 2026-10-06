# High-rate surgery as a first-class `.qec` construct: design for owner review (revision 4, fault tolerance out of scope)

Date 2026-10-06. Design only: no compiler, lake or VM was run. Revision 2 answered the three reviews in
`notes/REVIEW_*.md`; the review log is section 10. The owner approved decisions D1 to D16 at their recommended
options on 2026-10-06. Revision 3 records the results of phase 0 (`phase0/`, gate in `phase0/GATE.md`).
Revision 4 applies the owner rule of 2026-10-06, "We don't need to consider fault tolerance": the feature is
verified as an ideal circuit, like every other compiler stage. The gate is re-evaluated under that rule in
`phase0/GATE_rev4.md`, and the one remaining blocker, text size, is studied in `phase0/X7_text_size.md`.

Order of authority: a paragraph marked **Revision 4** governs over one marked **Revision 3**, which governs
over unmarked text. The sections "Revision 3 (after phase 0)" and "Revision 4 (fault tolerance out of scope)"
below list every change. Nothing is built.

Short names: CX = `Library/2603.28627/source/main.tex`; H = `Library/2510.08523/source/main.tex` (Zheng, Jiang,
Xu, "High-rate surgery"); L = `Library/2607.28605/source/main_PRX.tex` (canonical lifted-product codes);
P = `Library/2503.05003/source/parallel_surgery_PRXQresub.tex`; E = `Library/2503.10390/source/main.tex`;
WY = `Library/2410.02213/source/mainArxivFinal.tex`; MACH = `Resource/System/Full/CainXu2026.machine`;
R1..R4 = the notes `notes/R1_paper_claims.md` .. `notes/R4_program_demand.md`; QS = `docs/design/QEC_TO_SYS_PASSES.md`.

## Summary for the owner

**Scope (owner rule 2026-10-06).** Fault tolerance is not considered. We verify the ideal circuit: the window
measures the declared products and nothing else, the data returns to the code space, every operation is
charged. No distance is claimed for any merged code. The system with one layer is the artifact; there is no
thickening.

**What the paper assumes.**
- Each layer of parallel two-body PPMs runs in one surgery window of 2d/3 rounds (CX:766), with an ancilla of
  gamma x (6P/r), gamma = 1-3 (CX:778).
- It gives no construction (CX:755) and says none is known for an arbitrary set (CX:439).
- The assumption is made for unnamed d = 20 codes, not for LP24 (CX:758, :774).

**What we propose to build.** A general, optional feature, with the surgery stated in the `.qec` text:
- `part` and `system` blocks in the `codes:` section: new checks, deformed base checks, which rows multiply to
  each measured logical, the readout, the frame. One part per bound block, plus bridge rows between blocks.
- a `surgery` statement (the set of commuting products, the bound blocks, the ancilla band, one outcome record
  per product), then `extract surgery`, the decodes and `split`.
- an R1 pass (`prepare_qec --opt surgery-windows`), readers, and a lowering to `.sysprog` with generated round
  helpers. No new `.sysprog` operation.
- Rounds per window: r = 24, the declared distance of LP24, as for every extraction. The paper's 2d/3 = 16 is
  a sensitivity folder.

**What is verified** (section 4): the measured set is exact; the data returns to the code space; one outcome
record per product; the corrected frame rule; allocation, capacity and trips; the work census; both VMs'
charges on a finite machine.

**Phase 0 gate under this rule** (`phase0/GATE_rev4.md`).

| Criterion | Verdict |
|---|---|
| weights under 64 | removed: a weight is a cost (gate layers, gates, routes, syndrome bits), not a refusal |
| A-S4 on a real window within 1 GB | PASS: under 2 s per step at t <= 64, peak 730 MB (COMPUTED) |
| V0 answered, D4 options ready | PASS; the choice is decision N1 |
| frame rule | PASS with the corrected rule, once N2 is approved (toy code and BB18; no checker yet) |
| text under the cap | **FAIL with the declared basis**; a way exists and is not built |

**The one blocker: text size** (`phase0/X7_text_size.md`; counts COMPUTED, bytes MODEL).
- With the declared LP24 basis the adder needs 1,228 distinct data parts at t = 64: 2.3 GB of part text and
  3.2 to 6.8 GB of helpers. The best literal cut (a residue grid) needs 319 to 352 parts: 0.6 GB and 0.8 to
  1.9 GB. Smaller t is worse. The stages today are 12.3 MB (`.qec`) and 347 MB (`.sysprog`).
- The LP24 checks are exactly invariant under the shift of the lift group Z_91, and 1,456 of the 1,480 logical
  qubits form 16 orbits of length 91 (COMPUTED). In a basis made of those orbits, a window of whole orbits has
  every row as a family over the shift.
- The 14 whole-orbit Z parts the adder needs are 0.43 MB as family rows, with helpers of 0.4 MB as families
  or 34 to 79 MB literal. The X side is not built.
- It needs a new declared basis, a layout in which layers cover whole orbits (40 to 49 % of the products
  today; 92 % by the shapes of the index sets, MODEL), family rows in the part grammar, and fix-up windows
  whose membership is static.

**What it costs, one layer, real windows** (`phase0/X1.md` 2.4; r = 24).

| Step (register w) | t | Bound blocks | Products | Ancilla qubits (COMPUTED) | New checks (COMPUTED) | Syndrome bits per window (COMPUTED at r = 24) | at r = 16 (MODEL) |
|---|---:|---:|---:|---:|---:|---:|---:|
| InitG teleport Z | 8 | 36 | 32 | 13,833 | 10,447 | 3,566,769 | 2,382,457 |
| InitG teleport X | 64 | 195 | 192 | 54,361 | 36,879 | 18,826,417 | 12,569,065 |
| InitG teleport Z | 64 | 260 | 256 | 75,252 | 51,808 | 25,167,924 | 16,803,700 |
| G s=1 teleport Z | 64 | 361 | 355 | 106,342 | 73,372 | 34,981,078 | 23,356,166 |

- Range over the five t = 64 steps built: 54,096 to 106,342 ancilla qubits, 18.8 M to 35.0 M syndrome bits.
  Ports are 273 of these qubits each and dominate.
- Window time: 24.3 ms if a merged round is as deep as the base round; 47.4 ms at the largest degree of
  single-qubit rows (48); 0.61 s where only heavy rows are known (degree 1,217, 4 of 25 sampled parts) (MODEL).
- Runtime (`phase0/X6.md`, MODEL, nothing compiled): x3.94 to x4.53 on the program at t = 64 on M3 + S2 + S1
  phase 2, against a ceiling of x3.98 to x4.56. Without S2 and S1 phase 2 the windows are worth x1.02.
  With whole-orbit windows and the rest serial: x3.00 to x3.56.

**Gaps of the paper that remain** (none about fault tolerance; section 6): no construction; the "1-2x" figure
cited to `zhang2025time` is not in that paper; 2d/3 rounds for a parallel layer has no supporting reference;
no one-step construction for mixed ZX layers at ancilla O(n); bridges, the reaction between teleport and
fix-ups, the frame and the run-time construction of gadgets are not charged.

**Decisions needed** (section 9.4): N1 (blocks inside a window: keep the VM reservation), N2 (corrected frame
grammar), N5 (text cap; a second small study of the orbit basis before adopting it), and the smaller N7 to
N12. N3, N4 and N6 are closed by the rule.

## Revision 3 (after phase 0)

Sources: the item reports in `phase0/` (each with a second-pass verification section) and `phase0/GATE.md`.
Labels in this section: COMPUTED = printed by a script of `phase0/`; MODEL as in section 0. Nothing here is
compiled or VM-validated. Every VM statement is by reading the code.

Gate result (criteria of section 7.2).

| Criterion | Verdict | Evidence |
|---|---|---|
| bridge degree and new-check weight at t = 64 under 64 | NOT DECIDED | unsearched rows: up to 744 and 114; single-qubit rows: at most 9 and 48 in 21 of 25 sampled parts; no rows known for 4 (COMPUTED `X1_systems.py`, `X1_verify.py`) |
| part text and helpers under the text cap | FAIL for O2 and O5; O3 not available; O1 holds | 1,228 parts at t = 64 (COMPUTED `X1_windows.py`); 3.8 to 4.6 GB of part text, 6.5 to 18.8 GB of helpers (MODEL) |
| A-S4 on a real two-body window within 1 GB | PASS | at most 1.9 s per step at t <= 64, peak 730 MB (COMPUTED `X1_systems.py`) |
| V0 answered, D4 options ready | PASS; D4 itself open | `phase0/V0.md` sections 1 and 8 |
| frame rule passes T2 and T3 | FAIL as written; passes when corrected | defects E1 to E3 (COMPUTED `v1_frame_tests.py`) |

Change log. "Was" is revision 2.

| # | Sections | Was | Now | Source |
|---|---|---|---|---|
| R3-1 | 2.4, 3.1, 3.4, 4, 7.1 | `by` rows on declared rows; readout of a_s is the value of check s; `fix bridge` rows with a bridge selector | reference after = reference at entry xor readout; one row kind `by <product of slot-qualified logical rows> <readout bits>`; completeness on labels; A-S6 is z . d(q) = f_G(q) on the full boundary; `fix bridge` folded into `by` | V1 |
| R3-2 | 3.5, 3.3 | round emitted as open, bridge gates, close; helper shape `(dbase, abase, cbase)` | form B': closed slot helpers and one `surgeryBridge<SYSTEM>` helper of whole checks; one more base formal; L1 takes rows from the part | V1 |
| R3-3 | 2.6, 5, summary | sizes of prefix sets | prefix tables hold for windows that start at index 0; real steps are larger and have unwanted classes | X1 |
| R3-4 | 2.3, 3.1 | one bridge per product, lightest row by a bounded search | rows with several port sites allowed; a window above the weight bound is refused | X1 |
| R3-5 | 3.7, 3.1 | choose among O2, O3, O5 after X1 | none of them is feasible as measured; O1 only; cap value by owner decision | X1, X3 |
| R3-6 | 2.7, 5, summary | m = 1 as the main point; rules (ii), (iii) open | m = 1 has distance 1 and is labelled a skeleton; rules (ii), (iii) give nothing on program windows; rule (iii) at m = d - 1 is refused on a bridged system | X2, X5 |
| R3-7 | 2.5 | a basis-change pass on the teleport target removes our mixed layers | it does not; the pass is dropped; letter-split windows cost x1.043 at t = 64 | X4 |
| R3-8 | 2.3 step 1 | bounded search for representatives | one linear solve, which mostly fails on the declared basis; a delta_ij basis exists but is a new logical basis | X4 |
| R3-9 | 3.6 | open | answered by reading; D4 options A, B1, B2, B3 | V0 |
| R3-10 | 0 | a size-dependent decode cost is required | a linear one exists in the OCaml VM; MACH declares neither field; a steeper one is a language addition | V0 |
| R3-11 | 5, summary | x3.3 to x4.3 (t = 8), x5.5 to x7.0 (t = 64) | X6 figures with their conditions; first target t = 64 | X6 |
| R3-12 | 3.3, 8.1, 8.2 | 30 Lean modules to survey; Lean reader refuses by name in phase 1 | no Lean module reads the CainXu `.qec`; no Lean edit in phase 1; phase 4 needs a `requires` arm and a re-estimate | V2 |
| R3-13 | 1.2, 6, summary | two size-claim references unread | all six read; four findings replace the conditional sentence | REF |
| R3-14 | 7.2, 8.1 | phase 0 then phase 1 | phase 0b proposed before any LP24 commitment | gate |
| R3-15 | 9 | Q1 to Q8 open; D1 to D16 | answers in 9.1; decisions N1 to N12 in 9.3 | gate |

## Revision 4 (fault tolerance out of scope)

Owner rule of 2026-10-06, verbatim: "We don't need to consider fault tolerance". It matches the standing rule
that compiler verification is for the ideal circuit. Sources of this revision: the rule, `phase0/GATE_rev4.md`
and `phase0/X7_text_size.md` (small Python on the installed text; nothing compiled).

What the rule fixes.
- The system with one layer is the artifact. Thickening is not a requirement and not a cost of ours.
- Distance, decoder performance and the weight or degree of merged checks are not gate criteria and not
  verification obligations. A weight stays only as a cost we charge: gate layers per round, gates, routes,
  syndrome bits.
- Fault tolerance of the paper's parallel surgery is stated once as a scope note in the report. Distance
  findings are not audit gaps.

Change log. "Was" is revision 3.

| # | Sections | Was | Now |
|---|---|---|---|
| R4-1 | summary, 0, 2.6, 5 | figures at m = 1 and m = 24; m = 1 called a skeleton | one layer only; the m = 24 rows and columns are removed; real windows from X1 in the summary |
| R4-2 | 2.1, 2.3 | support hypergraph plus thickening; `cycle` checks; a `sampled(n)` point | support hypergraph, one layer; no thickening step, no `cycle` checks, no sampled point |
| R4-3 | 2.7 | the `distance=` field, its three spellings, the premises of L's rules, the phase 0 distance findings | one fixed statement: no distance is claimed or checked. The findings stay in `phase0/X2.md` and are used nowhere |
| R4-4 | 3.1, examples | `layers=`, `type2=`, `distance=`, `cycle` rows | dropped from the grammar (they cost reader arms, a recomputation, mutants and tests even when unused); `cokernel=` stays |
| R4-5 | 2.3, 3.4 | bound 64 on new-check weight and bridge degree; a window above it is refused | no bound and no refusal. The generator prefers rows with fewer gate layers; the pass emits a window when its modelled time beats the serial time. A-S5 checks `sites=`, `ancilla=`, `cokernel=` only |
| R4-6 | 2.4 | r = d "unclaimed to suffice"; readout detectors decoded | r = 24 as declared by the code, the existing rule; 2d/3 as a sensitivity folder; the cokernel parities are deterministic readout bits |
| R4-7 | 4 | a list of things not verified, most of them about fault tolerance | the obligations that remain for the ideal circuit, and one scope note |
| R4-8 | 4, 7.1 | mutants 4 and 13; `layers=2` cases in T4 and T6 | removed |
| R4-9 | 6 | gap template with distance, decoder and row-weight items | scope note; five factual gaps; rules for filling it |
| R4-10 | 7.2 | gate: two FAIL, one NOT DECIDED | weights removed as a criterion; A-S4, V0 and the corrected frame rule pass; text size fails with the declared basis |
| R4-11 | 3.1, 3.7 | index options O1 to O5; only O1 feasible | X7: no literal option fits; an orbit basis with whole-orbit windows and family rows does, on the Z side as measured; needs a new basis, a layout and a grammar extension (decision N5) |
| R4-12 | 7.2, 8 | phase 0b items Y1 to Y4 | Y3 done (X7); Y4 dropped; Y1 kept as a cost study; Y2 replaced by the X side of the orbit basis |
| R4-13 | 8.3 | risks 1, 10, 12, 13 (distance, hook errors, no bounded rows, the skeleton) | withdrawn; four risks added (the new basis, the layout, static fix-up windows, family helpers) |
| R4-14 | 9 | decisions N1 to N12 | N3, N4, N6 closed by the rule; the reduced list is section 9.4 |

Not changed by this revision: the lemma of section 2.2, the corrected frame rule of section 2.4, the
statements of section 3.2, the lowering form B', the VM study (V0) and decision N1, the runtime model (X6).

## 0. Labels and the machine of every figure

Three labels are used. No figure in this document is above MODEL.

| Label | Meaning |
|---|---|
| MODEL | arithmetic on read values or on bit-mask computations; not compiled |
| COMPILED (unaccepted) | read from a listing that the compiler checkers produced but that is not accepted and not replayed by the VMs |
| VM-VALIDATED | both VMs accept the listing on a machine file whose limits are finite and stated |

The machine.
- MACH line 1 sets `qubits`, `max_parallel_gates` and `decoders` to 10^12, `classical_data_bandwidth` to
  10^6 bits/us, `decoder_latency_ns` to 1,000,000 and `magic_state_latency_ns` to 1,000.
- On MACH no limit binds. A merged window of 10^5 to 10^7 syndrome bits is decoded in the same 1 ms as one base
  round. That is a uniform reaction time in effect, which the owner rule of 2026-09-29 forbids.
- Revision 1 said "No uniform reaction time is assumed". That sentence is withdrawn.
- Requirement: before any figure of this feature is called VM-VALIDATED, a finite machine file exists in its own
  fixed-spec folder, with a decoder count, a classical bandwidth, a classical memory and a decode cost that grows
  with the number of syndrome bits of the decoded band (decision D5).
- The OCaml VM does not check routes (commit 99c0bb0c). A routed figure is validated by the Python VM only.
- **Revision 3 (V0).** The OCaml VM already has a decode cost that grows linearly with the syndrome bits
  (`decoder_bandwidth`) and a buffer rule (`decoder_window_rounds`). MACH declares neither. A cost steeper
  than linear is a machine and VM language addition and needs its own design. The Python VM cannot read a
  background listing, a table or a `case`; it is an oracle for explicit or unmaintained toy listings only.

Syndrome data per window (MODEL; r = 24 rounds; rows per round = base rows of the bound blocks + added rows;
window bits = r x rows + ancilla readout).

| Window | bound blocks | rows per round | bits per window |
|---|---:|---:|---:|
| today's two-block merge (R3 section 2.4) | 2 | 7,644 + 2 | 183,504 |
| X, t = 64, one block (not a program window) | 1 | 4,157 | 100,041 |
| Z, t = 64, one block (not a program window) | 1 | 4,519 | 109,275 |
| ZZ, 64 two-body products, lower bound (prefix set) | 65 | 260,775 | 6,276,955 |
| real step, InitG teleport Z, t = 64 (COMPUTED `phase0/X1_systems.py`) | 260 | 1,045,528 | 25,167,924 |
| real step, G s=1 teleport Z, t = 64 (COMPUTED, same) | 361 | 1,453,114 | 34,981,078 |

Averaged over a round of 0.951 ms the 65-block window produces 274 bits/us and the 361-block step 1,528
bits/us (MODEL). **Revision 4.** Every system in this document has one layer; the rows with m = 24 are
removed.

**Revision 4, from `phase0/V0_VM_OWNER_correction.md` (the VM owner's note, not written by this lane).** The
sentence "On MACH no limit binds" above is wrong. MACH sets `classical_data_bandwidth`, `ancilla_bandwidth`
and `qubit_routing_bandwidth` to 10^6, and the VM charges each one-bit measure 1 bit/us while it runs,
concurrent statements adding. A real step at t = 64 has 1,045,528 to 1,453,114 rows per round (COMPUTED
`phase0/X1_systems.py`), which is above 10^6 if all are measured at once. Whether the limit binds depends on
the helper's form and is not established. The averages above are not the VM's rule. Decision N1 must not be
taken on "nothing binds".

## 1. What the paper asserts, what it cites, what it declines to specify

### 1.1 Verbatim

| Line | Text |
|---|---|
| CX:435 | "The fault-tolerance of the surgery gadget is ensured if the following conditions hold [cross2024improved, he2025extractors, zheng2025high]: (i) the merged code has distance d~ = Theta(d), (ii) the merged code remains qLDPC, and (iii) tau_s = Theta(d)." |
| CX:439 | "High-rate surgery: dim ker H_X'^T = t > 1. This gadget measures up to t logical operators in parallel. Note that this entails that the ancilla system A is either a graph with multiple connected components (i.e. a union of disjoint, graph-based ancilla systems) or a hypergraph." |
| CX:439 | "we refer to any scheme that can measure multiple logicals in parallel using an ancilla whose size is bounded by that of the data code, i.e. \|A\| = O~(n), as a high-rate surgery gadget." |
| CX:439 | "although we do not know such a construction yet that can measure an arbitrary set of logically non-overlapping logicals (including Y- and XZ-type) for any code with a guaranteed low overhead" |
| CX:753 | "we assume logical gadgets capable of measuring many logically disjoint PPMs on high-rate codes in parallel ... achieving parallel measurements of up to hundreds of logical operators on distance-~10 codes with ancilla overhead on the order of 1-2x the code size [zhang2025time]. Ongoing work further develops these constructions for LP codes [zheng2026high]." |
| CX:755 | "Our goal is not to specify concrete circuits or instruction sets, but to provide an approximate resource estimate" |
| CX:763-764 | teleport by "a single layer of parallel ZZ PPMs"; fix-ups by "two layers of parallel ZZ or ZX measurements with the assistance of up to 3P ancilla logical qubits" |
| CX:766 | "Assuming each layer of parallel two-body PPMs can be implemented in parallel using, e.g. high-rate surgery, the total time cost of gate teleportation and fixups is therefore 3 tau_s = 2d, where d is taken to be 20" |
| CX:778 | "We estimate the required ancilla size as gamma (6P/r) ... gamma ~ 1-2 for d~10 codes with X- or Z-type measurements using high-rate surgery [zheng2025high]. To account for larger codes and more complex PPMs, we consider gamma = 1-3 ... future work can benchmark and optimize logical gadgets for measuring parallel PPMs." |

Full list with the other lines: R1 sections (a) to (d).

### 1.2 Which construction it leans on

| Reference | Role in the paper | In `Library/` |
|---|---|---|
| `zheng2025high` = H | named basis of the parallel layers and of gamma (CX:218, :230, :778) | yes |
| `cowtan2025parallel` = P | general mixed-type scheme, proved, ancilla O~(k omega) (CX:439) | yes |
| `zhang2025time` | cited for the "1-2x" ancilla figure (CX:753). The figure is not in it: a general same-type scheme at O(n_N d q), plotted 4.3 n to 4.9 n (`phase0/REF.md`) | yes; read in phase 0 |
| `gu2026qgpuparallellogicquantum` | O(n) ancilla, cited at CX:439 (`main.bbl:732`): gamma = 1 for restricted same-type patterns on clustered-cyclic codes of rate at most 1/d | yes; read in phase 0 |
| `zheng2026high` | LP codes, "In preparation" (`main.bbl:576`) | L has the same four authors and the content; treating L as this reference is R2's inference, not a fact from the bibliography |
| `cowtan2025fast` (2510.14895), `chang2026constant` (2603.02157), `horsman2012surface`, `zhang2025constant` (2505.06981) | cited | no |

**Revision 3 (REF).** The six papers that were missing were read in phase 0 (`phase0/REF.md`): the two above and
`xu2025batched`, `xu2024fast`, `xu2024constant`, `cohen2022low`. The sentence "subject to the unread
references" is withdrawn. Still not in `Library/`: `cowtan2025fast`, `chang2026constant`, `baspin2025fast`,
`zhang2025constant` (single-shot surgery, CX:238).

### 1.3 What it declines to specify

1. Any construction for a parallel layer (CX:755, :778).
2. Mixed ZX layers. The time-efficient estimate assumes gamma = 1-3 for layers that include ZX products (CX:764,
   :778). The only cited scheme with a proof for mixed types has ancilla O~(k omega), not O~(n) (CX:439). The
   paper states this as an open problem; it does not hide it.
3. gamma at d = 20 to 24 and P = 1,160: the range 1-3 is chosen, not derived. It rests on sampled distances at d
   of about 10 and an extrapolation (CX:778).
4. The merged-code distance and the logical error of a layer of about P gadgets: not found. The only simulated
   gadget measures one operator on bb_18 (CX:452).
5. Rounds. The paper uses 2d/3 per layer (CX:489, :766). CX:435 requires only tau_s = Theta(d), and CX:452 and
   CX:489 justify tau_s = 15 numerically on one bb18 gadget. The gap is: justified numerically for one
   single-operator gadget, not for a parallel layer. H says "Repeat for d rounds" (H:911); P pads with d rounds
   (R2 item 4).
6. Bridges between blocks are excluded from every ancilla count (CX:448).
7. The decode between the teleport layer and the fix-up layers: no term in 3 tau_s (R4 section 1).
8. The classical cost of building gadgets at run time is acknowledged and not charged (CX:448).

**Revision 4.** Items 3 and 4, and the distance part of item 5, are about fault tolerance. They describe the
paper and are not reported as audit gaps (section 6). Items 1, 2, 6, 7 and 8 and the missing reference for
2d/3 rounds in item 5 remain.

Scope fact for the report. The 97 days belong to the time-efficient architecture on unnamed d = 20 codes at
rate 20 % or 30 % (CX:758, :774). The figure is an adder proxy with the lookup uncosted (CX:751). A parallel pass
on our LP24 program extends the paper's sequential architecture. Any ratio of our program time to 97 days is
therefore not a like-for-like comparison, and the report must say so wherever the ratio appears.

## 2. The construction, made explicit

### 2.1 Choice

| Candidate | Why chosen or not |
|---|---|
| **Support hypergraph, one layer** (H:935-938, the "transversal-type" Gamma of H:924) | **The generator.** It is our deterministic variant of H steps 1-4. It differs from H in two places: H chooses logical checks "through a distance estimation algorithm in GAP" (H:937) and adds Z-logicals of the ancilla as checks "if one can find a low-weight basis" (H:938); we choose rows by their cost (sites, gate layers) and print the weights. **Revision 4:** no thickening. H steps 5-7 and L's thickening exist only to reach a distance, which is outside what we verify. |
| H steps 5-7 (sampled distance boosting), L thickening (L:4357-4372) | Not built (revision 4). They change the distance and not the measured set. The `sampled(n)` point of decision D7 is dropped. |
| H algebraic (HGP ancilla) | Not constructive for LP codes: "It is nontrivial to construct such diagrams" (H:1813); LP "left to future work" (H:570). |
| L intra-column and inter-column gadgets | Second generator, later. Hypotheses unverified for LP24: canonical alignment (L:661-663), seed rank (L:4774), 24 residual logical qubits (R2, H3), cycle checks for two-body sets (L:4805, construction not found). |
| P branching + gauging + adapters | Not followed. Proved for any LDPC code and mixed types; R2's estimate is of order 10^5 ancilla qubits for 100 measurements on LP24. Reference for the gap statement. |
| E extractors | Not applicable: "an EAC block measures one logical Pauli operator per logical cycle" (E:200). |

### 2.2 Input, normal form and our lemma

Input.
- A code C: the direct sum of the bound blocks, each a declared code without `phase` rows (cold-storage phases
  are refused in the first phases).
- A set S = {P_1 .. P_t}. Each P_j is one Pauli string: the product of the declared logical rows of its factors,
  with cancelling qubits removed.
- Q := the union over j of the supports of the strings P_j. For a two-body product inside one block this is the
  support of the product row, not the union of the factor rows.
- **Letter consistency:** every q in Q carries one Pauli letter L_q in every P_j that contains it. This is the
  condition of WY:893, which WY states for separate gauging graphs; we use only the condition.
  - Same-type sets always satisfy it, with any overlap and with shared factors.
  - X[d]Z[p] across two blocks satisfies it.
  - An X-type and a Z-type operator of one block satisfy it only if their chosen representatives share no qubit.
  - Letter consistency implies that the chosen strings commute. The `commuting=` field therefore belongs to the
    statement (logical labels) only.

Normal form.

| Part | Content |
|---|---|
| ancilla qubits | E: one qubit a_s per base check s that anticommutes with L_q at some q in Q. B: one qubit per logical check (bridge). |
| preparation | every ancilla qubit in \|0> |
| new checks | for each q in Q: N_q = (L_q at q) x X on {a_s : s anticommutes with L_q at q} x X on {b in B : q in rho_b} |
| deformed checks | for each s in E: s x Z on a_s. A qubit of B has no deformed check; its readout is random. |
| kept checks | every other base check, unchanged |
| readout at split | every ancilla qubit in Z |

Notation: for u a subset of Q, L(u) is the product of L_q over u. The boundary d maps u to the pair
(the set of s in E that anticommute with L(u), the values rho_b . u).

**Lemma (own; not cited).** H's lemma covers one Pauli type on a CSS code (H:348-353, H:2151). H gives the
mixed-letter cone as an outline and warns that commutation is not guaranteed in general (H:2155-2161). The four
statements below are ours. The correctness reviewer re-derived them. They are checked per instance by A-S2 to
A-S6, and they are to be proved once in Lean or in a written proof (decision D11).

1. *The rows commute.* Two new checks are single-qubit Paulis on different data qubits and X on the ancilla.
   A new check N_q and a deformed check s x Z(a_s) anticommute on q exactly when a_s is in N_q, so the two signs
   cancel. A kept check commutes with L_q at q by the definition of E. Base checks commute with each other.
2. *What is measured.* The product of N_q over u is L(u) times X on d(u). It has no ancilla support exactly when
   d(u) = 0. A product of deformed checks always has ancilla support. So the data-only part of the merged group
   is generated by the kept checks and M = { L(u) : d(u) = 0 }. With no logical check, d(u) = 0 says that L(u)
   commutes with every base check.
3. *Logical checks exist.* Let K be the kernel of the E part of d, and W the subspace of K whose operators lie
   in (stabilizers) x span(S). A linear functional on K that vanishes on W extends to Q, so it is u -> rho . u for
   some row rho. dim(K/W) such rows make the kernel of d equal to W. Their weight is not bounded.
4. *What is preserved, and the frame.* Let R be a logical operator of C that commutes with M. Then
   f_R(q) = [R anticommutes with L_q at q] vanishes on the kernel of d, so there is z on the ancilla with
   z . d(q) = f_R(q) for every q. R x Z(z) commutes with every merged row. After the Z readout, R is preserved up
   to the sign z . readout. Two solutions z differ by an ancilla Z operator that commutes with every new check;
   it was +1 at preparation and stays +1 in the ideal case. A base check s in E has the value of the readout of
   a_s.

Sizes by construction: each data qubit of Q is in exactly one new check. New check weight = 1 + (anticommuting
base checks at q) + (bridges at q). Deformed check weight = base weight + 1. On LP24 single-type sets: new checks
of weight 4 or 8 before bridges, deformed checks of weight 11.

### 2.3 Algorithm (generator `support`)

1. Choose representatives. Start from the declared rows. If a letter conflicts, try to remove the conflict by
   multiplying rows by base checks (bounded search). Print whether the search ran and what it found. If the
   conflict remains, the pass splits the set (section 2.5).
2. E := base checks anticommuting with some L_q. Build N_q and the deformed checks.
3. K := kernel of the E part of d. Split K as (stabilizers supported in Q) + span(S) + a complement U.
4. Add dim U logical checks (step 3 of the lemma). For t two-body products on disjoint factors, dim U = t. With
   shared factors it is smaller: Z[a]Z[p1] and Z[a]Z[p2] need 1. Choice of rho: the lightest found by a bounded
   search; the weight is printed. H gives no guarantee here for a non-canonical basis (H:928).
5. Cokernel: g = |E| + |B| - rank of d is printed (`cokernel=`). **Revision 4:** no `cycle` checks and no
   type-2 count. An ancilla Z operator that commutes with every new check is +1 at preparation and stays +1 in
   the ideal circuit; measuring it adds nothing to the measured set.
6. (Removed in revision 4: thickening. Every system has one layer.)
7. Frame rows (step 4 of the lemma): for each declared logical row R of a bound block that commutes with M and
   has f_R not zero, one row z_R; for each bridge, one logical factor and its selector.
8. Output the `part` and `system` blocks of section 3.1.

**Revision 3 (X1, X4).**
- Step 1 is one linear solve, not a search. On the declared basis one-sided cleaning fails for 20 of 20 random
  sets of 64. The pass splits by letter instead (section 2.5).
- Step 3: on real windows the complement U is not of dimension t. Most windows hold logical classes outside
  the measured set (22 of 25 sampled parts at t = 64; median 516 on the 16 random ones), and each needs a row.
- Step 4: the rows of an unsearched choice exceed the bound of 64 (new-check weight up to 744, bridge degree up
  to 114). Rows on single data qubits, each with several port sites, stay at 9 and 48 in 21 of 25 sampled
  parts. For the other 4 no rows of weight 1 or 2 exist; heavier rows were not searched. The generator must
  allow several port sites per row, print the weights, and refuse a window above the bound.
- Step 7 follows the corrected frame rule of section 2.4.

**Revision 4: weights are a cost, not a refusal rule.**
- The bound of 64 is dropped. No row weight or qubit degree makes a window inadmissible.
- A weight is charged where it costs: a qubit of degree w needs at least w gate layers in a round (section 5),
  each site is one gate and one routed gate, and each row is one syndrome bit per round.
- The generator chooses, among valid rows, those with the fewest gate layers: single-qubit rows where they
  exist (largest degree 48 in 21 of 25 sampled parts at t = 64), the unsearched rows elsewhere (degree up to
  1,217, COMPUTED `phase0/X1_systems.py`). The weights are printed.
- Whether a window is emitted is a cost decision of the pass: it emits the window when the modelled window
  time is below the serial time of the same products, and says so in its report. A degree of 1,217 gives a
  round of 25.3 ms and a window of 0.61 s (MODEL, section 5), against 0.138 s per serial product in M3.

### 2.4 Schedule, rounds, outcomes, frame

1. Request the ancilla qubits and prepare them in |0>.
2. r rounds of the merged code: kept, deformed and new checks. The merged round replaces the base round
   of every bound block during the window. How the VMs account for that is open (section 3.6).
3. **Outcome of P_j.** sign_j x the parity of the decoded values of the new checks N_(q,l) over q in u_j and over
   all m layers l. A product over one layer has support on the vertical ancilla qubits and is random; revision 1
   was wrong here for m > 1. The sign is computed in Z_4, because a declared Y is i X Z. A base check named in the
   row contributes its tracked sign and must be a kept check.
4. **Split.** Measure every ancilla qubit in Z.
   - The readout of a_s (layer 1) is the value of base check s. It becomes the decoder's reference for s. No
     physical correction is applied.
   - Each preserved logical row R takes the frame bit z_R . readout (lemma, step 4). The rows z_R are printed in
     the `.qec` text (`by` rows). Only the layer-1 readouts of E and B enter.
   - Each bridge b gives one logical factor F_b, applied when a printed parity of readout bits is 1
     (`fix bridge` rows). This is the usual byproduct of a joint measurement.
   - Every other parity of the readout (the cokernel) is deterministic in the ideal circuit. It is listed and
     charged as readout bits (revision 4).
   - Example (correctness review F5). On `FourTwoTwo`, measuring only logZ[0] = Z0Z2 gives one ancilla qubit and
     the row `by X[1] a[0]`: logX[1] = X0X2 is flipped when the readout is 1.
5. **Classical cost of the frame.** Revision 1 lowered the frame to a `decode`, charged 1 ms on MACH. That is
   withdrawn. The frame is precomputed parities: the sum of the weights of the `by` rows, in record reads per
   window, plus |E| reference bits. The number and weight of `by` rows on LP24 are not known (experiment X1). A
   data block has up to 1,480 - t preserved rows of the conjugate type. Neither H (H:911-913, "Apply Pauli frame
   correction") nor CX states this cost.
6. **Rounds.** r is a field of the `.qec` text. Default r = the declared d of the base code (24 on LP24), after
   H:911. That r = d suffices for this merged code is unclaimed. The paper's 2d/3 is a sensitivity point in its
   own folder.

The frame rule of items 4 and 5 was new in revision 2 and unreviewed (open question Q3).

**Revision 3 (V1): item 4 is corrected.** Three defects were found on the toy code (`phase0/V1.md` 3.3).
- E1. `by` rows on declared rows only miss a preserved product of declared rows. Measuring Z[0]Z[1] inside one
  `FourTwoTwo` block leaves logX[0] logX[1] flipped in 4 of 8 branches with no row saying so.
- E2. "The readout of a_s is the value of base check s" holds only if s entered the window at +1.
- E3. A-S6 did not check the selector of a `fix bridge` row, and the bridge bit alone is not the selector in
  general (wrong in 64 of 128 branches of T3a2).

The rule that replaces item 4 (it passes every branch of 12 single-window instances and 3 two-window
sequences, COMPUTED `phase0/v1_frame_tests.py`; no checker for it is written yet):
1. Reference bits: for each s in E, reference(s) after the split = reference(s) at entry xor readout(a_s,
   layer 1). In every round of the window the expected value of the deformed check is reference(s) at entry.
2. Frame rows: one kind, `by <product of declared logical rows> <readout bits>`. In a part the factors are
   rows of the part's code and the bits are `a[k]`. In a system the factors are slot-qualified and the bits
   are `s.a[k]` and `bridge[b]`. When the parity of the bits is 1, the named operator changes sign.
3. Completeness: the `by` operators and the preserved operators with a zero row generate every logical
   operator that commutes with all measured products, modulo those products. Decided on labels.
4. A-S6: for each `by` row with operator G and bit set z, z . d(q) = f_G(q) for every q in Q, with d the full
   boundary (E and bridges).
5. A `fix bridge` row is a `by` row whose operator crosses a bridge. The example rows of section 3.1 that use
   `fix bridge[v] ... on bridge[v]` are superseded: example T3a2 reads `by X[0.0]X[1.0] 0.a[0] bridge[0]`.
6. Convention: a logical operator is the product of the declared rows, and its sign includes the reference
   bits of the checks. A `pauli_frame_update` is derived from the rows by duals computed on labels.
This amends the grammar approved under D1 and D3 (decision N2).

**Revision 4.**
- Item 3: there is one layer, so the outcome of P_j is the parity of the new checks N_q over q in u_j, times
  the sign.
- Item 4: the other parities of the readout (the cokernel) are deterministic in the ideal circuit. They are
  listed and charged as readout bits and are not interpreted.
- Item 6: r is the declared distance of the base code, 24 on LP24. This is the existing rule for every
  extraction in the repository, not a claim about the merged code. The paper's 2d/3 = 16 is a sensitivity
  folder. Whether either number of rounds is enough for fault tolerance is outside what we verify.

### 2.5 Types, overlaps, and whose gap a mixed layer is

| Case | Handling |
|---|---|
| X-type or Z-type set, any overlap, shared factors | one window |
| products across blocks, one letter per block (ZZ, XX, X[d]Z[p]) | one window; dim U bridges |
| X-type and Z-type operators of one block | one window if the representatives can be made letter-consistent (step 1 of 2.3). In a basis with \|x_i meet z_j\| = delta_ij (P:714) operators on different logical qubits never share a qubit, and H:2161 says this removes the obstruction. Our header basis is solver output and is not of that form. So the obstacle measured so far is our basis, not the absence of a construction. Experiment X4 decides. Otherwise the pass splits the layer into letter-consistent windows. |
| Y on a data logical | one window if the Y row (weight 245 to 2,081 on LP24) is letter-consistent with the rest; otherwise its own window. Not covered by H:2151. |
| a commuting set with no letter-consistent partition order | serial fallback (today's merges). P's four-step scheme (P:828-948) is not implemented. |

Mixed layers in the adder, in two parts.
- **Ours.** Our Toffoli teleports with ZZ, ZZ, XZ (R4 section 1). The paper teleports by "a single layer of
  parallel ZZ PPMs" (CX:763). The count "78 of 84 Toffoli layers are mixed" (R4) comes from our X-basis target. A
  basis-change pass on the teleport target would remove it. That pass is not designed here (decision D9). Its
  extra windows are charged to us, not to the paper.
- **The paper's.** Only the fix-up layers are mixed: "ZZ or ZX" (CX:764). Extra windows there are gap (c)(2).
- How many extra windows each part costs is an output of experiment X1.

**Revision 3 (X4): the attribution above is corrected.**
- With CCZ states and no logical Hadamard a Toffoli target is measured in X in any compilation, ours or the
  paper's. "A single layer of parallel ZZ PPMs" (CX:763) describes a CCZ gate. A basis-change pass on the
  teleport target does not remove the 78 of 84 mixed layers; that pass is dropped (decision N7).
- What is ours: the declared basis, the order of our fix-up merges, and placing the adder on LP24.
- Splitting by letter is cheap at the plan's sizes: over teleport, fix-up and CX layers together x1.003 at
  t = 8, x1.043 at t = 64, x1.188 at t = 256 (COMPUTED `phase0/X4_verify.py`, register w).
- A basis with |x_i meet z_j| = delta_ij exists for LP24 (median row weight 138; 16 rows above 500, largest
  974; COMPUTED `phase0/X4_lp24_letters.py`). It is a new logical basis: a declared Z row is a product of a
  median of 362 of its rows. Adopting it replaces the header rows everywhere (decision N6).

### 2.6 What is known for LP24 (MODEL input; prefix sets of the header basis)

Table A. **Single-type sets on one block. These are not program windows**: every data-touching PPM of the program
is two-body with a port that is its own LP24 block (R3 section 1.4, R4 section 1). Rows 0..t-1 of the header
basis; rank H_X = rank H_Z = 1,899; `notes/D_support_hypergraph_size.py` and the correctness review, section 3.

| Set | \|Q\| | \|E\| | stabilizers in Q | unwanted classes | cokernel g | ancilla qubits |
|---|---:|---:|---:|---:|---:|---:|
| X, t = 1 | 182 | 273 | 0 | 0 | 92 | 273 |
| X, t = 64 | 335 | 273 | 0 | 0 | 2 | 273 (0.05 n) |
| X, t = 256 | 527 | 273 | 0 | 0 | 2 | 273 |
| X, t = 1,160 | 2,244 | 1,092 | 0 | 0 | 8 | 1,092 (0.21 n) |
| X, t = 1,480 | 3,854 | 1,911 | 475 | 0 | 12 | 1,911 |
| Z, t = 1 | 182 | 273 | 0 | 0 | 92 | 273 |
| Z, t = 64 | 697 | 819 | 0 | 0 | 186 | 819 (0.16 n) |
| Z, t = 256 | 1,431 | 1,365 | 0 | 0 | 190 | 1,365 (0.26 n) |
| Z, t = 1,160 | 4,176 | 1,911 | 1,104 | 13 | 12 | 1,924 (0.36 n) |
| Z, t = 1,480 | 4,520 | 1,911 | 1,141 | 0 | 12 | 1,911 (0.36 n) |

- Ancilla = |E| + |B|. **Revision 4:** the thickened column is removed.

Table B. **One ZZ window of 64 two-body products: lower bound.** Data rows logZ[0..63] of one block; 64 port
blocks at logZ[0]. Compiler-feasibility review, "Numbers used below", plus this revision's arithmetic.

| Quantity | Value |
|---|---:|
| bound blocks | 65 |
| \|Q\| = 697 + 64 x 182 | 12,345 |
| \|E\| = 819 + 64 x 273 | 18,291 |
| bridges \|B\| | 64 |
| ancilla qubits | 18,355 |
| in units of n = 5,278 | 3.5 n |
| over the data qubits of all 65 bound blocks | 0.054 |
| new checks | 12,345 |

- The last ratio is not the paper's gamma. Its denominator is 64 unpacked port blocks; the paper packs its logical
  ancillas at the processor rate (CX:776). No gamma conclusion is drawn before experiment X1 and a port-packing
  pass (decision D13). The gamma sentences of revision 1 are withdrawn.
- A port part is small and is the same for every port: K of the port row has dimension 182 - 181 = 1, so one port
  qubit suffices on the port side of a bridge.

Table C. **Bridge rows, data side** (computed inline for this revision with the loader of
`notes/R3_lp24_stats.py`; bit masks, 2 s; not saved as a file, to be redone as part of X1). A bridge for product j
needs a set of data qubits with odd overlap with data row j and even overlap with the other rows of the set. The
weights below are from one elimination order and are not minimal.

| Set | rows with a private qubit (bridge weight 1) | other rows: bridge weight found, min / median / max |
|---|---:|---|
| Z, t = 8 | 5 of 8 | 2 / 6 / 7 |
| Z, t = 64 | 2 of 64 | 2 / 17 / 41 |
| Z, t = 256 | 2 of 256 | 2 / 65 / 142 |
| X, t = 8 | 1 of 8 | 2 / 4 / 6 |
| X, t = 64 | 2 of 64 | 2 / 18 / 42 |
| X, t = 256 | 2 of 256 | 2 / 51 / 145 |

- A bridge qubit's degree is its row weight plus 1 (the port qubit). At t = 64 that is up to about 43, not 1 and
  not several hundred. At t = 256 it is up to about 146.
- A data qubit lies in up to 42 of the 64 rows (Z, t = 64), so a new check can gain many bridge sites. The
  resulting new-check weights are not computed (X1).
- For the 13 unwanted classes at Z, t = 1,160, the naive logical checks have weight 613 to 1,417.

Not known: any set other than prefixes; the program's index ranges `(base + i) % 1480`; mixed sets; the `by` rows;
any distance.

**Revision 3 (X1): the tables of this section are not program windows, except at index 0.** The adder's sets
start anywhere in a block and are strided (stride 1 for 523 of the 1,228 parts at t = 64). There the header
rows are heavy and the windows hold unwanted classes. Whole steps at m = 1 and r = 24 (COMPUTED
`phase0/X1_systems.py`; exact at system level on all 8 steps checked):

| Step (register w) | t | Bound blocks | Products | Ancilla qubits | Syndrome bits per window |
|---|---:|---:|---:|---:|---:|
| InitG teleport Z | 8 | 36 | 32 | 13,833 (2.62 n) | 3,566,769 |
| InitG teleport Z | 64 | 260 | 256 | 75,252 (14.26 n) | 25,167,924 |
| InitG teleport X | 64 | 195 | 192 | 54,361 (10.30 n) | 18,826,417 |
| G s=1 teleport Z | 64 | 361 | 355 | 106,342 (20.15 n) | 34,981,078 |

Ports dominate the count at 273 qubits each. Rows of bridges and logical checks are 2 to 6 times the number
of products. A whole-block window (t = max) is not LDPC with any rows found.

### 2.7 Distance: not claimed (revision 4)

**Fixed statement.** No distance, code distance or fault distance, is claimed for any merged code of this
feature, and none is checked. The compiler verifies the ideal circuit. This holds for every artifact; there is
no `distance=` field, no `layers=` field, no `type2=` field and no `cycle` row in the grammar (section 3.1).

What revisions 2 and 3 wrote here (L's thickening rules and their premises, the `cited(NAME)` and `sampled(n)`
spellings, the phase 0 distance findings) is withdrawn from the design. The computations stay on record in
`phase0/X2.md` and are not used by any rule, figure or gap statement.

The report states the scope once (section 6): fault tolerance of the paper's parallel surgery is outside what
we verify.

## 3. The general compiler feature

### 3.1 `.qec` syntax, part 1: `part` and `system` blocks in `codes:`

A window of t two-body products binds t + 1 blocks, and the port side is the same for every port. The text is
therefore modular: a **part** is the ancilla system of one block; a **system** instantiates parts on slots and
adds the bridge rows. Current grammar: R3 section 2.2.

```
part-hdr   ::= "part " NAME " on " CODE " sites=" nat " ancilla=" nat " cokernel=" nat ":"
part-row   ::= "init |0> a[" lo "," hi ")"
             | "new " [ "-" ] [ letter "[" q "]" ] { " X[a." i "]" }
             | "deform " i " Z[a." k "]"
             | "gives[" g "] " [ "-" ] { letter "[" l "]" } " = " { "new[" i "]" } [ " base" { " " i } ]
             | "by " letter "[" l "] " { "a[" k "]" }
             | "read Z a[" lo "," hi ")"
system-hdr ::= "system " NAME " measures=" nat " bridges=" nat ":"
system-row ::= "slot " nat [ ".." nat ] " " PART
             | [ fam ] "product[" e "] " { s ".gives[" e "]" }
             | "bridge[" b "] " { s ".new[" i "]" }
             | [ fam ] "fix bridge[" e "] " letter "[" s "." l "]" " on bridge[" e "]" { " " s ".a[" k "]" }
fam        ::= "ALL " v " from " e " to " e " . "
letter     ::= "X" | "Y" | "Z"
```

Meaning of the rows.
- `new`: one new check, numbered from 0 in order. The data site comes first.
- `deform i Z[a.k]`: base check i of the part's code, times Z on ancilla qubit k. Base checks not named are kept.
- `gives[g] P = new[..] .. base ..`: the product of the named new checks, times the named kept base checks, is the
  logical string P with no ancilla support.
- `by R a[..]`: the frame row z_R of section 2.4. The part must hold one row for every declared logical row of
  its code that commutes with all `gives` and has f_R not zero. The checker enforces completeness.
- `slot 1..65 PortZ0`: slots 1 to 64 are instances of one part. A slot is bound to a block by the statement.
- `product[j]`: measured product j as a product of part outcomes. `ALL v from 0 to 64 . product[v] 0.gives[v] (v+1).gives[0]`
  is the family form.
- `bridge[b]`: bridge qubit b has an X site in each named new check. `fix bridge[b]`: the logical factor applied
  when the parity of the bridge readout and the named readout bits is 1.

Rules of the text.
- Every row is printed. **The readers expand nothing.** A family row (`ALL v from a to b . row`) is the one
  exception already in the grammar; `phase0/X7_text_size.md` proposes to allow it on part rows (decision N5).
- **Revision 4: fields removed.** `layers=`, `type2=`, `distance=`, the `cycle` rows and the `dist` production
  are dropped, not kept as inert syntax. Each of them costs something even when unused: a reader arm in two
  readers, a recomputation in A-S5, three mutants and two tests. Section 2.7 holds the fixed statement that
  no distance is claimed. `cokernel=` stays: A-S4 computes the rank anyway, and the value is the number of
  deterministic readout parities.
- Only `init |0>` and `read Z` are accepted. Revision 1 allowed `|+>` and `X` without a use.
- No pinned sentence: the blocks are parsed structurally (R3 section 6 item 7).
- No `#` comments. The blocks live in the header file of the stage folder, beside the code blocks.
  `prepare_qec --codes-from` carries them like code blocks.
- A `part` or `system` block in a `.qppm` `codes:` section is refused with a message. `parse_codes_block` is
  shared with the `.qppm` reader and takes a flag.
- Text cap: a stated cap on the bytes of part and system text per file (value set after experiment X3); the pass
  refuses above it. The LP24 code block alone is 11.5 MB today (R3).
  **Revision 3 (X3).** Measured: a data part is 0.6 to 8.5 MB of text at t = 64 (55 % of it `by` rows), a port
  part 0.2 to 0.36 MB, of which all but 15 KB is `by` rows for logicals the program never uses. The cap value is
  decision N5. The completeness rule should not force `by` rows for unused port logicals; how to state that
  soundly is open.

  **Revision 4 (X7).** One layer, all parts, exact: the light text of the 1,228 parts at t = 64 is 448 MB; the
  `by` rows add 1.49 MB per part (16 sampled), in all about 2.3 GB. The proposed cap is the order of the
  present stages: part and system text near the 12.3 MB of the installed `.qec`, helpers under the 347 MB of
  the installed `.sysprog` (decision N5). With the declared basis no cut and no t meets it. With an orbit
  basis and whole-orbit windows the rows are shift families and the 14 Z parts of the adder are 0.43 MB
  (`phase0/X7_text_size.md`).

Example 1 (`FormalRV/Examples/CompiledMaintenance/rounds_0.qec` code). Both Z logicals, which overlap on data
qubit 0, in one window with one ancilla qubit. No logical row is preserved, so there is no `by` row.

```
codes:
  FourTwoTwo [[4,2,2]]:
    stab    X[0]X[1]X[2]X[3]
    stab    Z[0]Z[1]Z[2]Z[3]
    logX[0] X[0]X[1]
    logX[1] X[0]X[2]
    logZ[0] Z[0]Z[2]
    logZ[1] Z[0]Z[1]
  part BothZ on FourTwoTwo sites=3 ancilla=1 cokernel=0:
    init |0> a[0,1)
    new Z[0] X[a.0]
    new Z[1] X[a.0]
    new Z[2] X[a.0]
    deform 0 Z[a.0]
    gives[0] Z[0] = new[0] new[2]
    gives[1] Z[1] = new[0] new[1]
    read Z a[0,1)
  system BothZ1 measures=2 bridges=0:
    slot 0 BothZ
    product[0] 0.gives[0]
    product[1] 0.gives[1]
```

Hand check: 5 qubits and 5 independent commuting rows (ZZZZ, XXXX.Z_a, three new rows), so k = 0 = 2 - 2.
new[0].new[2] = Z0Z2 = logZ[0]; new[0].new[1] = Z0Z1 = logZ[1]. The correctness review confirmed this example.

Example 2: only logZ[0]. One logical row is preserved and takes a frame bit.

```
  part OnlyZ0 on FourTwoTwo sites=2 ancilla=1 cokernel=0:
    init |0> a[0,1)
    new Z[0] X[a.0]
    new Z[2] X[a.0]
    deform 0 Z[a.0]
    gives[0] Z[0] = new[0] new[1]
    by X[1] a[0]
    read Z a[0,1)
```

Example 3: the shape of a ZZ window of 64 products on LP24 (rows elided; in the text they are explicit; the
figures are those of table B and are lower bounds, not computed systems).

```
  part DataZ_0_64 on LP24 sites=697 ancilla=819 cokernel=186:
    ...
  part PortZ0 on LP24 sites=182 ancilla=273 cokernel=92:
    ...
  system TeleZZ_0_64 measures=64 bridges=64:
    slot 0 DataZ_0_64
    slot 1..65 PortZ0
    ALL v from 0 to 64 . product[v] 0.gives[v] (v+1).gives[0]
    bridge[0] 0.new[12] 1.new[0]
    ...
    ALL v from 0 to 64 . fix bridge[v] Z[(v+1).0] on bridge[v]
```

### 3.2 `.qec` syntax, part 2: the statements

```
surgery ::= SYSTEM " " NAME " = surgery " target { " & " target }
            [ " & ALL " v " from " e " to " e " . " target ]
            " on " block { ", " block } [ ", ALL " v " from " e " to " e " . " block ]
            " with ancilla[" e "," e ")" " -> c[" e "," e ")"
            " commuting=" ("proved"|"required") " distinct=" ("proved"|"required")
block   ::= FAMILY "[" e "]"
extract ::= "extract surgery " NAME " rounds=" e " using ancilla[" e "," e ")" " -> syndrome[" e "," e ")"
split   ::= target { " & " target } " = split " NAME " -> c[" e "," e ")"
```

Example on the toy code:

```
program[LogicData: 1, c: 3, ancilla: 6] (FourTwoTwo[1] LogicData):
  alloc ancilla[0,1)
  BothZ1 W0 = surgery Z[LogicData[0][0]] & Z[LogicData[0][1]] on LogicData[0] with ancilla[0,1) -> c[0,2) commuting=proved distinct=proved
  extract surgery W0 rounds=2 using ancilla[1,6) -> syndrome[0,10)
  decode rounds=2 syndrome[0,10)
  decode rounds=2 c[0,2)
  Z[LogicData[0][0]] & Z[LogicData[0][1]] = split W0 -> c[2,3)
```

The LP24 shape:

```
  TeleZZ_0_64 W3 = surgery ALL v from 0 to 64 . Z[LogicData[0][v]] Z[LogicalAncilla[v][0]] on LogicData[0], ALL v from 0 to 64 . LogicalAncilla[v] with ancilla[40,18395) -> c[12,76) commuting=proved distinct=proved
```

- The statement states the measured set. `c[lo, lo+t)` holds one outcome record per product, in list order.
- **Logical indices in the targets are literal** (after folding). Block indices may be symbolic. Rule A-T1 then
  compares the target list with the system's `product` rows by labels and is decidable. Symbolic logical indices
  are handled by the options of section 3.7, not by weakening A-T1.
- `on` binds slots to blocks in order and has a family form, because a window binds t + 1 blocks.
- `extract surgery NAME` is a new spelling. Today `extract NAME[0][0]` means the parents' base rounds
  (`sysc_expand.ml:1123-1125`); one spelling with two meanings is avoided.
- `split ... -> c[..)` writes the ancilla readout band. The frame of section 2.4 is part of the meaning of the
  split: the `by` rows of each bound part and the `fix bridge` rows of the system, applied to the bound blocks.
  A later statement on a bound block therefore sees the declared frame; no separate `frame` statements are needed.
  R1 may also print them as today's `frame on <selectors> target` statements (R3 section 2.4) when a selector is a
  contiguous band.
- One surgery or merge is open at a time in a lexical block, as today. The set is the parallel object.

### 3.3 Sites to change

"Learns" = accepts and handles the new forms. "Refuses" = stops with a message that names the form.

| Site | File or files | Action |
|---|---|---|
| OCaml AST | `compiler/lib/syntax/qec_ast.ml` | learns: `surgery_part`, `surgery_system`, `file.parts`, `file.systems`, `SurgeryOp`, the new extract and split sites |
| codes reader | `syntax/qppm_parse.ml` (`parse_codes_block`, `:601-676`), `inputs/code.ml` | learns for `.qec`; refuses in `.qppm` |
| `.qec` reader | `qec_text_input.ml` (`:149-330`, `:387-432`) | learns |
| printer | `qec_print.ml` | learns; round-trip test |
| codes carrier | `compiler/bin/prepare_qec.ml` (`--codes-from`) | learns |
| admission | `qec_admission/`: `qec_families.ml`, `qec_operand_families.ml`, `qec_scalar_scope.ml`, `qec_surgery_completion.ml`, `qec_surgery_preparation.ml` | learn; new module for A-S*, A-T* |
| R1 passes | `qppm_to_qec/`: `local_plan.ml`, `rules1.ml`, `lower_passes.ml`, `qec_blocks.ml` | learn (the new pass lives here) |
| spacelike passes | `qppm_to_qec/spacelike.ml`, `spacelike_chain.ml` | refuse a window in the first phases |
| Lean export | `export/lean_export.ml:221-243` | refuses until the Lean phase, then learns |
| staged lowering | `qec_to_sys/sysc_expand.ml` (`:1961`, `:2026`, `:2200`; round helpers `:68-102`), `sysc_listing.ml` (`:241`, `:1696`), `sysc.ml` (`:835`, `:1007`), `sysc_syscall.ml:93`, `sysc_templates.ml` (`:145-148`) | learn |
| round-helper recognition | `syntax/sys_ast.ml` (`extraction_role`, `:649-655`; reserved formals `:1195-1202`) | learns the name `surgeryRound...` with the same `(dbase, abase, cbase)` shape |
| census and keys | L2 census (QS:1114-1121), K4-K6 keys (`sysc_keep.ml`) | learn (section 4) |
| maintenance passes | `reserve-maintenance`, `local-rounds`, phases | learn or refuse, after the study of section 3.6 |
| legacy R2 | `legacy_r2/rules2.ml`, `ssa_check.ml` | refuse |
| Lean AST | `FormalRV/QParamQEC/Syntax.lean` | learns in the Lean phase: `SurgeryPart`, `SurgerySystem`, defaulted `File.parts`, `File.systems`, `Stmt.surgery` |
| Lean reader and printer | `FormalRV/Compile/Artifact/ArtifactRead.lean`, `ArtifactSurface.lean` | refuse by name until the Lean phase, then learn. The reader has no arm for `mergebatch`, `* PROD` or `^` today (R3 section 2.7); `surgery` goes in without waiting for those. |
| Lean users of the CainXu `.qec` | none (revision 3, V2): 0 of the 1,214 modules of the CainXu lake target depend on `Syntax.lean`; the 34 modules that import the artifact reader read regression examples only | no action in phase 1 |
| older Lean dialect | `FormalRV/QParamQEC/File.lean` (`mergeBatchHR`) | not extended |

`mergebatch` and `canonical_batch` stay as they are (legacy R2 only).

**Revision 3 (V1, V2).**
- Round-helper shape: `(dbase, abase, cbase)` is not enough. A merged row has sites on system ancilla qubits
  that the helper receives, so the helper needs one more base. L1 takes its expected rows and their count
  from the declared code (`sysc_listing.ml:241`, `:294`); it must take them from the part.
- Lean reader: it returns `none` with no message, so "refuses by name" is not possible. No Lean file is
  edited in phase 1. The Lean reader cannot read the installed CainXu `.qec` today (58 gadget `requires` lines,
  no arm for them); phase 4 needs that arm first.
- OCaml sites: the library build does not stop on a missing match arm (`-warn-error -a`). Collect its warning 8
  lines; walk wildcard arms and the two executables built with `-w -a` by hand. Not run.
- `ftq_vm/paper_inputs.py` opens the `.qec` for its code headers and a hash; it parses no row.
- T6 must not add `part` blocks to `FormalRV/QEC/Codes/BB18.qec`; an audit script reads that file to its end.

### 3.4 Admission (P1) rules, with their algorithms

| Rule | Content |
|---|---|
| A-S1 | well-formed: sites in range; ancilla ranges tile `[0, ancilla)`; every named index exists; a `base` entry of a `gives` row is not named by a `deform` row |
| A-S2 | the merged rows commute pairwise |
| A-S3 | each `gives[g]`: the product of the named rows equals the declared string with no ancilla support; phase computed in Z_4; base-check signs included |
| A-S4 | exactness: the window measures the group generated by the products and the stabilizers in Q, and nothing else |
| A-S5 | `sites=`, `ancilla=` and `cokernel=` equal the recomputed values (revision 4: nothing else) |
| A-S6 | frame: every `by` row satisfies z . d(q) = f_R(q) for every q; the `by` rows are complete; every `fix bridge` factor lies in K and is separated by its own bridge only |
| A-T1 | statement product j equals `product[j]` of the system under the `on` binding, by labels; every factor's family is of the slot's code |
| A-T2 | the products commute (`commuting=proved` by R1 from the labels, or `required` as a printed obligation) |
| A-T3 | band widths: ancilla = the system's count; outcomes = `measures`; `using` = merged rows; syndrome = r x merged rows; split band = ancilla count |
| A-T4 | region order: surgery, `extract surgery`, both decodes, split; equal rounds; records single-assignment |
| A-T5 | no other statement touches a bound block inside the region |
| A-T6 | the blocks of the `on` list are pairwise distinct: `distinct=proved` by R1 with the facts `members_injective` uses (QS:537), or `required` as a printed obligation. If two operands of a layer can fall in one block at one valuation and in two at another, the pass refuses the window (F43, QS:1507, is the precedent for a silent failure here). |

Algorithms and memory. The direct sum of 65 blocks has about 343,000 data qubits and 248,000 base rows; bit rows
of that width would need about 10 GB. No rule works on the direct sum.

| Rule | Algorithm | Memory |
|---|---|---|
| A-S2 | per-qubit incidence index: for each qubit, the rows on it with their letters; a pair of rows is tested only where they share a qubit | linear in the total row weight |
| A-S3 | one sparse product per `gives` row | row weight |
| A-S4, per part | elimination on the part's Q only, against the base checks that meet Q: the kernel K, the stabilizers in Q, the span of the `gives` rows | \|Q\| x \|E\| bits per part |
| A-S4, system | base checks are per block, so K of the system is the direct sum of the parts' K. What remains is a small GF(2) problem on logical classes: the classes of every slot, the products, and each bridge row evaluated on the classes | (sum of class counts) squared |
| A-S6 | one sparse row check per `by` row | row weight |

A part shared by many slots is checked once. The checker refuses when a stated memory bound in |Q| and |E| is
exceeded. Experiment X1 runs these algorithms on a two-body window.

**Revision 3.** Measured (X1): A-S4 takes at most 1.7 s per part and 1.9 s per step at t <= 64 (up to 361 bound
blocks) and 22.8 s at 4,174 bound blocks; the process peak is 730 MB, of which 358 MB is the joined `.qec`
text. A-S6 is replaced by rule 4 of the corrected frame rule (section 2.4), one check per `by` row.

**Revision 4.**
- A-S5 is reduced to the three printed sizes. There is no weight rule: no row weight or degree is refused.
- No existing checker needs a weight bound for another reason. A-S2, A-S3 and A-S6 are linear in the row
  weight. A-S4 keeps its stated memory bound in |Q| and |E|; that bounds the checker's memory, not the rows.
  The OCaml VM times a parity over more than 4,096 rows by its hull, which is a charge and not a refusal.
  Whether the round templates of P2 (`colour-rounds`, `layered-rounds`) have a degree limit is not known
  without a compiler run; it is the first check of phase 2.
- If family rows are adopted (decision N5), admission gets one more rule: the declared shift maps the checks
  and the declared logical rows of the code to themselves. A-S2 to A-S6 are then checked on the seed rows.

### 3.5 Lowering to `.sysprog`

| `.qec` | `.sysprog` |
|---|---|
| `alloc`, `init` | `request_ancilla count=a` |
| `extract surgery W rounds=r` | per round: one call of `surgeryRound<PART>(dbase, abase, cbase)` per slot, plus the bridge gates of `surgeryBridge<SYSTEM>`. The part helper is generated from the part's rows and the code's kept checks: one check qubit per row, one two-qubit gate per site, `measure` into the syndrome band. Identical slots share one helper. |
| `decode rounds=r syndrome[..)` | `decode_syndrome` on the merged band, charged by bit count |
| outcome records | record parities over the last round's bits named by the `gives` rows |
| `split` | `measure basis=Z` on every ancilla qubit into the split band; a decode of that band for its detectors; record parities and `pauli_frame_update` for the `by` and `fix bridge` rows; `release_ancilla` |

- **No new `.sysprog` operation is proposed.** Whether the VMs or the `.sysspec` must change is open (section
  3.6). Revision 1 claimed "no VM change"; that is withdrawn.
- **Helper sizes (MODEL).** The installed `surfaceRound` is 51,600 lines, 3.27 MB, with 22 CNOT layers
  (compiler-feasibility review). A part helper lists the block's 3,822 checks plus the part's rows, so it is of
  that size. A ZZ window of 64 products needs two part helpers (data, port) and one bridge helper. A monolithic
  helper for 65 blocks would be about 3.4 M lines and 210 MB; it is not emitted.
- **Bridge gates sit inside a round.** A new check with a bridge site has one gate on the bridge qubit, between
  the preparation and the measurement of its check qubit. The round is therefore emitted as open (prepare and
  part gates), bridge gates, close (measure). The gate order must satisfy L1's acyclicity condition
  (QS:1107-1109) for rows with mixed letters: a new check and a deformed check meet on two qubits. The order is
  not constructed here; it is phase 0 item V1 and a mid-scale test.
- **Outcome parities.** `ParityRecord` takes contiguous bands and a 0/1 mask (`sys_ast.ml:363-368`). A `gives`
  row is an arbitrary subset. Two forms are possible: a chain of one-bit parities (t x row weight lines: about
  45,000 for Z t = 64 on one block, about 780,000 for t = 1,160), or a masked parity with the mask as a table.
  Whether both VMs accept a table mask in this position is not known (phase 0 item V0). The line count is
  charged in the cost model.
- **Printed contracts.** Each generated helper gets its own printed contract (owner rule 2026-10-05): qubits,
  measured bits, round span.
- **Routing.** Default: every gate that touches a system ancilla is routed. The owner decision of 2026-10-04
  exempts a patch's own rounds and names lattice surgery as the routed case. The cheaper reading (a merged window
  is one patch; only bridge gates routed) is decision D6; both costs are to be reported. The OCaml VM does not
  check routes.
- **t = 1.** A single literal PPM could be lowered as a window with LDPC rows instead of today's serial ladder.
  That would change every merge of GE2021 and Gidney2025 when the option is on. Default: windows are emitted for
  t >= 2 only; t = 1 is a separate option value (decision D15).
- **S1 phase 2 is not a special case.** The masked block-product ladder measures one product whose members are
  chosen by run-time table bits (`plan_2026_10_05/S1_fanout_shared_blocks.md:147-161`); no static system exists
  for it.
- **Composition.** `fan-ladders` and `cat-checks` lower `merge` and do not apply inside a window. A `surgery`
  list may not contain a `* PROD` factor in the first phases. A system on a code with `phase` rows is refused.

**Revision 3 (V1, V0): corrections to this section.**
- Round form. "Open, bridge gates, close" is replaced by form B'. `surgeryRound<PART>` per slot is closed:
  kept rows, deformed rows, the new checks without a bridge site. `surgeryBridge<SYSTEM>`
  runs once per round and measures the new checks that have a bridge site as whole checks. Slot helpers share
  no cell and may run in parallel; the bridge helper is serial against all of them. No L1 rule over several
  calls is needed. This rests on K6/C6 never overlapping two calls that share a cell (the staged compiler
  owner's statement; the code was not read).
- Gate order. Any fixed rank order of the checks in which no gate precedes a lower-ranked gate of another
  Pauli class on the same qubit is acyclic for L1's relation (COMPUTED on a Python copy of
  `sysc_listing.ml:262-293`, toy code and six BB18 windows). Round length is MODEL only: 13 two-qubit layers
  per slot against 12 for the base round on BB18, plus 5 to 6 for the bridge helper, on an ideal parallel
  machine. Whether `colour-rounds` and `layered-rounds` accept a mixed-letter part needs a compiler run.
- Helper sizes. The LP24 component helper with route lines is 4.33 MB. A full helper per data part is 5.3 to
  15.3 MB (MODEL), so 1,228 parts are 6.5 to 18.8 GB.
- Outcome parities. The OCaml VM accepts a table mask in a parity position (by reading; the installed GE2021
  listing holds 4). Use the masked form, not the chain. A parity over more than 4,096 rows is timed by its hull.
- A merged-round helper is an ordinary gadget with a printed contract. It cannot be a maintenance `round_body`.
- A route rule for the OCaml VM is a prototype; it would not exempt a merged-round helper of an LP code.

### 3.6 Maintenance and the VMs: open

Facts (compiler-feasibility review, finding 3).
- All three papers compile with `"maintenance": "background"` (`scripts/regenerate_paper_listings.py:50`, `:60`,
  `:67`).
- In that mode the VM charges every block its base contract every round (`ftq_vm/ocaml/resource_vm.ml:2775-2784`).
  The decoder-window rule is tied to that contract (`:2955-2975`).
- No listing form suspends the background maintenance of a block.
- Physically, a base check in E anticommutes with the new checks, so a base round inside a window is not harmless.

Consequences.
- If nothing changes, a window is charged the base rounds of the bound blocks and the merged rounds: a double
  charge. It is a sound upper bound on resources, but the listing then describes base rounds that must not run.
- The alternative is a way to mark a block as served by the merged round for the window. That is a VM and
  `.sysspec` change and needs the owner.

Phase 0 item V0: read and write down how each VM (OCaml and Python) treats a maintained block while a listing
operates on it, in `background`, `explicit` and `reserve-maintenance` modes; whether helpers are recognised by
name in the VMs; whether a masked parity over a table is accepted. Decision D4 follows it.

The merged syndrome band is decoded under the machine's `decoders` and `decoder_window_rounds` model, which was
built for the base code. It is charged by bit count only. That a decoder for the merged code exists at that cost
is not verified.

**Revision 3 (V0): answered.** Details and code sites are in `phase0/V0.md`.
- Background mode, OCaml VM: a maintained block is a constant reservation with no duration and no lock on its
  qubits. No base round is listed. A merged round is charged as listed operations on top of the reservation.
  The "base rounds that must not run" of the paragraph above are an unused reservation, not listed rounds.
- Over-counted: qubits, service peaks, decoder buffers, `block_rounds`. Not over-counted: the VM-charged
  runtime. For one ZZ window of 64 products: 248,430 qubits, x1.399 on the bound blocks (MODEL). Installed
  extractions are already charged this way.
- Explicit and none modes: no contract and no charge. The VM does not check that a block gets rounds, so the
  compiler must cover the bound blocks under any D4 option.
- `reserve-maintenance` packs against the capacity minus the reservation, so on a finite machine a window may
  be stretched. On MACH nothing binds.
- D4 options: A, accept (no VM change); B1, two new `.sysprog` statements that lift the reservation; B2, a
  contract field; B3, explicit mode for the lane. B1 and B2 are 8 to 15 working days plus the VM gate (estimate
  by reading). Recommendation A with three conditions (decision N1).

### 3.7 The R1 pass that emits it (optional, off by default)

`prepare_qec --opt surgery-windows[=t]`, general, in three parts.

| Part | What it does | How it is checked |
|---|---|---|
| W1 window formation in straight-line code | groups consecutive PPMs of one gadget body that commute, are letter-consistent after step 1 of 2.3, and whose records are not read in between | R1 output is certified by Lean translation validation (`validateBody`, `docs/design/QPPM_TO_QEC_PASSES.md:444-446`). The validator learns `Stmt.surgery` with the meaning "the listed PPMs in list order", which is justified by A-T2. Until the Lean phase this validation is waived for windows and listed under "not verified". |
| W2 loop fission and inlining | a `for` over calls whose trips act on distinct logicals is cut into layers; each layer becomes one window | The nine merges of a Toffoli sit inside `cuccaroMAJ`, so a layer crosses a callee body. W2 is therefore an explicit `.qppm`-level inlining and fission pass with its own validator and mutants. It does not read a callee's body from the caller; it replaces the call by the body first. This needs approval against the encapsulation rule (decision D12). |
| G system generation | calls the generator for each distinct set, deduplicates parts and systems, prints the blocks | not trusted: A-S1 to A-S6 and the certificate of section 4 check its output |

Symbolic logical indices. 316 CainXu merges address a logical as `(base + i) % 1480` (QS:1529). A part has
literal rows. The port part is literal already (logical 0 of a fresh block) and is shared.

| Option | Meaning | Cost and risk |
|---|---|---|
| O1 literal only | the pass fires where every logical index of the window folds to a literal | fires nowhere in CainXu as written. Phases 1 to 4 then end with toy, mid-scale and one hand-picked LP24 instance, and no program figure moves from MODEL before phase 5. |
| O2 specialise the hot gadgets | a pass makes the adder's indices literal at the paper point; data parts are deduplicated | with monolithic systems this was infeasible (about 210 MB of listing per window). With modular parts the cost is one data part and one helper of about 3.3 MB per distinct data set. The count of distinct sets is not known (X1). It runs against the no-unrolling direction of the symbolic VM. |
| O3 shift-covariant parts | one part serves all translates of a set under a declared code automorphism | needs an LP24 basis aligned with the shift. A new basis invalidates what reads the header rows: the 1,480-arm ladders, the installed listing, the Lean basis import. |
| O4 run-time systems | rows built by a classical job | not a static listing; rejected. It is what CX:448 leaves uncharged. |
| O5 dispatch over a few systems | the statement names a system family indexed by the block-relative index; the lowering selects by `case`, as `logicalLadder<K>` does today (`sysc_expand.ml:371-376`) | feasible only if the number of distinct data parts is small. X1 counts them. |

For each option X1 and X3 report the header bytes, the listing bytes and the number of helpers. Recommendation:
O1 through the first LP24 instance; choose among O2, O3 and O5 after X1.

**Revision 3 (X1, X3): no option beyond O1 is feasible as measured.**

| Option | t | Distinct data parts | Part text | Helpers |
|---|---:|---:|---:|---:|
| O2 = O5 | 8 | 7,988 | 21.4 to 25.7 GB | 41 to 76 GB |
| O2 = O5 | 64 | 1,228 | 3.8 to 4.6 GB | 6.5 to 18.8 GB |
| O3 (needs a shift-covariant basis; none known) | 64 | 167 | 0.5 GB | 0.9 to 2.6 GB |

Part counts are COMPUTED (`phase0/X1_windows.py`); bytes are MODEL (count x sample mean, one significant
figure). The installed `.sysprog` stage is 347 MB. A fixed index grid needs 812 parts at t = 64 at 1.9 times
the steps. Candidates for phase 0b: fewer parts, shorter `by` text, helpers that list only the changed rows,
a delta_ij basis. Until one of them is shown, this feature yields toy, mid-scale and single LP24 instances
and no program figure (decision N5).

**Revision 4 (X7): a sixth option, and the recommendation.** Measured in `phase0/X7_text_size.md` (counts
COMPUTED, bytes MODEL; one layer).

| Option | Data parts | Part text | Helpers | Program gain kept |
|---|---:|---:|---:|---:|
| O2 = O5, program-order windows, t = 64 | 1,228 | 2.3 GB | 3.2 to 6.8 GB | 1.00 |
| O2 = O5 on a residue grid, t = 64 | 319 to 352 | 0.6 GB | 0.8 to 1.9 GB | 1.00 |
| O2 = O5 at t = 1 | 2,960 | 3.7 GB | 3.8 to 14.0 GB | 0.75 |
| O6 orbit basis, whole-orbit windows, rows as shift families | at most 62; 14 Z + 10 X in the installed program | Z side 0.43 MB | Z side 0.4 MB as families, 34 to 79 MB literal | 0.76 to 0.79 with the rest serial |

- O3 as written (a translation of the index) is not available: the translation is not a symmetry of the
  declared rows. O6 is its sound form.
- What O6 rests on (COMPUTED): the shift q -> 91 (q // 91) + (q % 91 + 1) % 91 maps all 3,822 checks to
  checks; the logical classes hold a free module of rank 16 over GF(2)[Z_91], so 1,456 logical qubits lie in
  16 orbits of length 91 and 24 are fixed by the shift; 16 Z seeds of weight 128 to 682 were found among the
  declared rows.
- What O6 needs: a new declared basis logZ[16 s + o] = sigma^s(seed_o) with its dual X rows (not built); a
  layout in which every register tail and every carry-tree level starts at index 0 of its own blocks, with
  unused logicals measured alone as padding; family rows on part rows; fix-up windows with static membership.
- With the program as it is, whole-orbit windows hold 40 to 44 % of the adder's products (48 to 49 % with
  padding); by the shapes of the index sets a suitable layout would reach 92 % (MODEL).
- Recommendation: O1 through phase 3 as before; a second small study of O6 before any decision to adopt the
  basis (decision N5).

## 4. Verification

The generator is outside the trusted base.

**C2 for a window is a certificate, not a simulation.** Today's C2 simulates only the merge loop on the keys a
fragment touches (`sysc_templates.ml:65-76`, `:367-371`); it registers keys quadratically (`:67-70`), compares
against one observable (`:114-124`) and handles at most 5 symbolic blocks (`:341`). The review's estimate is about
an hour for a single-block t = 64 system after a rewrite, and about 10^16 word operations for the real window.

The certificate has three parts.
1. The row identities A-S2 to A-S6, computed from the printed rows.
2. L1's per-check rule: each check qubit of a helper measures exactly one printed row and writes that row's bit
   (QS:1104-1109).
3. The lemma of section 2.2, proved once: measuring a commuting row set with the ancilla in |0>, then the declared
   readout and frame, equals the projective measurement of the group computed by A-S4, with the frame of A-S6.
   Repeated ideal rounds return the same outcomes, since the rows commute.

This has the structure of today's "simulate at representative 0, other representatives by the template lemma"
(QS:171-180). At LP24 scale only the row computation exists; it is one computation of "exactly S", not two.
Full simulation is kept where it is feasible: the toy and mid-scale tiers, for 1 to 2 rounds, after a rewrite of
`simulate` and `against` (hash-indexed keys, several observables). The report says which instances were simulated.

| Check | What it establishes for a window |
|---|---|
| P1 A-S*, A-T* | section 3.4 |
| C2 | the certificate above; simulation on the toy and mid-scale tiers |
| L1 | each helper check is one printed row; the gate order is acyclic |
| L2 | census: a new entry `rounds:surgery:<SYSTEM>` (r per window), merged syndrome bits, outcome records, readout bits, frame parities. `rounds:data` and `rounds:port` of the bound blocks during a window follow decision D4. |
| L3 | every decoded band is written bit for bit before its decode; every merged syndrome bit and readout bit is decoded; every bit of a `gives`, `by` or `fix` parity is followed |
| C4, C5 | requests before use and releases; bands injective and inside the declared totals |
| C6 | the footprint of a window is every bound block plus the system. With many bound blocks and symbolic block indices the cross-trip separation is the prover's job; unresolved pairs are listed as `C6 trips unverified` (F36, QS:1514). The count for the first LP24 instance is reported; a non-zero count is not hidden. |
| K4-K6 | the canonical key of a `surgeryRound<PART>` call is the part name, the three bases and the round index |
| VMs | charge listed operations by their existing rules. On MACH the limits do not bind (section 0). Unchanged VM code is a hypothesis: a generated helper of this size has never been replayed, a full CainXu replay takes about 30 GB, and a VM soundness defect is open (commit 77df9441). |
| Lean | from the Lean phase: the reader parses the forms, the round trip holds, the well-formedness predicate is decided on the toy instances, `validateBody` covers W1 |

Mutants. Each names the one check that must refuse it; where two checks could catch it, the other is disabled
for the run. All are run on the toy tier; those marked M also on the mid-scale tier.

| # | Mutant | Refused by |
|---:|---|---|
| 1 | a `new` row with one ancilla site removed | A-S2 |
| 2 | a `new` row with its data letter changed (M) | A-S2 |
| 3 | a `gives` row naming a wrong new check (M) | A-S3 |
| 4 | (removed in revision 4: there is one layer) | - |
| 5 | a `-` sign dropped on a `gives` or `new` row; a Y row with the wrong phase | A-S3 |
| 6 | a `base` entry of a `gives` row that is a deformed check | A-S1 |
| 7 | a bridge row removed from a two-body system (M) | A-S4 |
| 8 | a system that measures one logical more than declared (M) | A-S4 |
| 9 | a missing `deform` row | A-S2 |
| 10 | a `by` row with a wrong ancilla bit, or removed (M) | A-S6 |
| 11 | a `fix bridge` row with the wrong factor or the wrong slot | A-S6 |
| 12 | `sites=`, `ancilla=` or `cokernel=` off by one | A-S5 |
| 13 | (removed in revision 4: no distance field) | - |
| 14 | a statement product that differs from `product[j]`; a wrong `on` binding | A-T1 |
| 15 | a non-commuting set | A-T2 |
| 16 | a band one qubit or one bit too narrow; rounds that differ between extract and decode | A-T3, A-T4 |
| 17 | a missing split; a second window on a bound block before the split | A-T4, A-T5 |
| 18 | a block repeated in the `on` list | A-T6 |
| 19 | listing: one gate of a helper dropped; a helper called with two `dbase` arguments swapped | L1 |
| 20 | listing: the gates of a new check and a deformed check on their two shared qubits reordered | L1 (acyclicity) |
| 21 | listing: one syndrome bit undecoded; one bit of an outcome parity dropped | L3 |
| 22 | listing: a release before the readout | C4 |
| 23 | preparation of an ancilla qubit in the wrong basis | simulation (toy and mid-scale); at LP24 scale the reader refuses any other spelling |

**Not verified, and how the report must say it.**
- The fault distance of any merged code. Not by A-S*, the certificate or the VMs.
- The decoder for a merged code; what it does with the readout detectors; that its cost is the charged bit count.
- That r = d rounds suffice for this merged code. H:911 is the only source.
- Circuit-level fault tolerance of the generated round (one bare check qubit per row; hook errors).
- The lemma of section 2.2, until it is proved (decision D11).
- The W1 translation validation, until the Lean phase.
- Wording: "exact ideal semantics checked per instance by row identities and one lemma; every qubit, gate and
  syndrome bit listed and charged; fault distance of the merged code unclaimed". A figure from such a listing is
  never called fault tolerant, and never VM-VALIDATED before both VMs accept it on a finite machine.

**Revision 3 (V1).** Mutants added under A-S6: a `by` selector with one bit dropped; a `by` row for a product
removed. Mutant 11 is restated for the product `by` row. The lemma of section 2.2 passed every branch of the
15 instances of `phase0/v1_frame_tests.py`; it remains unproved in general.

**Revision 4: what is verified, and the scope note.** The list "Not verified" above is replaced by this.

Obligations, all for the ideal circuit.

| # | Obligation | Check |
|---|---|---|
| 1 | The window measures exactly the declared commuting set, with the stabilizers supported in Q, and nothing else | A-S2, A-S3, A-S4; lemma steps 1 to 3 |
| 2 | The data returns to the code space: after the split every base check of every bound block is definite, with reference = reference at entry xor readout, and every ancilla qubit is read and released | lemma step 4; A-S6 completeness; C4 |
| 3 | One outcome record per product: single-assignment, in list order, every bit of its parity followed | A-T1, A-T3, A-T4; L3 |
| 4 | The corrected frame rule of section 2.4 | A-S6 on the full boundary; completeness on labels; the frame mutants |
| 5 | Allocation, capacity, trips | C4, C5, C6; A-T5, A-T6 |
| 6 | Work census: every round, gate, site, syndrome bit, readout bit and parity is listed; each helper check measures one printed row in an acyclic order | L2, L1 |
| 7 | Both VMs' charges, on a machine file with finite, stated limits | the VMs; decisions N1 and N8 |
| 8 | The lemma of section 2.2 proved once; the window-forming pass validated | decision D11; the Lean phase |

Scope note. Fault tolerance of the window is outside what we verify: the distance of the merged code, its
decoder, whether r rounds suffice, and circuit-level faults of the generated round. The merged syndrome band
is still listed and its decode is still charged by bit count, because the machine model charges every decode;
that charge is a resource figure and not a claim about a decoder.

Wording for the report: "exact ideal semantics checked per instance by row identities and one lemma; every
qubit, gate and syndrome bit listed and charged; fault tolerance outside the scope". A figure is never called
VM-VALIDATED before both VMs accept the listing on a finite machine.

## 5. Cost model and the compiled-evidence plan

All MODEL. Q, E, B as in section 2.2 for the whole window; R_b the base rows of the bound blocks; r the rounds.
One layer (revision 4).

| Quantity | Formula or source |
|---|---|
| system ancilla qubits | a = \|E\| + \|B\| |
| merged rows added | \|Q\| new checks (the \|E\| deformed checks replace base checks) |
| check qubits per round | \|R_b\| + added rows, with both bases measured in one round |
| syndrome bits per window | r x (\|R_b\| + added rows) + a (table in section 0) |
| outcome parity lines | sum of the `gives` row weights over the products |
| frame record reads | sum of the `by` row weights + \|E\| reference bits + the bridge selectors |
| round time | **read from the compiled helper.** Revision 1's formula (largest degree x gate time, 11 layers against 10) is withdrawn: the installed base round has 22 CNOT layers and the scheduler keeps program order (P6); `colour-rounds` exists (QS:353) and was not found in the CainXu option list. |
| round time, lower bound | the base round, 0.951 ms: 24 rounds are at least 22.8 ms |
| round time with bridges | a bridge qubit of degree w needs at least w gate layers. At 20 us per layer, w = 43 (t = 64, table C) adds up to 0.86 ms; w = 146 (t = 256) adds up to 2.9 ms. Whether heavy bridges are split by a tree on the bridge (charged) is an X1 output. |
| round time, upper bound | not computed; it needs the gate order of item V1 |
| window time | preparation + r x round + split + decode and reaction on a finite machine |
| magic states | a Toffoli step at t = 64 consumes 87 CCZ states at once (R4 section 2.1). MACH supplies them in 1 us. The paper charges 8 x 15 x n_batch cycles per batch (CX:763). **Every runtime figure below assumes free CCZ supply**; that flatters both us and the paper. |
| routing | charged for every gate on a system ancilla by default (section 3.5) |

R4's tau (0.036 to 0.144 s) is the time of a fan-ladder merge. It is not the cost of a merged round. Revision 1's
"23 to 25 ms, at the low end of R4's range" compared unlike things and is withdrawn.

**Runtime effect at RSA-2048 (MODEL; base M3 is COMPILED (unaccepted); S2 and S1 phase 2 are unbuilt).**

R4's adder model charges a Toffoli step 3 tau. At t = 1 it gives 3,771 to 15,084 s against the compiled 28,319 s
(M3 breakdown line 32): it is 1.9 to 7.5 times low with no parallel surgery at all, because a compiled Toffoli is
15 measurements and the model keeps 3 layers. Its gain therefore mixes three factors: cross-block scheduling that
the compiler does not emit today, fewer charged operations per Toffoli, and same-block windows. R4's table (4.3)
is kept in the note as an uncalibrated envelope and is not quoted here.

Calibrated figures (this revision's arithmetic): the adder is scaled so that t = 1 reproduces 28,319 s; the
lookup keeps the S1 phase 2 value without R4's tree gain; the unlookup uses R4's compiled-derived units. A second
calibration (the audit-honesty review: the compiled 1.2485 s per Toffoli step) gives the upper adder values.

| State | lookup (s) | adder (s) | unlookup (s) | program (days) | against the row above, at fixed S1 value |
|---|---:|---:|---:|---:|---|
| M3 + S2 + S1 phase 2, no windows | 3,591-5,127 | 28,319 | 3,740 | 213-222 k | - |
| with windows, t = 8 | 3,591-5,127 | 3,580-4,900 | 676 | 50-66 k | x3.3 to x4.3 |
| with windows, t = 64 | 3,591-5,127 | 490-670 | 449 | 30-40 k | x5.5 to x7.0 |

Conditions of these figures, all unverified: a window takes no longer than today's serial Toffoli step; layers
with more members than t cut without idle rounds; free CCZ supply; no reaction between teleport and fix-ups; the
extra windows of mixed layers not counted; MACH limits not binding. The two calibrations disagree by up to 37 %;
experiment X6 replaces both by a model that reproduces the compiled figure at t = 1 and states the three factors.

Other readings that survive: without S2, windows are capped at x32 by the 2,048 serial fix-up passes (R4); what
remains after windows is serial (the unary lookup tree and the fixed 3,630 d).

**Qubits.** Convention: the paper counts data qubits plus one basis of check qubits (CX:213, :774). Both are
given: paper convention, then data plus both check bases.

| Item | data only | paper convention | both bases |
|---|---:|---:|---:|
| one LP24 block | 5,278 | 7,189 | 9,100 |
| the 6 logical-ancilla blocks of one Toffoli | 31,668 | 43,134 | 54,600 |
| 87 Toffolis in one step (t = 64) | 2.76 M | 3.75 M | 4.75 M |
| system ancilla, ZZ window of 64 products, lower bound (prefix set) | 18,355 | + 12,345 check qubits = 30,700 | 30,700 |
| system ancilla, real step InitG teleport Z at t = 64, 256 products (COMPUTED `phase0/X1_systems.py`) | 75,252 | + 51,808 check qubits = 127,060 | 127,060 |
| the paper's operation zone at P = 1,160, gamma = 2 (CX:778-780) | - | 46,400 | - |

- The dominant term in our program is the unpacked logical ancillas, not the system. The paper assumes packed
  ancillas at the processor rate (CX:776). A port-packing pass is a precondition for any qubit comparison and is
  not part of this feature (decision D13).
- Bridges are charged here; the paper excludes them (CX:448).

**Compiled-evidence plan.** A number moves from MODEL only through, in order: the toy listings accepted by all
checkers and both VMs; the mid-scale tier; one LP24 two-body window (t = 2, 8, then 64) with its listing and VM
report on a finite machine; the hot gadget compiled once with the pass on. By the owner rule of 2026-10-05,
GE2021 and Gidney2025 are "unchanged" only after their own compiles with the pass off show byte identity. Those
compiles, the CainXu compile (about 8 h and 11 GB) and the VM replays (about 30 GB each, one at a time) are in the
effort table.

**Revision 3 (X6): the runtime figures of this section are replaced.** All MODEL; `phase0/X6.md`.
- The compiled adder at t = 1 is reproduced to 0 ns by `N_slot x U_T + 8,339 x U_CX + 4,170,000 ns` in the Full,
  M2b and M3 listings (COMPUTED `phase0/X6_runtime_model.py`).
- The gain of windows on the adder is a product of three factors. At t = 64: parallelism x39.0, operations
  charged x2.45 to x3.71, round time x2.49 to x4.60. Only the first needs windows.
- Program gain on M3 + S2 + S1 phase 2: x3.79 to x4.38 (t = 8), x3.94 to x4.53 (t = 64), x3.94 to x4.55
  (t = 256), against a ceiling of x3.98 to x4.56. With R4's uncalibrated fix-up-grid unit: x5.46 to x6.96,
  x5.98 to x7.70, x6.02 to x7.78. On M3 as compiled: x1.02. On M3 + S2: x1.33 to x1.34.
- These assume a merged round whose gates all run in parallel layers. With the port side as serial as in M3
  (112.9 ms per window): x3.30 to x3.84 at t = 8 and x3.86 to x4.45 at t = 64. The first target is t = 64.
- A port-side fan ladder with no window gives x2.10 on the M3 adder and x1.65 to x1.69 on the program
  (decision N11).
- Not modelled: the `by` rows, the outcome parities, routing inside a window, the CCZ supply for 87
  simultaneous Toffolis, the decode of a merged band, any finite machine.

**Revision 4: one layer, and weights as a cost.**
- Sizes are those of the real steps of section 2.6 and of the summary table: at t = 64, 54,096 to 106,342
  ancilla qubits and 18.8 M to 35.0 M syndrome bits per window at r = 24 (COMPUTED `phase0/X1_systems.py`);
  12.6 M to 23.4 M at r = 16 (MODEL).
- A qubit of degree w is in w gates per round, so a round has at least w gate layers. Window time with the
  model of `phase0/X6.md` (reset, 24 rounds of 22 + b layers, readout, decode, frame), MODEL:

| Rows | Largest degree b | Round | Window |
|---|---:|---:|---:|
| as deep as the base round | 0 | 0.951 ms | 24.3 ms |
| single-qubit rows, t = 64 (21 of 25 sampled parts) | 48 | 1.911 ms | 47.4 ms |
| one bridge per product, unsearched, t = 64 | 114 | 3.231 ms | 79.0 ms |
| unsearched logical checks (the 4 other parts) | 1,217 | 25.3 ms | 0.61 s |
| whole-block window, unsearched | 1,317 | 27.3 ms | 0.66 s |

- For comparison, one two-body product in series costs 0.138 s in M3 (one Toffoli slot over its 9 merges). A
  heavy window of t products is slower than a light one and faster than t products in series for t >= 5.
- The runtime figures of revision 3 stand. With whole-orbit windows and the other products serial (decision
  N5) the program gain is x3.00 to x3.56 instead of x3.94 to x4.53 (MODEL, `phase0/X7_text_size.md`).

## 6. Gap statement template for the report (revision 4)

> **A1, parallel same-block surgery.**
> *Scope.* We verify the ideal circuit: the listed operations measure the declared products, return the data
> to the code space, and are all charged. Fault tolerance of the paper's parallel surgery (the distance of a
> merged code, its decoder, whether the rounds suffice, circuit-level faults) is outside what we verify and is
> not audited here.
> (a) *Asserted by the paper.* Each layer of parallel two-body PPMs runs in one surgery window of 2d/3 rounds
> with an ancilla of gamma x (6P/r), gamma = 1-3 (CX:766, :778), for unnamed d = 20 codes, not for LP24
> (CX:758, :774).
> (b) *What an explicit construction costs.* Support hypergraph of H:935-938 for same-type sets; our own lemma
> for products with one letter per block, checked per instance; one layer; r = 24 rounds, the declared
> distance of LP24, by the rule used for every extraction. Measured on LP24: `<a>` ancilla qubits, `<rows>`
> rows per round, `<layers>` gate layers per round, `<bits>` syndrome bits per window (`<bits16>` at
> r = 2d/3), `<windows>` windows per addition, `<tau_w>` per window, `<f>` frame record reads, on machine
> `<file>`.
> (c) *Gaps.* (1) The paper gives no construction for a parallel layer (CX:755) and says none is known for an
> arbitrary set "for any code with a guaranteed low overhead" (CX:439). (2) The figure "1-2x the code size"
> is attributed to `zhang2025time` at CX:753 and is not in that paper (plotted costs 4.3 n to 4.9 n for 30 to
> 50 operators); it matches H:743-747. (3) 2d/3 rounds for a parallel layer: no reference read states it;
> five state d or Theta(d); the paper's own support is one single-operator gadget (CX:452, :489). We use
> r = d = 24 and give 2d/3 as a sensitivity point. (4) gamma for layers with ZX products: no reference read
> gives a one-step construction at ancilla O(n); we split such layers by letter, `<k>` windows where the paper
> counts one. (5) Not charged by the paper: bridges (CX:448), `<b>` qubits here; the decode and reaction
> between teleport and fix-ups, `<t_r>`; the classical frame after each window, `<f>` record reads; the
> construction of gadgets at run time (CX:448), which for the fix-up layers means run-time subsets.
> *Ours, not the paper's.* The adder's placement on LP24 and the declared logical basis; every figure is MODEL
> until compiled.

Rules for filling it.
- Do not list a distance finding as a gap: not "the window has distance 1", not a failing hypothesis of a
  cited distance theorem, not the basis of gamma in sampled distances, not the decoder of the merged code.
  They belong to the scope sentence.
- A weight or a degree appears only as a cost in (b): gate layers per round, gates, routes, syndrome bits.
- Extra windows caused by our own choices (the declared basis, the order of our fix-up merges) are reported
  under "ours".

The statement filled with the phase 0 numbers is `phase0/GATE_rev4.md` section 4. The one in `phase0/GATE.md`
section 4 is superseded.

Findings so far (all MODEL inputs).

1. The paper's own definition of high-rate surgery is an ancilla bounded by the code size (CX:439). The proved
   general scheme it cites (P) is of order 10^5 qubits for 100 measurements on LP24 (R2 estimate).
2. The header basis of LP24 overlaps almost always (largest disjoint family 2 for X, 9 for Z; R3 section 1.3), so
   a union of disjoint graph gadgets cannot serve more than 9 rows of a block.
3. The support hypergraph does not need disjoint rows. For single-block prefix sets it is exact with 0.05 to
   0.36 n ancilla and no logical check, except 13 at Z, t = 1,160.
4. A program window is not a single-block set. A real step at t = 64 binds 3 to 6 data blocks and 192 to 355
   ports and has 54,096 to 106,342 ancilla qubits (COMPUTED `phase0/X1_systems.py`).
5. All six papers that were missing in revision 2 are read; the citation for the size claim (CX:753) does not
   contain it. Four further cited papers on single-shot surgery are unread; they can bear only on the rounds.
6. The LP24 checks are invariant under the shift of Z_91 and the logical classes hold 16 free orbits of length
   91 (COMPUTED `phase0/X7_text_size.py`). The declared basis does not follow that structure.

## 7. Tests and experiments

### 7.1 Tests

| Tier | Test | Content |
|---|---|---|
| toy | T1 | `FourTwoTwo`, example 1: both Z logicals in one window. A new regression example under `FormalRV/Examples`, not an audit file. |
| toy | T2 | `FourTwoTwo`, example 2: one logical; asserts the frame bit on logX[1]. Also an X-type set, and a two-body product inside one block (Q is the product row). |
| toy | T3 | two `FourTwoTwo` blocks: Z[d]Z[p] and X[d]Z[p] with a bridge; shared factors Z[a]Z[p1], Z[a]Z[p2] with one bridge; the bridge frame |
| toy | T4 | `LP2 [[6,2,2]]`: a set whose Q contains a base stabilizer; a one-block set with unwanted classes (revision 4: the `layers=2` case is removed) |
| toy | T5 | a non-CSS toy code (rows with mixed letters); a window binding two different codes |
| mid | T6 | BB18 (`FormalRV/Audit/Resource/PaperInputs/components/CainXu2026Codes/BB18`, the code of the paper's only simulated gadget): a same-type set with overlap; a two-body window with ports and bridges; a set that needs a logical check on one block; a Y row. Full simulation here, compared with the row certificate. |
| mid | T7 | a window inside a `for` with a symbolic block index (C6 trips, `case` dispatch); a window under each maintenance mode; pass off against pass on for the same program (serial merges against windows, same observables) |
| all | T8 | the 23 mutants of section 4 |
| LP24 | T9 | one two-body ZZ window: data block, ports and bridges; t = 2, 8, then 64; A-S*, certificate, listing, both VMs on a finite machine. One at a time, with a memory estimate first and at least 30 GB free. |
| corpus | T10 | pass off: GE2021, Gidney2025 and CainXu listings byte identical, each by its own compile |

**Revision 3 (V1).** T2 also asserts the frame row of the product (`by X[0.0]X[1.0] 0.a[0]` for Z[0]Z[1] in one
block). A two-window test on one block is added to T2 and T7 (the reference accumulates). T3 asserts the full
selector of the bridge row.

### 7.2 Phase 0: experiments and studies (small Python and reading; no build)

| Item | Decides |
|---|---|
| X1 | the program's actual windows: adder layers per block with ports and bridges. Sizes, bridge weights, largest qubit degree, new-check weights, `by` row count and weight, number of letter-consistent windows per layer (ours and the paper's parts separately), number of distinct data parts. Runs the A-S4 algorithms of section 3.4. |
| X2 | for the X1 systems: type-2 count, the weights of the cycle checks needed, lambda. Decides whether L's rules (ii) or (iii) can apply anywhere. |
| X3 | bytes of part and system text and of the helpers, per option O2, O3, O5 |
| X4 | whether other representatives, or a basis with \|x_i meet z_j\| = delta_ij (P:714), make X and Z sets of one block letter-consistent on LP24, and at what weight |
| X5 | sampled low-weight logicals of one skeleton merged code: an upper bound on its distance. It can refute m = 1; it certifies nothing. |
| X6 | a runtime model that reproduces the compiled adder at t = 1 and separates the three factors of section 5 |
| V0 | both VMs' treatment of a block inside a window, per maintenance mode; helper recognition; masked parities (section 3.6) |
| V1 | a gate order for the open, bridge, close round and its L1 acyclicity, on paper and on BB18 rows |
| V2 | which Lean modules read the CainXu `.qec` and would meet the new statement |

Phase 0 is a gate. The plan continues only if all of the following hold; otherwise it returns to the owner.
- bridge degree and new-check weight at t = 64 are under a bound the owner accepts (proposed: 64);
- part text and helpers are under the text cap for the chosen index option;
- A-S4 on a real two-body window runs within 1 GB;
- V0 has an answer and D4 is decided;
- the frame rule of section 2.4 passes T2 and T3 by hand on the toy code.

**Revision 3: result of the gate.** Every item produced a report in `phase0/`; none failed to produce a result.

| Criterion | Verdict |
|---|---|
| bridge degree and new-check weight at t = 64 under 64 | NOT DECIDED |
| part text and helpers under the text cap | FAIL for O2 and O5; O3 not available; O1 holds |
| A-S4 on a real two-body window within 1 GB | PASS |
| V0 has an answer and D4 is decided | answered; D4 open (the approval took it at "decide after V0") |
| the frame rule passes T2 and T3 | FAIL as written; passes with the corrected rule of section 2.4 |

By the rule above the plan returns to the owner. Evidence and the recommendation are in `phase0/GATE.md`.

Proposed phase 0b (small Python only), before any LP24 commitment in phases 3 and 5:

| Item | Decides |
|---|---|
| Y1 | rows of weight 3 or more for the parts where single-qubit rows fail; form F with its frame rows and the spreading of port sites |
| Y2 | same-type window sizes, unwanted classes, weights and part count in a delta_ij basis |
| Y3 | a way under the text cap: fewer distinct parts, shorter `by` text, helpers that list only changed rows |
| Y4 | the thickened system m = d on a real step: sizes, cycle checks, and the sampler as a refuter |

One check needs a compiler run and moves to the start of phase 2: a mid-scale mixed-letter part through P2
with `colour-rounds` and `layered-rounds`.

**Revision 4: the gate under the owner rule** (`phase0/GATE_rev4.md`).

| Criterion | Verdict |
|---|---|
| bridge degree and new-check weight under 64 | removed: not a criterion |
| part text and helpers under the text cap | FAIL with the declared basis at every cut and every t; an orbit basis with family rows fits on the Z side as measured and is not built (`phase0/X7_text_size.md`) |
| A-S4 on a real two-body window within 1 GB | PASS |
| V0 has an answer; D4 options ready | PASS; the choice is decision N1 |
| the frame rule passes T2 and T3 | PASS with the corrected rule, once decision N2 is taken |

Phase 0b after this revision.

| Item | Status |
|---|---|
| Y1 | kept as a cost study only: lighter rows for the 4 of 25 parts whose known rows have degree up to 1,217 |
| Y2 | replaced by Y5 |
| Y3 | done: `phase0/X7_text_size.md` |
| Y4 | dropped (no thickening) |
| Y5 (new) | the orbit basis: X seeds and their weights; the `by`, logical-check and bridge rows of one whole-orbit window as families; the layout with its extra blocks; the helper form, with the staged-compiler and VM owners |

## 8. Staging, effort, risks

### 8.1 Staging

| Phase | Content | Approval needed |
|---|---|---|
| 0 | section 7.2; results added to this folder | none (read-only) |
| 1 | `.qec` grammar in OCaml: AST, reader, printer, admission; generator `support` and layers; T1 to T5 at the `.qec` level. The Lean reader and `lean_export` refuse the new forms by name. | **D1, D2, D3** |
| 2 | staged lowering: modular helpers, certificate, L1 to L3, census; simulator rewrite; toy and mid-scale tiers; both VMs | **D4, D5, D6**; the staged-compiler lane (formalrv-45 owns `sysc_*`) |
| 3 | R1 pass W1 with literal indices; T9 (first LP24 two-body window); first COMPILED (unaccepted) figures | none |
| 4 | Lean: syntax, reader, printer, predicate, `validateBody` for windows, the lemma; one shared lake build | **D11; build slot** |
| 5 | W2, the index option, the hot-gadget compile, T10, report rewrite of A1 | **D10, D12; full compiles** |

The Lean phase comes after the first LP24 window passes the OCaml checkers. If the lowering forces a grammar
change, the shared build is then paid once, not twice. The `.qec` construct is first-class from phase 1 in the
canonical compiler; the Lean mirror follows in phase 4. If the owner wants the Lean syntax first, phases 2 and 4
swap at the cost of a possible second build (decision D11).

**Revision 3.** Proposed scope until the owner decides on phase 0b: phase 1 with the corrected frame rule,
literal indices (O1) and tiers T1 to T6; no Lean edit in phase 1; phase 2 uses form B'. Phases 3 and 5 wait for
phase 0b. S2 and S1 phase 2 stay first.

**Revision 4.** Phase 1 (grammar without the removed fields, the corrected frame rule, admission, generator,
tiers T1 to T6, literal indices) is not blocked by phase 0. Phases 3 and 5 wait for item Y5 and decision N5.
The effort table loses the thickening generator, the distance checker, three mutants and the m = d folder;
it gains, if N5 (b) is adopted, a new LP24 basis with its import and checks, a layout change of the adder and
the family rows. Not re-estimated.

### 8.2 Effort (working days; ranges)

| Item | Days | Lane |
|---|---:|---|
| Phase 0 | 5-8 | this audit lane |
| OCaml grammar, admission with the stated algorithms, generator, layers | 12-18 | this audit lane |
| Modular lowering, helpers, census, keys, maintenance sites | 12-20 | staged-compiler lane |
| Certificate, simulator rewrite, mutants, mid-scale tier | 8-14 | staged-compiler lane |
| VM study follow-up; finite machine file; VM runs | 4-8 | VM lane |
| R1 pass W1, LP24 instance | 5-8 | this audit lane |
| Lean syntax, reader, predicate, validation, lemma, build | 8-14 | this audit lane; build slot |
| W2 and the index option | 10-18 | this audit lane with the staged-compiler lane |
| Full compiles and replays (three papers pass off, CainXu pass on), report | 5-8 | this audit lane |

Total 69 to 116 days including phase 0; 60 to 100 for phases 1 to 5 by the compiler-feasibility review's reading.
W2 and symbolic indices are the least certain part. Waiting for the staged-compiler lane and for the build slot
is not counted. For comparison, S1 phase 2 (one new operation) is estimated at 7 to 10 days. S2 and S1 phase 2
come first for the program total.

**Revision 3.** Not re-estimated. Known additions: phase 0b; a checker for the corrected frame rule; the L1
extension and the bridge helper; form F in the generator; in phase 4 a `requires` arm in the Lean reader and
new cases in the pass soundness proofs (`LayoutSound.lean`, `AllocationSound.lean`), which the 8 to 14 days do
not cover. `Syntax.lean` has 1,509 dependents, 633 in the default target and none in the paper targets.

### 8.3 Risks

1. **Distance.** The feature may only ever print `distance=unclaimed` at the sizes the paper assumes. Then A1
   stays OPEN with a measured (b) and an explicit (c). That is an audit outcome, not a closure.
2. **Heavy bridges** (X1): rows are then not LDPC and the round is longer.
3. **The VMs.** "Unchanged VM code" is a hypothesis. Maintenance (D4) may force a VM and `.sysspec` change.
4. **Mixed layers** double or triple the window count.
5. **Symbolic indices**: O1 yields no program figure; O2, O3 and O5 each have a cost not yet measured.
6. **The frame**: the number of `by` rows per window may be large (up to about 1,400 per data block).
7. **Lean rebuild** of the dependents of `Syntax.lean` on the shared cache.
8. **Space is dominated by unpacked logical ancillas**; the qubit comparison stays meaningless until packing.
9. **Memory**: T9 and the replays must be sized before they run.
10. One bare check qubit per row at weight up to 11 plus bridge sites; hook errors are outside the model.

Revision 3 adds:

11. **No program figure.** With 1,228 distinct data parts at t = 64 no index option fits a cap near the stage
    size. The feature may end with single LP24 instances only.
12. **No bounded rows for some windows.** 4 of 25 sampled parts have no known rows within weight 64.
13. **The skeleton is not fault tolerant.** The affordable artifact (m = 1) has distance 1; the one with a
    cited distance costs m = d layers.
14. **Round depth.** The runtime gain at t = 8 depends on a parallel merged round that no compiler pass emits
    yet.

Revision 4. Risks 1, 10, 12 and 13 are withdrawn: they are about distance, hook errors and a weight bound.
Risk 2 becomes a cost (longer rounds). Added:

15. **The text cap needs a new logical basis.** Its X seeds are not built; their weights decide the X parts.
    The basis replaces the header rows, the ladders, the installed listings and the Lean import.
16. **The layout.** Whole-orbit windows hold 40 to 49 % of the products today. The 92 % of the shape count
    needs a re-laid adder that was not simulated.
17. **Run-time fix-up subsets.** A static part cannot follow a membership that depends on run-time bits.
18. **Family helpers.** If the compiler or the VMs cannot run a shift family as parallel layers, the helpers
    are literal (still under the cap near 60 parts) or the round is serial and the window model fails.

## 9. Open questions and decisions for the owner

### 9.1 Open questions that need an experiment or a study first

| # | Question | Resolved by |
|---|---|---|
| Q1 | How large are the program's real windows, bridges and frames? | X1 |
| Q2 | How do the two VMs treat a block inside a window? | V0 |
| Q3 | Is the frame rule of section 2.4 (reference bits, `by` rows, bridge factors) right? It is new in this revision and unreviewed. | T2, T3 by hand in phase 0; a review |
| Q4 | Does any cited distance rule apply to any LP24 window? | X2 |
| Q5 | Can X and Z operators of one block be made letter-consistent on LP24? | X4 |
| Q6 | Does a valid gate order exist for a round with bridges, and how long is the round? | V1, then the compiled helper |
| Q7 | How many distinct data parts does the adder need? | X1, X3 |
| Q8 | What do `zhang2025time` and `gu2026qgpu...` actually give? | D14 |

Answers after phase 0 (revision 3).

| # | Answer |
|---|---|
| Q1 | Real steps at t = 64 bind 3 to 6 data blocks: 54,096 to 106,342 ancilla qubits at m = 1; unwanted classes are normal; about 1,100 to 1,480 `by` rows per data part. Weights within 64: not established for all parts. |
| Q2 | Background mode: a reservation plus the listed merged round; qubits and services double-charged, runtime not. |
| Q3 | Not as written; a corrected rule passes the toy tests. |
| Q4 | Only rule (i), m >= d. Rules (ii) and (iii) give nothing on windows with bridges. |
| Q5 | Not on the declared basis by one-sided cleaning; yes in a delta_ij basis, which is a new logical basis. |
| Q6 | A valid order exists. The compiled round length is not established. |
| Q7 | 1,228 at t = 64, 7,988 at t = 8, 189 at t = max (as written). |
| Q8 | Neither supports gamma = 1-3 or 2d/3 rounds for a parallel layer on a high-rate block. |

### 9.2 Decisions

| # | Decision | Recommendation |
|---|---|---|
| D1 | Approve the `.qec` grammar of sections 3.1 and 3.2: modular `part` and `system` blocks, the `surgery` statement with `&`, family `on`, `distinct=`, `extract surgery`, `split ... -> c[..)`. | approve; spelling changes are cheap now |
| D2 | Layers: print every row (readers expand nothing), or a reader rule with a printed expansion report and a cross-reader golden test? | print every row |
| D3 | Frame: reference bits plus printed `by` and `fix bridge` rows applied at the split, with no physical correction? | yes, subject to Q3 |
| D4 | Blocks inside a window: accept a double charge of base rounds (sound for resources, but the listing shows rounds that must not run), or a VM and `.sysspec` change that marks the blocks as served? | decide after V0 |
| D5 | A finite machine file for CainXu in its own folder, with a size-dependent decode cost. Who sets its parameters, and from what source? | required before any VM-VALIDATED figure |
| D6 | Routing: every gate on a system ancilla routed (default), or a merged window as one patch with only bridge gates routed? | routed; report both |
| D7 | Distance in the artifacts: `unclaimed` in the main one; `cited(thicken_ge_d)` only where its five premises hold; one `sampled(n)` point that follows H steps 5-7? Which of m = 1, m = d and sampled get their own fixed-spec folders? | m = 1 main; the other two as folders |
| D8 | Rounds: r = d = 24 in the main artifact; the paper's 2d/3 as a sensitivity folder? | yes |
| D9 | Mixed layers: accept representative search then partition; and schedule a basis-change pass for our X-basis teleport target, so that our part of the mixed layers is removed? | yes to both; the pass is separate |
| D10 | Symbolic indices: O1 through the first LP24 window, then O2, O3 or O5 after X1? | yes |
| D11 | Lean: after the first LP24 window (recommended) or first? The lemma of section 2.2: a Lean proof or a written proof with listed hypotheses? | after; Lean proof |
| D12 | W2 as an explicit `.qppm` inlining and fission pass with its own validator: compatible with the encapsulation rule? | approve as a verified pass |
| D13 | Port packing (logical ancillas as logicals of shared blocks): before or after this feature? | owner's call; it decides every qubit comparison |
| D14 | Download the six missing papers? `zhang2025time` and `gu2026qgpuparallellogicquantum` first. | yes for those two |
| D15 | t = 1 windows off by default, so that GE2021 and Gidney2025 merges do not change when the option is on? | yes |
| D16 | Phase 0 as a gate with the criteria of section 7.2, and the priority of this feature against S2 and S1 phase 2 (60 to 100 days against 7 to 10)? | gate; S2 and S1 phase 2 first |

### 9.3 Status after phase 0 and new decisions (revision 3)

D1 to D16 were approved at the recommended options on 2026-10-06. Phase 0 reopens or amends D1, D3, D4, D7, D9
and D10 and adds new ones. D2, D6, D8, D12, D13 and D15 are unchanged. D14 is done for six papers.

| # | Decision | Recommendation |
|---|---|---|
| N1 (D4) | Blocks inside a window: option A (keep the reservation, no VM change) or B (lift it: a VM and `.sysprog` or spec change)? | A, with three conditions: the kept reservation is its own report row and window figures are upper bounds; the compiler covers bound blocks in explicit mode; B is reopened only if the reservation decides a schedule on the finite machine |
| N2 (D1, D3) | Amend the grammar and the frame rule as in section 2.4, revision 3? | approve |
| N3 (D7) | The approved "m = 1 main" artifact has distance 1. What may it be called? | a labelled skeleton, not fault tolerant; the m = d folder is quoted beside every m = 1 figure; rules (ii) and (iii) are dropped for program windows |
| N4 | Weight bound, and what happens above it? | keep 64; refuse the window (it stays serial); phase 0b item Y1 before phase 3 |
| N5 (D10) | Text cap and index option? | cap of the order of the present stage (347 MB for parts and helpers of one program); O1 through phase 3; a program option only after phase 0b |
| N6 | A delta_ij logical basis for LP24? | study in phase 0b (Y2); no adoption now |
| N7 (D9) | Drop the basis-change pass on the teleport target and use letter-split windows? | yes |
| N8 (D5) | Who sets the fields of a finite CainXu machine file, and from what source? | the owner; start with the existing linear decode fields; no VM change |
| N9 | Lowering form B', with the L1 and helper-shape extension? | approve for the staged-compiler lane; read the route-rule prototype first |
| N10 (D11) | Phase 1 with no Lean edit; phase 4 re-estimated with a `requires` arm first? | yes |
| N11 (D16) | A port-side fan ladder with no window, before this feature? First window target t = 64? | yes to both; after S2 and S1 phase 2 |
| N12 (D14) | Download the four single-shot-surgery papers; rewrite A1 of the report with `phase0/GATE.md` section 4? | yes to both |

### 9.4 Status after revision 4 (fault tolerance out of scope)

Closed by the owner rule.

| # | Was | Now |
|---|---|---|
| N3 (D7) | what the m = 1 artifact may be called | the one-layer system is the artifact; no caveat beyond the scope note; no m = d folder, no sampled point |
| N4 | weight bound and refusal | no bound; weights are charged; the pass decides by modelled time |
| N6 | a delta_ij basis for LP24 | superseded by the orbit basis under N5 |
| D2 | print every layer or expand | moot for layers; the question returns for shift families under N5 |
| D7, D8 | distance spellings and folders; rounds | D7 closed (no distance field); D8 stands: r = 24, with 2d/3 as a sensitivity folder |

Remaining.

| # | Decision | Recommendation |
|---|---|---|
| N1 (D4) | Blocks inside a window: keep the VM reservation (A) or lift it (B)? | A, with the three conditions of section 9.3, and with the VM owner's correction read first: the classical bandwidth of MACH (10^6 bits/us) can bind on a real step at t = 64 (section 0) |
| N2 (D1, D3) | The corrected frame rule and its `by` grammar (section 2.4)? | approve |
| N5 (D10) | (a) Text cap of the order of the present stages? (b) The orbit basis for LP24, its layout and family rows on part rows? | (a) yes. (b) run item Y5 first (small Python and two lane owners); adopt only after it. Until then literal instances (O1) and no program figure |
| N7 (D9) | Drop the basis-change pass; split mixed layers by letter? | yes |
| N8 (D5) | The fields of a finite CainXu machine file? | the owner sets them; existing linear decode fields; no VM change |
| N9 | Lowering form B' with the L1 and helper-shape extension? | approve for the staged-compiler lane |
| N10 (D11) | Phase 1 with no Lean edit; phase 4 re-estimated? | yes |
| N11 (D16) | A port-side fan ladder with no window, before this feature? | yes, after S2 and S1 phase 2 |
| N12 (D14) | Rewrite A1 of the report with `phase0/GATE_rev4.md` section 4? The four single-shot-surgery papers? | yes to the rewrite; the papers are optional (they bear only on the rounds) |

## 10. Review log

D:n is line n of the version reviewed (2026-10-06 10:33). QC = `notes/REVIEW_qec-correctness.md`, AH =
`notes/REVIEW_audit-honesty.md`, CF = `notes/REVIEW_compiler-feasibility.md`.

| Finding | Severity | Resolution | Where |
|---|---|---|---|
| QC F1 `m >= d` is not premise-free | blocker | five premises listed and evaluated; "premise-free" removed; large rows print `unclaimed` | 2.7 |
| QC F2 dressed distance, not fault distance | major | field meaning renamed; fault distance unclaimed in every case | 2.7 |
| QC F3 outcome over one layer is wrong | major | outcome is over all m layers; test T4, mutant 4 | 2.4, 4 |
| QC F4 frame solve under-specified | major | run-time solve removed; printed frame rows; detectors named; no rule for a firing detector (not verified) | 2.4, 3.1 |
| QC F5 frame acts on unmeasured logicals | major | `by` rows, rule A-S6, example 2, test T2. New rule, unreviewed: Q3 | 2.2, 2.4, 3.1 |
| QC F6 `gauge=` conflates two counts | major | `cokernel=` and `type2=`, both recomputed | 2.7, 3.1 |
| QC F7 cokernel numbers on LP24 | major | g added to table A; m = 8 and m = 12 columns removed; X2 extended | 2.6, 2.7 |
| QC F8 general-letter form is not cited | major | stated as own lemma with proof steps; gap template narrowed | 2.2, 6 |
| QC F9 "no construction" depends on the basis | major | reworded; representative search in the generator; X4 | 2.3, 2.5 |
| QC F10 commutation implied | minor | `commuting=` at statement level only | 2.2 |
| QC F11 bridge count is dim U | minor | corrected | 2.3 |
| QC F12 Y signs | minor | phase in Z_4; base-check signs | 2.4, A-S3 |
| QC F13 `base` rows must be kept checks | minor | added to A-S1; mutant 6 | 3.4 |
| QC F14 definition of Q | minor | Q is the support of each product string | 2.2 |
| QC F15 thickened sizes omit m\|C\| | minor | added | 2.3, 5 |
| QC F16 bridge qubits have no deformed check | minor | stated in the normal form | 2.2 |
| QC F17 missing test cases | minor | added to T4 and T6 | 7.1 |
| QC F18 r = d rests on H:911 | minor | kept unclaimed, H:911 named | 2.4, 4 |
| AH 1 VM charges not binding on MACH | blocker | machine section; bits table; finite machine required; sentence removed. Parameters: D5 | 0 |
| AH 2 headline sizes are not program windows | blocker | table A relabelled; table B lower bound added; gamma conclusions withdrawn | 2.6, summary |
| AH 3 adder model low at t = 1 | major | calibrated figures; three factors named; full recalibration is X6 | 5 |
| AH 4 mixed-type gap partly ours | major | reported in two parts; pass named in D9; counts from X1 | 2.5, 6 |
| AH 5 CX:439 overstated | major | full sentence quoted; gap reworded | 1.3, 6 |
| AH 6 construction costed is not the authors' | major | stated; `sampled(n)` point offered in D7 | 2.1, 6 |
| AH 7 unread references | major | both listed; conditional sentence added everywhere | 1.2, 6 |
| AH 8 routing default | major | routed by default; one patch as option D6 | 3.5 |
| AH 9 round-time formula | major | withdrawn; lower bound and bridge term; upper bound not computed (V1) | 5 |
| AH 10 frame charged as decode | major | precomputed parities with their own cost row | 2.4, 5 |
| AH 11 magic-state supply | major | cost row; free supply stated on every runtime figure | 5 |
| AH 12 summary without conditions | major | summary rewritten; three labels | summary, 0 |
| AH 13 qubit conventions | minor | one convention with the other beside it | 5 |
| AH 14 "deterministic steps 1-4" | minor | "our deterministic variant", differences named | 2.1 |
| AH 15 2d/3 justification omitted | minor | added; gap narrowed | 1.3 |
| AH 16 `theorem(NAME)` reads as verified | minor | spelled `cited(NAME)` | 2.7 |
| AH 17 LP24 stands in for unnamed codes | minor | caveat wherever 97 days could appear; ratio not quoted | 1.3, 5 |
| AH 18 "VMs unchanged" is a hypothesis | minor | listed as such and as a risk | 4, 8.3 |
| AH 19 ratio envelopes | minor | ratios quoted at fixed S1 value | 5 |
| CF 1 window binds t + 1 blocks | blocker | modular parts, family `on`, per-slot helpers, T9 two-body; monolithic O2 declared infeasible | 3.1, 3.2, 3.5, 3.7 |
| CF 2 C2 by simulation does not scale | blocker | certificate plus lemma; simulation on small tiers; rewrite budgeted | 4, 8.2 |
| CF 3 "no VM change" unexamined | blocker | claim withdrawn; V0 study; D4; helper sites listed; printed contracts. **Not resolved before V0** | 3.6, 3.3 |
| CF 4 round time against the scheduler | blocker | formula deleted; read from the compiled helper; bridge weights computed for prefix sets (table C); gate order open (V1) | 5, 2.6 |
| CF 5 admission on the direct sum | blocker at scale | per-part and class-level algorithms with memory terms; refusal above a bound; run in X1 | 3.4 |
| CF 6 records and frame not compact | major | frame printed; both parity forms costed; table mask acceptance open (V0) | 3.5, 5 |
| CF 7 block distinctness | major | A-T6, `distinct=`, mutant 18, refusal when aliasing depends on the valuation | 3.4 |
| CF 8 window formation unverified; W2 crosses gadgets | major | `validateBody` meaning stated, waived until the Lean phase; W2 as its own pass (D12) | 3.7 |
| CF 9 reader-side expansion | major | every row printed; alternative as D2; mutant 12 replaced | 3.1 |
| CF 10 incomplete site list | major | full table with learns or refuses; Lean users to survey (V2) | 3.3 |
| CF 11 tests jump to LP24 | major | BB18 mid-scale tier; loop, maintenance and differential tests | 7.1 |
| CF 12 mutants incomplete | major | 23 mutants, each with its one check | 4 |
| CF 13 effort and staging | major | Lean after the first LP24 window; phase 0 as a gate; 60 to 100 days; compiles budgeted | 8 |
| CF 14 symbolic indices | major | O1's consequence stated; O5 added; counts in X1 and X3 | 3.7 |
| CF 15 generality claims | minor | "declared code without phases"; non-CSS and two-code tests; t = 1 off by default | 2.2, 7.1, 3.5 |
| CF 16 grammar details | minor | literal logical indices; Q defined; `extract surgery`; basis freedom removed; text cap | 3.1, 3.2 |
| CF 17 checks named but not specified | minor | L2 entries, C6 reporting, K key | 4 |

Findings that this revision could not close and moved to section 9: CF 3 (Q2, D4), AH 1's machine parameters
(D5), the upper end of the round time (Q6), the real window sizes (Q1), the applicability of any distance rule
(Q4), and the unread references (Q8). The frame rule (Q3) is new work in this revision and is itself unreviewed.

Revision 3 (2026-10-06, after phase 0). Of the findings moved to section 9 by revision 2: CF 3 is answered
(V0; decision N1 remains), the round time has a model and no compiled value (V1, X6), the real window sizes are
computed (X1), no distance rule below m >= d applies to a program window (X2), the references are read (REF),
and the frame rule is corrected (V1) and still has no checker. AH 1's machine parameters (D5) are open. The
change log of revision 3 is the section "Revision 3 (after phase 0)" after the owner summary.

Revision 4 (2026-10-06, owner rule "We don't need to consider fault tolerance"). The findings QC F1, F2, F6,
F7, F15 and F18 and AH 6 concern distance, thickening or the rounds needed for fault tolerance; their
resolutions are withdrawn with the fields they produced (section 2.7). CF 14 (symbolic indices) is answered
by `phase0/X7_text_size.md` and decision N5. The change log of revision 4 follows the one of revision 3.
