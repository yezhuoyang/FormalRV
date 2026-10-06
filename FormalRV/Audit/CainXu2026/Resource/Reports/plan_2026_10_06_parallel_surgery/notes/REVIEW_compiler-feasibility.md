# Review (compiler feasibility) of `DESIGN_parallel_surgery.md`

Date 2026-10-06. Read-only review. Nothing was compiled, built or run except one bit-mask Python call (about
2 s, LP24 rows through `scripts/program_sources.py`, reusing `notes/R3_lp24_stats.py`).

Disclosure: I read two member files of the installed `FormalRV/Audit/CainXu2026/CainXu2026.sysprog/` stage
folder directly (`surfaceRound.sysprog` for a timestamp histogram, and the first 185 lines of the header
`CainXu2026.sysprog`), not through the shared reader, because joining the 347 MB stage was too heavy while the
M4 compile runs. R3 made the same exception.

Short names: D = `DESIGN_parallel_surgery.md`; R3 = `notes/R3_lp24_and_compiler.md`; QS =
`docs/design/QEC_TO_SYS_PASSES.md`; paths under `compiler/lib/` are given from that directory.

## Verdict

The `.qec`-first direction is right and matches the owner rule: the set, the ancilla system, the rounds and the
records are stated in the `.qec` text, and the `.sysprog` is a lowering target. The design is general in form.
It is not yet feasible as written at the program's real shape. The LP24 sizing (D section 2.6), the C2 plan
(D section 4), the round-time formula (D section 5) and test T6 (D section 7.1) are all for same-type sets on
ONE block. Every data-touching PPM of the program is two-body with a port that is its own LP24 block
(R3 section 1.4), so a window of t products binds t + 1 blocks. At that shape four things break: the system
text, the generated round helper, C2 by simulation, and the claim "no VM change". Findings 1 to 5 are blockers
for the design as a plan; they need design changes, not only experiments.

## Numbers used below (new, bit masks, MODEL input)

| Quantity | Value |
|---|---|
| port row `logZ[0]` or `logX[0]` of LP24: weight | 182 |
| opposite-type checks meeting it (the port's part of E) | 273 |
| Z set t = 64 on one block: \|Q\| 697, \|E\| 819; largest number of Q qubits in one check of E | 4 |
| one ZZ window of t = 64 two-body products (data block + 64 port blocks), skeleton: new checks | 697 + 64 x 182 = 12,345 |
| same: ancilla qubits | 819 + 64 x 273 + 64 bridges = 18,355 (3.5 n) |
| same: rows in the `system` text (new + deform) | about 30,700 |
| installed `surfaceRound`: lines / bytes / CNOT layers | 51,600 / 3.27 MB / 22 (timestamps 111,000 to 531,000 ns, step 20,000) |

## Findings

### 1. BLOCKER. A window binds t + 1 blocks, and the grammar, the helper and the sizing assume one block

- Evidence: every port is a fresh LP24 block used at logical 0 (R3:120-133, :366). D's own two-body example
  has three slots for two products (D:312-316). D's sizes are single-block prefix sets (D:185, :201-202), and
  T6 is "literal Z set of t = 8 on one block, then t = 64" (D:554).
- Consequences at t = 64:
  - `system ... on LP24 + LP24 + ...` has 65 slots and about 30,700 literal rows (a few MB of header per
    system). The port part (182 new rows, 273 deform rows) is repeated 64 times verbatim.
  - `surgeryRound<SYSTEM>` "generated from the expanded rows ... one check qubit per row" (D:365) must list the
    kept and deformed base checks of all 65 blocks: 65 x 51,600 lines, about 3.4 M lines and 210 MB for ONE
    helper. The whole installed listing is 347 MB.
  - Option O2 (D:407, "tens to hundreds of MB of header") is off by one to two orders of magnitude once ports
    are counted, and the listing side is not estimated at all.
- Change to the design:
  1. Make the system modular in the grammar: a per-slot part (rows over one slot and its own ancilla range)
     that can be named once and instantiated for several slots, plus bridge rows that span slots. The
     `surgery` statement then needs a family form for `on` as well (`on ALL v ... . block`); today only the
     product list has one (D:281-282, :305-306).
  2. Lower the round modularly: per-slot round helpers with the usual `(dbase, abase, cbase)` shape called
     once per bound block, plus one bridge helper. Identical port slots share one helper.
  3. Redo section 2.6 and X1 for two-body windows before anything else, and replace T6 by a two-body window
     (data block + ports + bridges), t = 2, 8, 64.
  4. State now that O2 is infeasible without (1) and (2); do not leave it to X3.

### 2. BLOCKER. C2 by Choi-state simulation does not scale to the window; the design counts on it

- Evidence:
  - D:421 makes C2 the simulation of "prepare, r rounds of the expanded helper, records, split, frame" on the
    Choi state of the touched blocks, and D:430 estimates "about 100 MB ... for one block and a skeleton".
  - Today's C2 never simulates a base round. It simulates only the merge loop (2 measurements per round) on
    the keys the fragment touches (`qec_to_sys/sysc_templates.ml:65-76`, `:367-371`).
  - `simulate` registers keys with `List.mem` on a growing list (`sysc_templates.ml:67-70`): quadratic in the
    number of qubits. `against` compares with a specification that measures ONE observable and substitutes one
    variable (`:114-124`), and scans `List.init spec.T.n` per row (`:127-131`).
  - The tableau is dense bit rows with affine signs kept as sorted integer lists (`sysc_stab.ml:11-17`, `:27`).
- Arithmetic (MODEL):
  - one block, Z t = 64, skeleton: about 16 k qubits with references, 32 k rows of 4 kB (130 MB); about
    4,500 measurements per round at about 1.6e7 word operations each; 24 rounds is about 1.7e12 word
    operations: of the order of an hour per system, after `simulate` is rewritten.
  - the real window (finding 1): about 43 k qubits on the Q-local part alone, a tableau near 1 GB, and about
    1e16 or more word operations for 24 rounds. Not feasible. With thickening it is worse by m.
- Also unaddressed: block aliasing. C2 enumerates the identifications of at most 5 symbolic data blocks
  (`sysc_templates.ml:341`); a window has many more.
- Change to the design:
  1. Define the scalable C2 for a window as a certificate, not a simulation: (a) the row identities A-S2 to
     A-S4, (b) L1's existing per-check rule, which ties each helper check to its declared row
     (QS:1104-1109), (c) one general lemma, stated in the design and proved once (Lean or a written proof with
     its hypotheses listed): measuring a commuting row set R with the ancilla in the declared product state,
     then the declared readout and frame, equals the projective measurement of the group computed by A-S4.
     This is the same structure as today's "simulate at representative 0, other representatives by the
     template lemma" (QS:171-180).
  2. Keep full simulation for the toy and mid-scale instances and for 1 to 2 rounds, plus a stated argument
     for repeated rounds.
  3. Correct D:421 "A-S4 and C2 are two independent computations of exactly S": at LP24 scale only the row
     computation exists. The report wording (D:453) must say which instances were simulated.
  4. Budget the rewrite of `simulate`/`against` (hash-indexed keys, multi-observable specification) in the
     effort table; it is new code, not "the existing Choi-state simulation".

### 3. BLOCKER. "No VM change" is asserted without reading the VM's maintenance rules

- Evidence:
  - All three papers compile with `"maintenance": "background"` (`scripts/regenerate_paper_listings.py:50`,
    `:60`, `:67`), and CainXu with `reserve-maintenance` and (Gidney) `local-rounds`.
  - In that mode the VM charges every block its base contract every round
    (`ftq_vm/ocaml/resource_vm.ml:2775-2784`: "A block is charged its base contract every round"); the
    contract in the listing is `spec maintenance: block_qubits 5278, measure_qubits 3822, round 951000 ns`
    (installed header, line 169-170), and the decoder-window rule is tied to it (`resource_vm.ml:2955-2975`,
    `buffer_bits = decoder_window_rounds x measure bits of one round`).
  - D:164 says the base extraction of the touched blocks "is replaced by the merged extraction during the
    window; it is not run beside it". No listing form suspends background maintenance of a block.
  - Physically it matters: a base check s in E anticommutes with the new checks N_q once the system is
    attached, so a background round of the base code during the window is not harmless.
  - Round helpers are recognised by name and signature: `Sys_ast.extraction_role` accepts only
    `surfaceRound[...]`/`surfaceRoundLogicalAncilla[...]` (`syntax/sys_ast.ml:649-655`), with the reserved
    formals `dbase, abase, cbase` (`:1195-1202`); `round_helper_info` and `helper_checks` take one code
    (`qec_to_sys/sysc_expand.ml:68-102`); users at `sysc.ml:835`, `:1007`, `sysc_syscall.ml:93`,
    `sysc_listing.ml:241`, `sysc_templates.ml:145-148`. A `surgeryRound<SYSTEM>(dbase_0, .., abase, cbase,
    sbase)` is none of these.
- Change to the design:
  1. Before phase 1, read and write down how each VM (OCaml and Python) treats a maintained block while a
     listing operates on it, in `background`, `explicit` and `reserve-maintenance` modes, and decide between:
     double charge (sound upper bound, but then D:164 is false for the charged figure and the physical
     objection stands), or a way to mark the window's blocks as served by the merged round (that is a VM and
     `.sysspec` change and needs the owner).
  2. Move D risk 8 into the staging: decision 2 of D section 7.6 ("no VM change") cannot be approved before
     this.
  3. Add the list of compiler sites that key on round-helper names to section 3.5, and a per-system printed
     contract for each new helper (owner rule 2026-10-05: explicit tight compiler-generated gadget specs).
  4. The decoder: a merged syndrome band is decoded by the machine's `decoders` and `decoder_window_rounds`
     model built for the base code. Say explicitly that this is charged by bit count only and is a named
     unverified item (it is in D:451, but not in the VM row of the table at D:427).

### 4. BLOCKER. The round-time model contradicts the installed scheduler

- Evidence: D:470-471 sets the round's gate layers to chi = the largest row weight or qubit degree, "LP24
  skeleton: 11 against 10 for the base code", and T_round(merged) = T_round(base) + (chi - chi_base) x
  `gate2q_ns`. The installed `surfaceRound` has 22 CNOT layers, not 10 (timestamp histogram: CNOTs at
  111,000 .. 531,000 ns in steps of 20,000; measure at 551,000; span 951,000 ns). P6 keeps the per-qubit
  program order of the emitted checks; it does not edge-colour. `colour-rounds` exists as an option
  (QS:353) and is not in the CainXu option list (`regenerate_paper_listings.py:60-71` region).
- Second problem: a bridge or logical-check qubit b sits in one new check per qubit of its row rho (D:123), so
  its degree is |rho|. For a two-body product on overlapping data rows rho must have odd overlap with the
  product's own data row and even overlap with the other rows of the set; its weight is expected in the
  hundreds (D itself reports 613 to 1,417 for the 13 single-block cases, D:198-199). One such qubit makes the
  round hundreds of layers long: 300 layers x 20 us = 6 ms per round against 0.951 ms.
- So "24 merged rounds are about 23 to 25 ms" (D:476) holds only for a single-block set with no logical
  check, which is not a shape the program has.
- Change to the design: delete the chi formula as a prediction. State the round time as "read from the
  compiled helper". In X1 compute the bridge-row weights and the maximum qubit degree of the merged code for
  real two-body windows, and state whether the generator must split a heavy bridge (for example a cat or tree
  on the bridge qubit, charged) to keep the degree bounded. Say which round ordering option the helper is
  emitted under and that L1's acyclicity condition (QS:1107-1109) holds for rows with mixed letters (N_q is Z
  on data and X on ancilla; a deformed check is X on data and Z on ancilla; they meet on two qubits).

### 5. BLOCKER for LP24 scale, major otherwise. Admission A-S2 to A-S4 on the direct sum needs a stated algorithm and memory bound

- Evidence: D:357-358 says only "sparse GF(2) computations". The direct sum of a 65-block window has about
  343,000 data qubits and 248,000 base rows. Bit rows over that width are 43 kB each, about 10 GB for the base
  rows alone; the compile already uses about 11 GB. `Code.check_wf` (A1) is run per code today, not per
  direct sum.
- A-S4 is three rank computations (kernel of the opposite-type checks on Q, stabilizers inside Q, span(S))
  plus the logical checks. D's own script does it with one integer per row on one block
  (`notes/D_support_hypergraph_size.py`); it has not been run on a multi-block set or with bridges.
- Pairwise commutation (A-S2) over 30,000 + 248,000 rows is not a pairwise loop; it needs a per-qubit
  incidence index.
- Change to the design: specify the algorithms (per-qubit incidence for A-S2; elimination restricted to Q and
  to the checks meeting Q for A-S4, per slot, with the bridge rows joining slots), a memory bound as a
  function of |Q| and |E| (not of n x slots), and a refusal when the bound is exceeded. Add the multi-block
  run to X1.

### 6. MAJOR. Outcome records and the frame are not expressible compactly with the existing forms

- Evidence:
  - D:367 lowers `out[j]` to "the existing `parity` form". `ParityRecord` is the XOR over a binder of the AND
    of contiguous bands and a 0/1 mask (`syntax/sys_ast.ml:363-368`). `out[j]` is an arbitrary subset u_j of
    the new-check indices (weight 124 to 1,532 for one LP24 row). Overlapping rows cannot all be made
    contiguous. So each record is either a chain of one-bit parities (t x |u_j|: about 45,000 parity lines for
    Z t = 64, about 780,000 for t = 1,160) or a mask read from a table; neither is costed, and L3 must follow
    every bit.
  - D:369 lowers the split to "decode of that band (the frame solve); `pauli_frame_update`". The grammar has
    `fix solve` (D:225). A listing has no solve: it has frame updates on explicit sites guarded by explicit
    record parities. A right inverse of the ancilla boundary is dense in general: about |Q| x |E| / 2 record
    reads per window (285,000 for Z t = 64 on one block; 4 M for t = 1,160).
  - `fix solve` also leaves the frame out of the `.qec` text, against the owner rule that the construct states
    the surgery explicitly.
- Change to the design: (a) decide and print the frame: either explicit `fix a[i] doper` rows always (and
  cost them), or state that the frame is tracked classically as records and applied to later logical outcomes
  (then say which later reads depend on it and how L3/C2 see that). (b) Give the exact listing form of
  `out[j]` and its line count; if a table-masked parity is wanted, say whether the VMs already accept the
  mask form or it is a VM change. (c) Add the frame's classical bits to the cost table of section 5.

### 7. MAJOR. Block distinctness in `on` is not an admission rule

- Evidence: the rules A-T1 to A-T5 (D:351-355) have commutation and "no other statement touches a bound
  block", but nothing says the bound blocks are pairwise distinct. Data blocks are addressed as
  `LogicData[(rv_database + a)/1480]` (R3:247-255), so two slots can alias at some valuations. Today's C2
  handles this by enumerating identifications (`sysc_templates.ml:341-362`), and family members run together
  only when `members_injective` proves distinct blocks (QS:537; F43 at QS:1507 shows how this fails silently).
- Change to the design: add A-T6, `distinct=proved|required` on the `on` list, proved by R1 or carried as a
  printed obligation, and a mutant with a repeated block. Say what the lowering does when two data operands
  of a layer fall in one block at one valuation and in two at another (the system's slot structure depends on
  it): refuse, or one system per case.

### 8. MAJOR. Window formation has no stated verifier, and W2 crosses gadget boundaries

- Evidence:
  - W1/W2 regroup and reorder PPMs (D:397-398). R1's output is certified by Lean translation validation
    (`validateBody`, `docs/design/QPPM_TO_QEC_PASSES.md:444-446`). D's Lean plan is a reader, a printer and a
    well-formedness predicate (D:329-331); it does not say how a `surgery` window is validated against the
    `.qppm` body it replaces, or that validation is waived (then say so in "Not verified").
  - The nine merges of a Toffoli live inside one gadget (`cuccaroMAJ`, R3:239-260) and the layers the paper
    counts are across loop trips of calls. W2 must therefore distribute a loop over a callee's body. That
    conflicts with the gadget encapsulation rule (a compiler uses only the callee's printed spec) unless the
    pass is an explicit inlining/fission pass with its own check.
  - Records: fix-ups read teleport outcomes; "whose records are not read in between" (D:397) is the condition,
    but the reaction between windows inside one former gadget body is then derived by the VM across a
    restructured program. No test covers it.
- Change to the design: state the semantic check for W1 and W2 (what is compared with what, in OCaml and in
  Lean); put W2's loop fission in the staging as its own pass with its own mutants; raise its effort
  (finding 13).

### 9. MAJOR. `thicken=m` expanded by the readers hides rows from the text and duplicates trusted code

- Evidence: D:234-236 makes the expansion "part of the grammar's meaning", done by "both readers" (OCaml and
  Lean). Then the `.qec` does not state the ancilla system's rows for m > 1, two independent implementations
  must agree, and L1 compares the helper with rows that appear in no artifact. Mutant 12 (D:447, "`thicken=m`
  printed with rows of a different m") cannot exist if only the skeleton is printed.
- Sizes: Z t = 64, m = 24 is 35,687 ancilla qubits on one block (D:190); for the two-body window multiply the
  skeleton of finding 1 by about 2m.
- Change to the design: choose one. (a) Print the expanded rows (explicit, large; then the modular form of
  finding 1 is mandatory). (b) Keep the fixed expansion rule but have the compiler print the expanded system
  into a generated adjacent report and add a cross-reader golden test (OCaml expansion and Lean expansion of
  T4 printed and compared byte for byte). In both cases replace mutant 12 by a meaningful one.

### 10. MAJOR. The list of code to change is incomplete

- Evidence: D:323-331 lists four OCaml files. R3:276-281 lists the modules that match on `MergeOp` or
  `MergeBatch` and would meet a new statement: `qec_admission/` (five files), `qppm_to_qec/`
  (`local_plan.ml`, `rules1.ml`, `lower_passes.ml`, `qec_blocks.ml`, `spacelike.ml`, `spacelike_chain.ml`),
  `export/lean_export.ml:221-243`, `qec_to_sys/sysc_expand.ml`, `sysc_listing.ml:1696`, `legacy_r2/`
  (`rules2.ml`, `ssa_check.ml`). Add the round-helper sites of finding 3, the L2 census
  (`rounds:data`/`rounds:port` count calls of the round helpers, QS:1114-1121), K4-K6 keys (`sysc_keep.ml`),
  and the maintenance passes.
- `Code.block` (`inputs/code.ml:106-117`) and `parse_codes_block` are shared with the `.qppm` reader
  (`syntax/qppm_parse.ml:601-676`): say whether a `system` block is legal in a `.qppm` `codes:` section or
  refused there.
- Lean: the artifact reader has no arm for `mergebatch`, `* PROD` or `^` today (R3:288); the mirror already
  lags. The design should say whether `surgery` goes in without those, and which Lean modules must read the
  CainXu `.qec` once it contains the statement (R3:526-527 did not survey this; 30 modules import the
  artifact reader).
- Change to the design: replace the table of section 3.3 by the full site list and say for each "learns the
  form" or "refuses it with a message".

### 11. MAJOR. Smallest tests jump from 4 and 6 qubits to LP24

- Evidence: T1 to T4 use `FourTwoTwo [[4,2,2]]` and `LP2 [[6,2,2]]` (D:549-552); T6 is LP24. On the toy
  codes |E| = 1, there is no unwanted class on one block, no gauge logical, no heavy logical check, no Y row,
  and every row has weight 2.
- A `BB18` component already exists (`FormalRV/Audit/Resource/PaperInputs/components/CainXu2026Codes/BB18`),
  and it is the code of the paper's only simulated gadget (D:79-80).
- Change to the design: add a mid-scale tier on BB18 (or another corpus code with a few hundred qubits):
  same-type set with overlap; a two-body window with ports and bridges; a set that needs a logical check on
  one block; `thicken=2` with a non-zero gauge count; a Y row; full C2 simulation there (it is feasible at
  that size and is the only scale where simulation and the row certificate can be compared). Add tests the
  toy list lacks: a window inside a `for` with a symbolic block index (C6 trips, `case` dispatch); a window
  under each maintenance mode; pass off/on differential test (same program, serial merges against windows,
  same C2 observables).

### 12. MAJOR. Mutation controls miss the frame, aliasing, signs and ordering

- Evidence: the twelve mutants (D:436-447) have none for a `fix` row (wrong site, wrong letter, removed), none
  for a missing `deform` row, none for a repeated block in `on`, none for a sign (`-` on a product or a new
  row), none for a helper that measures a kept check on the wrong block (two `dbase` arguments swapped), and
  none for gate order between a new check and a deformed check on their two shared qubits (L1 acyclicity).
- Each mutant should name the ONE check expected to refuse it and be run with the other checks disabled where
  possible. As listed, mutants 2 to 4 are caught by "A-S3, C2" or "A-S4, C2"; with finding 2, at LP24 scale
  only the first exists, so each row rule needs a mutant that only it can catch, at the mid-scale tier.
- Change to the design: extend the list with the six above and add the expected refusal message per mutant.

### 13. MAJOR. Effort and staging are optimistic

- Evidence and comparison: S1 phase 2, ONE new operation with a fixed semantics, is estimated at 7 to 10 days
  (`plan_2026_10_05/S1_fanout_shared_blocks.md:147-161`, quoted at R3:428-431). D gives 8 to 12 days for
  "staged lowering, C2, L1-L3, mutants" of a new statement, a new helper kind, a new certificate kind and a
  generator-independent exactness check (D:585), and 4 to 6 days for the Lean syntax change with a shared
  build (D:584) where the earlier survey counted about 37 broken files for a constructor (D:333-334).
- Not budgeted at all:
  - the full compiles that the owner rules require: T7 claims byte identity of GE2021, Gidney2025 and CainXu
    with the pass off (D:555). By the 2026-10-05 rule a paper is "unchanged" only after that paper's compile;
    CainXu alone is about 8 h and 11 GB, VM replays are about 30 GB each and run one at a time;
  - the rewrite of the C2 simulator (finding 2), the VM-rule study (finding 3), the modular system and helper
    (finding 1), the frame and parity forms (finding 6);
  - waiting for the staged-compiler lane (formalrv-45 owns `sysc_*`) and for the shared lake build slot.
- Staging order: phase 2 (Lean syntax, one shared build) is placed before phase 3 (lowering). If phase 3
  forces a grammar change (findings 1, 6, 9 all would), the shared build is paid twice.
- Change to the design: (a) move the Lean change after the first LP24 two-body instance passes the OCaml
  checkers; until then the new forms live in OCaml only and the Lean reader refuses them by name. (b) Make
  phase 0 a gate with pass/fail criteria (bridge weight and qubit degree bounded; system and helper sizes
  under a stated cap; a memory bound for A-S4; the VM maintenance answer). (c) Re-estimate: my reading is
  60 to 100 working days for phases 1 to 5, with W2 and symbolic indices the least certain part.

### 14. MAJOR. Symbolic indices: the recommended O1 produces no CainXu evidence, and the fallback options are not costed on the listing side

- Evidence: D:406 "fires nowhere in CainXu as written". So phases 1 to 4 end with a toy and one hand-picked
  LP24 instance, and no program figure moves from MODEL to COMPILED until phase 5. O2's listing size is
  finding 1. O3 needs a new LP24 basis, which invalidates everything that reads the header rows (the 1,480-arm
  ladders, the installed listing, the Lean basis import).
- A further option is missing: a `case` on the block-relative index that selects among a small number of
  systems is how `logicalLadder<K>` already handles `(base + i) % 1480` (`sysc_expand.ml:371-376`). The number
  of distinct sets may be small if the adder's layers are translates in the index; X1 should count the
  distinct sets (after the modular split of finding 1, the distinct per-slot parts) before O2 or O3 is chosen.
- Change to the design: add that count to X1 and state, per option, the header bytes, the listing bytes and
  the number of helpers.

### 15. MINOR. Generality claims that should be tested, not asserted

- "It applies to any stabilizer code" (D:23-24): the first phase refuses codes with `phase` rows (D:389) and
  `* PROD` factors (D:385), and assumes one check qubit per row. Say "any declared code without phases" and
  add a non-CSS toy (the row forms allow mixed letters) and a multi-code window (two different codes bound in
  one system; helper names in multi-code files carry the code, `sysc_expand.ml:50-57`).
- A single literal PPM "is replaced by a system with LDPC rows" (D:380-381): that changes every existing merge
  when the pass is on, including GE2021 and Gidney2025 surface-code merges. Say whether t = 1 windows are
  emitted by default under the option or only for t >= 2, since it decides how much of the corpus changes.

### 16. MINOR. Grammar details

- The measured set is written twice (system `product[j]` rows and the statement's target list) and tied by
  A-T1 "after index evaluation" (D:351). With symbolic indices A-T1 is undecidable in general; say that the
  statement's targets must then be literal, or drop the redundancy and let the statement bind only blocks.
- Q for a product is "the union of the supports of the declared products" (D:142). For a product of two
  logicals of one block, say whether Q is the support of the product row or the union of the factor rows
  (they differ on cancelling qubits and give different unwanted classes; T2 depends on it).
- `extract W0[0][0]` keeps today's address shape, but today it means "the parents' base rounds"
  (`sysc_expand.ml:1123-1125`, band `parents x r x |S|`) and under D it means "the merged code's rounds".
  One spelling with two meanings depending on the bound name's kind; consider `extract W0 rounds=...`.
- `read`/`init` take `|0>`/`|+>` and `X`/`Z` (D:219, :224) while section 2.2 fixes |0> and Z. Either remove
  the freedom or add a test that uses the other basis.
- Header size at LP24 is already 11.5 MB for the code block (R3:530); state a cap on system text per file and
  what happens above it.

### 17. MINOR. Checks named but not specified

- L2: give the census entries (a new `rounds:surgery:<SYSTEM>`, merged syndrome bits, readout bits) and what
  happens to `rounds:data` for the bound blocks during the window (QS:1114-1121).
- C6: the window's footprint is "every bound block plus the system" (D:425). With 65 bound blocks and
  symbolic block indices the cross-trip separation is the prover's job; F36 (QS:1514) shows unresolved pairs
  are listed as `C6 trips unverified`. State the expected count for the first LP24 instance and that a
  non-zero count is reported.
- K4-K6: say what the canonical key of a `surgeryRound` call is.

## What I could not check

- The exact behaviour of either VM on a block that is operated on while `maintenance background` is declared
  (finding 3): I read the contract comment and the refusal sites, not the charging walk.
- Whether `colour-rounds` would give a merged round near its degree bound; I only read that the installed
  base round has 22 layers.
- The bridge-row weights for real two-body windows: argued, not computed (X1).
- The Lean build cost of the `Syntax.lean` change: taken from the survey D cites.
