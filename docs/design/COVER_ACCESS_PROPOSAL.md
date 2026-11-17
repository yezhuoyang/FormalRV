# Covering blocks: a heavy logical operator reached by a transversal gate

[Documentation guide](../README.md) · [Alice & Bob audit](../../FormalRV/Audit/AliceBob/README.md) · [Transversal gates](TRANSVERSAL_GATES.md) · [Multiple-code layout](MULTICODE_LAYOUT.md) · [Cat-state measurement proposal](CAT_STATE_BLOCKS_PROPOSAL.md)

Status: approved by the owner on 2026-11-16 as recommended: A and B as written, the family form
`LogicalAncilla@CODE`, D after the first listing, E as a check of the staged compiler. Whether the IonQ audit's
cat-state measurement becomes the same primitive (§7) is not decided. A to E are implemented in OCaml;
§11 states what is implemented, what changed while implementing, and what is not done. Sections 1 to 10 are the
proposal as approved. The figures of §2 and §5 come from the proposal's prototype,
`compiler/_scratch/alicebob-cover-2026-11-16/run.sh` (about 25 s).

The first user is the LDPC-cat architecture of the Alice & Bob audit (`FormalRV/Audit/AliceBob`,
arXiv:2610.37839: 22,593 qubits, 3.14 days). The paper's repetition-cat architecture is compiled and validated
with the present language. Its LDPC-cat architecture keeps every data qubit in one block `[5045, 1434, 16]`
and reaches one of the two logical operators of a qubit through a second code laid over that operator's
support. The language has no statement for that step.

## 1. What the architecture does

Everything below is in the audit's frame, which renames X and Z on every cat qubit
(`FormalRV/Audit/AliceBob/Resource/Inputs/README.md`): the paper's phase flips are bit flips here, its `X_L`
is our logical Z and its `Z_L` our logical X.

- **The block.** 5,045 data qubits on 7 rows and 717 columns, the upper rows extended at both ends. One check
  type: 3,611 Z-type checks, 3,590 of weight 4. Logical qubit `2x + y` has its logical Z on one qubit, the tip
  in row `y` of column `x`, and its logical X on a codeword that grows upward from the tip: weight 16 or 17,
  over 8 or 9 columns.
- **Light access.** A product of logical Z operators is measured through the qubits that face the tips, in 16
  rounds (the paper's X-parity surgery, Sec. `sssec:error_correcting_codes`). This is the canonical merge
  the audit already uses.
- **Heavy access.** A logical X is reached through a repetition code laid over its support, one qubit facing
  each data qubit of the row (the paper's "snake"). In our frame:
  1. the `m` covering qubits are prepared in `|+>`;
  2. one layer of CNOT gates, from each covering qubit onto the data qubit it faces;
  3. `d* = max(d_rep, d_LDPC) = 16` rounds of the block's checks and of the cover's own checks `Z_i Z_(i+1)`
     (Eq. `eq:Tsurg-ldpc`);
  4. every covering qubit is read in X; the parity of the `m` bits is the value of the logical X.
- **Where it is used.**
  - The measurement of a logical X (the paper's `M_Z`: 4.73% of a shot, Table `tab:ldpc-cycles`).
  - A register move: a light product of source and destination, then the heavy measurement of the source
    (5.11% of a shot).
  - A CNOT from a control onto targets in the block (the paper's parity-CNOT, Sec.
    `sssec:parity_controlled_not`): the cover is laid over the product of the targets' rows, is joined to
    the control by a light product during its 16 rounds, and is read out. One step of 16 rounds, whatever
    the number of targets. The 63 surgery steps of a six-bit lookup are these CNOTs and the ANDs beside
    them (Eq. `eq:T-lookup-ldpc`).
- **Overlap.** A covering qubit is the one qubit that faces its data qubit, so two rows that share a data
  qubit are not reached at the same time (Sec. `sec:ldpc-cat-zaccess`).

## 2. What the language can say today

| Need | Today | Missing |
|---|---|---|
| The block | A code is declared by explicit rows with `k > 1`. `Alicebob_code.open_block` builds this one from the check shapes and reproduces the paper's Table `tab:adder_ldpc_codes` (paddings 4 and 5, 26 added qubits); `Resource/Inputs/LdpcCat.codes` holds `[[5045, 1434, 16]]` | nothing |
| Two kinds of block in one program | `prepare_qec --layout`: some wires on the block, the others on repetition blocks. The staged compiler lists both and the VM validates the listing | nothing in the syntax. The mapped path refuses wires that depend on call parameters or shifted placements, which the audit's program has: compiler work |
| A product of weight-one logicals over both codes | the canonical merge, 16 rounds (the larger declared distance) | nothing |
| A heavy logical row | the same canonical merge on the declared row | the paper's access: see below |
| A block laid over the row | fresh blocks exist for one code a file, `LogicalAncilla` | a fresh block of another declared code |
| CNOT gates between that block and the row | `transversal CX` pairs two whole blocks of one code | a gate between a block and the support of a logical product of another code (a stated non-goal of `TRANSVERSAL_GATES.md`) |
| The cover's rounds, its readout, a product with its weight-one logical | `extract`, `measure` (transversal readout), `merge`, `decode` | nothing |
| Rows that share a qubit, not at once | the VM gives a qubit to one operation at a time | no rule for two covers alive together |

**Today's lowering, measured.** The canonical merge measures a heavy row through one check qubit a round,
which is the control of a CNOT onto every qubit of the row, one after another. It lowers and validates
now. It is not the paper's access: the merge template claims no distance, a single bit flip of that check
qubit during the ladder reaches every data qubit the ladder has yet to touch, and a round grows with the
row's weight.

| Program | Lowering | VM | Time | Peak qubits |
|---|---|---|---:|---:|
| Toy block `[[11, 6, 2]]` (§4): a logical X of weight 3, 2 rounds | canonical merge | `RESOURCE_VALIDATED` | 15,525 ns | 27 |
| | cover, listing written by hand | `RESOURCE_VALIDATED` | 13,775 ns | 33 |
| The paper's code at width 17, `[[145, 34, 16]]`: a row of weight 17, 16 rounds | canonical merge | `RESOURCE_VALIDATED` | 103,975 ns | 426 |
| | cover, listing written by hand | `RESOURCE_VALIDATED` | 63,275 ns | 441 |
| The headline's block `[[5045, 1434, 16]]`: a row of weight 17, then a product of a tip with a repetition block | canonical merges | `RESOURCE_VALIDATED` | 205,425 ns | 12,293 |

At width 17 the canonical merge spends 41.2 µs on its 16 ladders of 18 CNOT gates, then 52.8 µs on the
block's 16 rounds and 9.45 µs on the decode. The cover spends 0.5 µs on its preparation and coupling layer,
the same 52.8 µs with its own rounds beside the block's, and the same decode. The paper counts 16 µs and a
reaction of 10 µs. The block's round takes 3.3 µs in both listings against the paper's 1 µs: that is the
round helper's schedule of the weight-4 checks, ours to improve, and not part of this proposal.

## 3. Proposal

### A. `transversal CX` with a logical product as one operand (new operand form)

A general primitive of the `.qec` layer, for every pair of codes that passes the certificate.

    transversal CX F[e] X[G[b][j1]] X[G[b][j2]] ..     the block F[e] is the control
    transversal CX Z[G[b][j1]] Z[G[b][j2]] .. F[e]     the block F[e] is the target

`F[e]` is a block of a code with one logical qubit, the cover. The factors are distinct logical rows of one
letter of one block `G[b]` of another declared code.

- **Physical layer.** Let `s_0 < s_1 < .. < s_(m-1)` be the support of the product of the declared rows. The
  layer is one CNOT a pair: from qubit `i` of `F[e]` onto data qubit `s_i` for an X product, from `s_i` onto
  qubit `i` for a Z product. It reads and writes no record.
- **Logical action.** For an X product: CX from the cover's logical qubit onto every listed logical qubit
  (`X̄_F -> X̄_F X̄_j1 X̄_j2 ..`, `Z̄_j -> Z̄_F Z̄_j` for each listed `j`, every other row unchanged). For a Z
  product: CX from every listed logical qubit onto the cover's.
- **Admission.** The certificate of `Sysc_transversal`, on this pairing:
  - T1: the cover's code has `m` qubits and one logical qubit; the factors have one letter, lie on one
    block and name distinct rows.
  - T2: the layer maps every check of the two blocks onto an element of the group their checks generate,
    sign included.
  - T3: it maps every declared logical row of the two blocks onto its image under the logical action, times
    an element of that group, sign included.

  A repetition cover passes on every product of X rows of a CSS code with positive rows: a Z-type check
  meets the product's support evenly, and an even Z string on a chain is a product of its links. The
  certificate is run all the same; it refuses a cover of the wrong length, a missing link and a support that
  is not the product's (§5).
- **Rounds.** The statement holds none. The lowering writes them as `extract` statements after it, on the
  cover and on the block, with the rounds of the covered block and of the other blocks of the operation (16
  here), not the cover's length.
- **System expansion.** The certified list of CNOT gates as one layer, a `route` before each, as for
  `transversal CX` today. A cover's preparation that this gate follows is the layer of `|+>` alone, its
  rounds being the extraction after the gate (the rule `merge-prep` has for a preparation before a merge).
  The VM is not changed.
- **Frame.** After the layer a check of the block that faces covering qubits has the value of the links
  between them, and the logical Z rows of two covered qubits differ by the links between their tips. This is
  the frame of the cover as a block prepared in `|+>`, held by the decoder like any block's. The listing
  charges the decode of the cover's syndrome and of its readout.

### B. Fresh blocks of a declared code (new family form)

A cover has the length of its row: 16 and 17 on the paper's block, where the file's ancilla code has 13. A
file therefore needs fresh blocks of more than one code.

    program[..] (LdpcCat16w717[1] Data, RepCat13[..] LogicalAncilla, RepCat17[..] LogicalAncilla@RepCat17):
      alloc LogicalAncilla@RepCat17[0,1)
      prepare |+> -> LogicalAncilla@RepCat17[0,1)

`LogicalAncilla@CODE` is a family of blocks of the declared code `CODE`, brought online by `alloc` and
addressed like `LogicalAncilla`. `LogicalAncilla` alone stays the family of the file's code, so every stored
stage prints as before. (As implemented the header has no entry for it: §11.)

### C. The lowerings (compiler passes under one option, no syntax)

`C` is the cover's family, `r` the rounds, `D[b]` the block.

**L1, a logical X product measured, the qubits kept.**

    alloc C[s,s+1)
    prepare |+> -> C[s,s+1)
    transversal CX C[s] X[D[b][j1]] ..
    extract C[s][0] rounds=r ..       extract D[b][0] rounds=r ..       decode ..
    measure X[C[s][0]] -> c[lo,hi)
    decode rounds=1 c[lo,hi)

**L2, a CX from the parity of controls `u1 ..` onto targets `j1 ..` of the block.**

    alloc, prepare and transversal CX as in L1
    merged W = merge Z[C[s][0]] Z[U[u1][0]] .. with ancilla[..) checks ancilla[..) -> c[lo1,hi1) commuting=proved
    extract W[0][0] rounds=r ..        decode ..        Z[C[s][0]] Z[U[u1][0]] .. = split W
    source m[r1] <- c[lo1,hi1)
    measure X[C[s][0]] -> c[lo2,hi2)
    source m[r2] <- c[lo2,hi2)
    frame on source m[r1] X[D[b][j1]] ..
    frame on source m[r2] Z[U[u1][0]] ..

| The paper's operation (its frame) | In the audit's frame | Statements |
|---|---|---|
| X parity of logical qubits | a product of logical Z | canonical merge (today) |
| `M_Z` of a qubit of the block | logical X measured | L1 |
| Move from slot `a` to slot `b` | the product `Z̄_a Z̄_b`, then logical X of `a`, frames | canonical merge, L1 |
| Parity-CNOT, `N` controls in the block | CX from one control onto `N` targets of the block | L2, `N` factors |
| Multi-target CNOT, control in the block | CX from the parity of `N` controls onto one target of the block | L2, a merge of `N + 1` factors |
| Preparation of a qubit of the block | logical Z measured, a frame | canonical merge (today) |

### D. Later: factors chosen by a table

A lookup writes a table's word onto a register: the targets of its CX are the bits the word sets. The paper
lays the cover under the union of the register's rows and applies the CNOT gates on the product the word
selects (arXiv:2610.37840, the parity-controlled NOT on its LDPC-cat architecture). In the statement this
is a product with selected factors, `X[D[b][j]]^sel`, which `measure`, `frame` and `merge` already take: the
support is the union of the rows, and a pair's CNOT is under the parity of the selectors of the rows that
hold its data qubit. On the paper's block the rows of a 34-qubit register cover 286 qubits. Proposed as a
second stage, after A to C run on the toy and on one adder.

### E. A check for the overlap rule (staged compiler, no VM change)

The VM keeps two coupling layers on one data qubit apart, and no more. Proposed: an option of the staged
compiler, as `cat-gates` is, that checks on its own schedule that two covers of one block whose rows share a
data qubit are not alive at once, a cover living from its preparation to its readout, and refuses otherwise.
It is a property of this machine, where a covering qubit is fixed under its data qubit, and not of the
statement. The VM does not see it.

## 4. Small examples

The toy block: 3 rows and 3 columns, one check shape (the first of the paper's code), the top row extended
by one qubit at each end.

    CatLDPC11 [[11,6,2]]:
      stab    Z[1]Z[3]Z[6]           stab    Z[0]Z[2]Z[4]Z[7]       stab    Z[1]Z[5]Z[8]
      stab    Z[0]Z[9]               stab    Z[2]Z[10]
      logX[0] X[0]X[7]X[9]           logX[2] X[1]X[6]X[8]           logX[4] X[2]X[7]X[10]
      logX[1] X[3]X[6]               logX[3] X[4]X[7]               logX[5] X[5]X[8]
      logZ[j] Z on the row's first qubit

**The logical X of qubit 0** (`X[0]X[7]X[9]`; the file's ancilla code `RepCat3` has the cover's length):

    alloc LogicalAncilla[0,1)
    prepare |+> -> LogicalAncilla[0,1)
    transversal CX LogicalAncilla[0] X[Data[0][0]]
    extract LogicalAncilla[0][0] rounds=2 using ancilla[0,4) -> syndrome[0,4)
    extract Data[0][0] rounds=2 using ancilla[4,14) -> syndrome[4,14)
    decode rounds=2 syndrome[0,14)
    measure X[LogicalAncilla[0][0]] -> c[0,3)
    decode rounds=1 c[0,3)

Its layer is `CNOT cover[0], data[0]`, `CNOT cover[1], data[7]`, `CNOT cover[2], data[9]`. The listing the
VM validated at 13,775 ns holds these operations and no other kind:

    request_ancilla count=3; H on each              the cover in |+>
    route; CNOT ancilla[0], data[0]; CNOT ancilla[1], data[7]; CNOT ancilla[2], data[9]
    2 rounds: CNOT ancilla[0], k; CNOT ancilla[1], k; measure basis=Z k -> syndrome     and the same for the link (1, 2)
    2 rounds: call surfaceRound__CatLDPC11           the block's own round, beside the cover's
    syndrome -> decode_syndrome rounds=2
    measure basis=X ancilla[0..2] -> c[0..2];  c[0:2] -> decode_syndrome rounds=1

**The product of two rows that share a qubit**, `X̄_0 X̄_4 = X[0]X[2]X[9]X[10]`: data qubit 7 is in both rows
and in neither pair of the layer. A cover of four qubits (a chain, `LogicalAncilla@Chain4Zd2` as the lowering
declares it, §11):

    transversal CX LogicalAncilla@Chain4Zd2[0] X[Data[0][0]] X[Data[0][4]]

**A CX from the repetition block `Aux[0]` onto qubits 0 and 4** is L2 with that statement, the product
`Z[LogicalAncilla@Chain4Zd2[0][0]] Z[Aux[0][0]]` and the two frames.

**On the paper's block** a row takes a block of `LogicalAncilla@Chain17Zd16`, 16 or 17 CNOT gates in one layer
and 16 rounds.

## 5. What the prototype checks, and what it does not

On the compiler's own stabilizer simulator (`Sysc_stab`, outcomes as symbols, so one run covers every
branch), with every logical qubit of the block in a Bell pair with a reference qubit:

| Block | Checked |
|---|---|
| Toy `[[11, 6, 2]]` | 6 single rows, 3 products, 3 CX from one control, 2 CX from a parity of controls |
| `[[145, 34, 16]]` | 6 single rows (bulk and both ends), 2 products, 2 CX from one control, 2 from a parity |
| `[[5045, 1434, 16]]` | 3 single rows (bulk and both ends) |

Each run checks that the readout parity is the product's value and the references hold it, that every other
logical qubit keeps both correlations with its reference, that each check of the block ends at the parity of
its links, and, for a CX, that the Bell pairs end as the CX leaves them once the two frames of L2 are
applied. Three wrong covers are refused: a site missing, a link missing, a site off the row.

The hand-written listings pass the unchanged VM with every protocol finding at 0. They take the header and
the round helpers of the listing the staged compiler writes for the same program today, and replace its
body. At width 17 the cover sits on a stored `RepCat17` block, so that its rounds are that code's own
helper; a compiled cover would be a fresh block.

Not checked, and not claimed by the proposal: a fault distance, a decoder, the paper's logical error fit.
The certificate is of the ideal circuit, as for surgery windows. One structural fact holds by the form of the
statement: a covering qubit is coupled to one data qubit, so a fault on it reaches one data qubit.

## 6. Alternatives

| | New syntax | Heavy measurement | CX onto targets of the block |
|---|---|---|---|
| A and B (recommended) | one operand form, one family form | one coupling layer, 16 rounds | one step: the cover is joined to the control during its rounds |
| A covering template of `merge` | one template kind beside `canonical_product`; no statement, no family | the same physical operations, inside `merge .. split` | two steps: a product with a helper block, then a covering merge over the helper's row and the targets' |
| Nothing | none | the canonical merge of §2, validated today; one check qubit on the whole row, no distance claimed | two canonical merges through a helper block |

The template would read

    cover_1 = covering_product base=operand_codes factors=1 requires=one_letter(P) ancillas=weight(P) couple=CX(a,P) checks=(base_checks,Z[a.i]Z[a.i+1]) prepare=|+> read=X distance=unclaimed
    cover_1 W = merge X[Data[0][0]] with ancilla[0,3) checks ancilla[3,7) -> c[0,7) commuting=proved

It is the smaller change. It cannot write the paper's one-step CX, because the cover is not a block a later
product can name: each CNOT step of a lookup would be two.

## 7. Relation to the cat-state measurement proposal

A cover prepared in `|+>` and held by its `ZZ` links is a cat state, and reading it in X after the coupling
is the measurement the IonQ audit's proposal states as `catmeasure`. The two differ in three places.

| | Here | `catmeasure` |
|---|---|---|
| Representative | the product of the declared rows | a declared lighter representative (`gives` rows of a `cat`) |
| The cat's life | prepared once, coupled once, kept by its links for `d*` rounds, read once. Sound on cat qubits: no fault flips the readout parity in the paper's noise model | prepared, verified, coupled and read every cycle, `R` times, the outcome a vote |
| Text | a block and a gate, composed with `merge` and `measure` | one window statement |

With A and B, the repeated measurement is L1 written `R` times and decoded as one band; it would need one
addition, a named representative in place of the declared rows. Whether the two audits share one primitive
is the owner's decision; neither note assumes the other.

## 8. Not proposed

- A VM rule or a VM edit.
- A model of the chip's two layers, of which qubit faces which, or of movement: the coupling's `route` is
  the existing system call. Covering qubits are requested when used; the paper's chip holds its access zone
  the whole time, and the machine file's `qubits` is that chip.
- A cover on several blocks, a cover that is not a block of a declared code, the paper's reduced and
  tree-shaped snakes (layout).
- A fault-distance theorem, a decoder for the block, a compiled round of 1 µs.

## 9. What else a listing of the LDPC-cat chip needs

None of these is syntax; each is compiler work or an input, listed so that the decision is taken with the
whole road in view.

- **The program on two kinds of block.** The audit's program addresses its wires through call parameters and
  shifted placements, which the mapped path of `--layout` refuses today. It also holds 1,686 wires where the
  block has 1,434 logical qubits: the lookup's product qubits go to repetition blocks, as the paper's lookup
  ancillas do.
- **The adder cell on the block.** The Toffoli form of the repetition-cat stages couples blocks of one code
  by transversal CX. On the block the same cell is light products with the ports of the magic states and L1
  for the measured qubit, as the paper's cell is; its rules are written with L1 and L2.
- **The machine.** One decoder a block is the standard's rule; this block has 3,611 checks and the paper
  gives it the reaction time of a repetition code. The chip's access and routing zones (11,363 of its
  22,593 qubits) are an allowance of the machine file, not qubits the listing requests.
- **The block's round.** 3.3 µs with the present round helper, 1 µs in the paper.

## 10. Decisions asked of the owner

1. A and B as written; or the covering template of §6; or no new syntax, the heavy rows by canonical merges
   and reported as not the paper's access.
2. The family form `LogicalAncilla@CODE` of B, or another spelling.
3. D with A to C, or after the first listing.
4. E: the overlap rule as a check of the staged compiler.
5. §7: one primitive for both audits, or two.

## 11. The implementation

The order of work that was approved: (1) the certificate, with the prototype's channel check as a test; (2)
the operand form and the family form in the syntax tree, the printer, the reader and the Lean syntax; (3) the
expansion, on the toy against the hand-written listing; (4) L1 and L2 in the lowering under one option; (5) the
audit's program on two kinds of block.

| Step | State | Where |
|---|---|---|
| 1. Certificate | done | `Sysc_transversal.realise_cover`, `chain_cover`, `heaviest_row`; `compiler/test/cover_gates.ml` |
| 2. Syntax, OCaml | done | `Qec_ast` (`transversal_form`, `cover_operands`, `ALogicalOf`, `PFreshOf`, `is_lanc`), `Qec_print`, `Qec_text_input`; admission in `Qec_families`, `Qec_operand_families` |
| 2. Syntax, Lean | not done | the reader and printer of `FormalRV/Compile/Artifact` do not read a stage that holds a covering block; `AReg` needs a constructor for `LogicalAncilla@CODE`, a change of the shared Lean syntax tree. This is not a condition of installing an encoded stage: `ArtifactRead.target` reads none of the audits' installed encoded stages (it returns `none` on `AliceBob.qec`, `Gidney2025.qec` and `Gidney2025FixedLanes.qec` as on `AliceBobLdpc.qec`), and no Lean module or check reads one |
| 3. Expansion | done | `Sysc_expand.expand_cover`, `cover_helper`; typed port groups; `Sysc_templates` and `Sysc_listing` (`check_dispatch`) |
| 4. Lowering | done for L1, L2 and the reset read | option `cover-gates` of `prepare_qec`: `Lower_alloc.cover_measure`, `cover_fused`; `compiler/test/cover_lowering.ml` |
| 5. The audit's program | done at a small point; the RSA-2048 program below | "The audit's program on two kinds of block" below |
| D | done for a table word (2026-11-16) | "D: a row a table word selects" below: `Qec_ast.TransversalFan`, `Sysc_transversal.realise_cover_union`, `Sysc_expand.expand_cover_fan`, option `cover-fanout` (`Lower_alloc.fan_cover`, `cover_fan`) |
| E | done, as a check of the staged compiler (2026-11-16) | "E: the overlap rule" below: option `cover-overlap` of `qec_sys_staged` (`Sysc_cover_overlap`; the covers P2 records, `Sysc_expand.cover_groups`); `compiler/test/cover_overlap.ml` |

**What the tests establish.**
- `cover_gates`: the certificate accepts every row of the toy block, products, the surface code's logical X row
  under a chain with Z links and its logical Z row under a chain with X links, and rows of both weights of the
  block `[[5045, 1434, 16]]` read from the audit's catalog; it refuses nine wrong uses. The physical protocol
  runs on the stabilizer simulator with every logical qubit in a Bell pair with a reference: the measurement of
  a row and of a product, the CX from one control and from a parity of controls, under a chain of the support's
  length and under a longer one, on the toy block and on two rows of the audit's block.
- `cover_lowering`: the commands as a user runs them, on five small sources laid out over one toy block and one
  repetition block. The encoded stage of each acts as the source's gates at the logical level (and does not
  without the lowering's frames); each stage reads back and prints the same text; each listing is in a cat
  qubit's operations.
- `cover_overlap`: the commands on small sources over the same toy block, with the option `cover-overlap`: two
  covers on rows that share no qubit, alive together, are accepted; two covers on rows that share a qubit are
  accepted one after the other and refused alive together, the refusal naming both and the qubit; an accepted
  listing is the one written without the option; the sources of `cover_lowering` pass under the packing
  options. Units and schedules built by hand cover what the lowering does not write and each case the check
  refuses as undecided.

**What changed while implementing.** Each is a refinement of the text above, forced by a case the proposal
did not meet.

| Proposal | Implemented | Why |
|---|---|---|
| T1: the cover's code has `m` qubits | at least `m`; the qubits from `m` on are in no pair | a row that is not a number in its unit (a loop variable, a placed gadget's base) may have either weight, 16 or 17 on the audit's block, and its cover must be a block of one code. The certificate decides T2 and T3 as before |
| the pairs of a row are emitted in place | for one row that is not a number: a call of `coverLayer<K>__<Code>(sel, cw, dbase)`, one alternative a row, as the ladder helpers serve such a factor in a merge | the same case. Several rows of which one is not a number are not covered; the lowering keeps their surgery |
| B: a header entry `CODE[n] LogicalAncilla@CODE` | no header entry: the blocks of every `LogicalAncilla@CODE` are numbered in the frame of `LogicalAncilla`, an index naming one block of one code | a second frame would be a new base argument of every gadget call; with one frame a covering block moves with its trip and its call as every encoded ancilla block does |
| the cover's code is a declared code such as `RepCat17` | the file's code when it has the width and passes the certificate, else a chain the lowering declares in the file: `Chain<m>Z`, or `Chain<m>Zd<d>` when the covered block's distance `d` is below `m` | admission requires a product to run the rounds of its heaviest code, so a chain declared at its own length would give 17 rounds to a product on a block of distance 16 |
| a cover is an encoded ancilla block | a block of `LogicalAncilla@CODE` is requested as plain ancilla qubits, not as a maintained patch | the VM charges patches to one code. Its rounds are the listing's own extractions; nothing maintains it if a schedule leaves it idle |
| L2: the cover's rounds are the product's | L2 also extracts the covered block for its own rounds, after the product | the block is no parent of the product, and its rounds are what the paper's `d*` counts |
| C lists L1 and L2 | also the reset read: an X readout that returns its qubit to `\|0⟩`, on a block with several logical qubits, is L1, a Z measurement and an X frame | this is the paper's measurement-based uncomputation; without it the Hadamard before the readout is three `\|Y+⟩` rotations |
| `cat-gates` (not in the proposal) | a Z ladder whose row is not a number has its alternatives conjugated | every light product on the block inside a gadget is such a ladder |

**Not covered by the lowering, and lowered as before.** Two rows of which one is not a number (a fused CX
pair inside a loop); a fan-out over a family whose rows are not numbers in its unit, or under record
selectors (D covers a family of numbered rows under a table mask); a Hadamard on a qubit of the block that no
readout follows:
its middle rotation is a product of the row's X with a `|Y+⟩` port, on two blocks, measured through one check
qubit (`X ⊗ X` in the Toffoli form of the audit's stages, which `cat-gates` accepts; `X ⊗ Z` in ppmc's
default form, which it refuses).

**Measured on the toy block** (the chain with `cover-gates`, then the staged compiler with `cat-gates`, then
the VM): the program of `compiler/_scratch/alicebob-cover-2026-11-16/chain/t1.prog` (four CNOTs onto the block,
three X readouts in a loop, one Z measurement) is `RESOURCE_VALIDATED` at 277,435 ns on 33 qubits, with CNOT
gates, Hadamards on fresh qubits and X and Z readouts only.

**Measured on the paper's block** `[[5045, 1434, 16]]` (`compiler/_scratch/alicebob-cover-2026-11-16/row/run.sh`):
the X row of logical qubit 600 (weight 17) or 601 (weight 16), measured once, the qubits kept.

| Lowering | Staged options | VM | Qubits |
|---|---|---:|---:|
| canonical merge | `colour-rounds,layered-rounds,derive-contracts,cat-gates` | 103,975 ns (row 601: 102,375) | 12,293 |
| canonical merge | the standard run's, with `pack-loops` | 95,100 ns (93,500) | 12,293 |
| L1 through `Chain17Zd16` | `colour-rounds,layered-rounds,derive-contracts,cat-gates` | 95,525 ns | 12,309 |
| L1 through `Chain17Zd16` | the standard run's, with `pack-loops` | 62,741 ns | 12,325 |

L1 writes the chain's 16 rounds and the block's 16 rounds as two extractions; `pack-loops` lets the two loops
run together, which is the hand-written listing of section 5 (63,275 ns). 52.8 µs are the block's rounds. A
row of weight 16 takes the same chain of 17 qubits: one covering code a covered block.

### The audit's program on two kinds of block

**The small point.** The audit program compiled with `--and-open` (the form the option `cat-cells` gives; its header's code set to the point's
repetition code) at the parameters of the earlier small point (two primes, a 4-bit exponent, 114 wires), on one
block of the toy family and repetition blocks of distance 5. Two layouts:

| Layout | Covering statements | Listing | VM |
|---|---|---|---|
| the block `[[149, 98, 2]]` holds every register but the lookup's 16 product wires | 170: 128 chains over rows of the block, 42 repetition blocks over repetition blocks | `CNOT` 2,249, `H` on fresh qubits 168, X readouts 2,017, Z readouts 782, nothing else | `RESOURCE_VALIDATED`, 1.103 s, peak 2,434 qubits |
| the block `[[53, 34, 2]]` holds the exponent and the discrete-logarithm register, the adders' registers are repetition blocks | 203: 77 and 126 | `CNOT` 2,519, `H` 201, X 2,662, Z 903, nothing else | `RESOURCE_VALIDATED`, 1.119 s, peak 2,882 qubits |

The same program on repetition blocks alone, lowered by R1 with `transversal-gates`: 0.894 s, 3,116 qubits.
No merge of either encoded stage holds an X factor together with a Z factor on the data. Every CNOT onto a
qubit of the block and every reset read of one goes through a covering block. Two statements still measure a
row of the block through one check qubit, both the middle rotation of a Hadamard that no readout follows, a
merge `X[Data[..]] X[LogicalAncilla[..]]` of the row with a `|Y+⟩` port: the Hadamards that put the exponent
register in `|+⟩` (one loop of the program body) and those of the mask band (`scatterBand`, on the first
layout, where that register is on the block). The toy block has distance 2; these runs test the compiler path,
not a distance.

**The command.** `prepare_qec STAGE.qppm --code RepCat5 --distance 5 --codes-from CODES --layout LAYOUT`, the
point's `--specialize` arguments, `--requires --closed-program --point INPUTS`, and the options `grid-layers`,
`read-frames`, `reset-read`, `reset-read-linear`, `fuse-toffoli`, `fuse-ccz`, `fuse-cx-pair`, `fuse-cx`,
`cover-gates`, `dead-port-read`, `clone-by-value`, `literal-choices`, `shape-copies`, `site-bounds`; then
`qec_sys_staged` with `colour-rounds,layered-rounds,derive-contracts,cat-gates`. Files:
`compiler/_scratch/alicebob-cover-2026-11-16/small/` and `small2/` (`enc.sh`, `back.sh`).

**What the program needed beyond the covering blocks.** Each was a refusal of the chain under a layout.

| Refusal | Change | Where |
|---|---|---|
| a wire named through a gadget's formal has no family (`powerProduct(k, addrBase, ppBase)`) | none: the existing `clone-by-value`, `shape-copies` at the point, and `site-bounds` | options |
| an unrolled loop that chooses its call by the index left a copy of the adder's interior cell at index 0, which names one wire in two letters | `literal-choices`: a choice whose condition is a number is the arm taken | `Split_residues`; `test/split_residues.ml` |
| the reset read's side condition on the block: `(w + 12)/98, (w + 12) mod 98` not proved another qubit than `(w + 14)/98, (w + 14) mod 98` | two operands the layout placed on one family are two qubits when their wires differ | `Reset_read_check.placed_wire`; `test/reset_read_check.ml` |
| the first of the adder cell's two CNOTs from one control stayed three rotations, one a product of a Z and an X on the data, which `cat-gates` refuses on repetition blocks | the chain fuses a CNOT whose `Z_c` rotation comes first, as R1 does under `fuse-cx-pair` | `Lower_fuse.match_fused`; `test/fuse_cx_order.ml` |
| the report counted lowering events, several a statement | the report counts the covering statements of the emitted file | `Qec_ast.cover_layers`, `prepare_qec` |

The program's header names the code of its ancilla blocks, and `prepare_qec` refuses a `--code` that differs
from it. The chip of the LDPC-cat block has repetition blocks of distance 13 and the audit's source names
`RepCat15`: a stage of that chip needs a source with its own header. Two lines do: `code RepCat13 d=13` and
`use FormalRV/Audit/AliceBob/AliceBob.prog`; its measurement-level stage is the audit's but for the first line.

**The RSA-2048 program, first listing.** The block `LdpcCat16w717 [[5045, 1434, 16]]` holds wires `[0, 1379)`,
the exponent and the discrete-logarithm register; the other 307 wires (accumulator, residue, helper, address
and the lookup's 64 product wires) are blocks of `RepCat13`. The program has 1,686 wires and the block 1,434
logical qubits, and a family is a range of wires, so the block is not filled.

| Step | Result |
|---|---|
| `prepare_qec` (the small point's options, `--code RepCat13 --distance 13`) | 548 s, 9.1 GB; 209 gadgets, 802 merges, 194 covering statements (168 repetition blocks over repetition blocks, 26 `Chain17Zd16` over rows of the block), 57 reset reads proved; no merge with an X and a Z on the data; one merge of a row of the block with a port left (the exponent's Hadamards) |
| `qec_sys_staged` (the options of the repetition-cat standard run) | 938 s, 12.2 GB; C2: 3,651 helper checks, 802 merges, 11,472 alternatives; the listing holds `CNOT` (68,769 lines), `H` on fresh qubits (200), X readouts (11,828), Z readouts (5,311), nothing else |
| `resource_vm` (sha1 `0a2ebfcc`), a probe machine with capacities above every peak and the standard's times | `RESOURCE_VALIDATED`: 5,123,802,809,979,776 ns, **59.30 days a run**, peak **20,043 qubits**; 83 s, 1.2 GB |

The paper's chip: 22,593 qubits, 7.84 hours a shot. The listing's run is 181 times that. The same program on
repetition blocks of distance 15 is 23.44 days. The VM counts the same states as there (824,182,422 `|CCZ⟩`,
5,575,938,264 `|Y+⟩`), no CZ, CY or S; its reservations are 3,806 gates, 324 decoders, 17,940 bits/µs of
classical data, 152,420 qubits/µs of routing, 44,012 qubits/µs of ancilla supply. The probe machine is not the
machine of the audits' standard: the board's capacities are not derived yet, and a schedule depends on what
the machine offers.

Where a prime's 226.1 s go (the listing's derived contracts):

| Part of one prime | Time | Share | On repetition blocks alone |
|---|---:|---:|---:|
| ComputeExponent (`gLoop1`, 214 windows) | 166.4 s | 73.6% | 49.0 s |
| the inverse of ComputeResidue (`gUnloop3`) | 44.5 s | 19.7% | 31.2 s |
| ComputeResidue (`gLoop3`) | 11.2 s | 5.0% | 7.3 s |
| ReduceExponent and its inverse | 2.2 s | 1.0% | 0.8 s |
| AccumulateResidue (`gLoop4`) | 1.8 s | 0.8% | 1.1 s |

A round of the block is 3.3 µs and one of a repetition block 1.4 µs. In a window of ComputeExponent the word
of the lookup is written onto the discrete-logarithm register one CNOT at a time, each through its own cover
and 16 rounds of the one block: 3.93 ms an address value, 251.5 ms of a window's 777.6 ms. That is the case of
D, the cover under the union of a register's rows. The lookup of ComputeResidue, on six address bits and onto
repetition blocks, takes 252.5 ms where the repetition-cat listing has 168.1 ms.

**The same encoded stage with `pack-loops`** added to the staged options (961 s, 12.9 GB), on the same probe
machine: `RESOURCE_VALIDATED`, 3,214,270,140,046,556 ns, **37.20 days a run**, 114 times the paper's shot, on
a peak of **23,555 qubits**, 962 above the paper's chip. A prime takes 141.9 s: ComputeExponent 114.2 s
(80.5%), the inverse of ComputeResidue 20.3 s, ComputeResidue 4.9 s; ComputeResidue's six-bit lookup 116.0 ms. The
reservations rise to 4,935 gates, 479 decoders, 28,146 bits/µs, 205,410 qubits/µs of routing and
59,748 qubits/µs of ancilla supply.

Reproduce (scratch, not installed: `compiler/_scratch/alicebob-cover-2026-11-16/full/`, `enc.sh` then
`back.sh`; `back2.sh TAG OPTIONS` for another set of staged options). The inputs are the audit's: the source above, `Resource/Inputs/RepetitionCat.codes` followed by
`LdpcCat.codes` without its first line, the layout `Data LdpcCat16w717 d=16 wires=[0,1379)` and
`Aux RepCat13 d=13 wires=[1379,1686)`, `Resource/Inputs/Instance/{spec.args, rsa2048.inputs}`; the machine
file needs `spec inputs.maintenance@LdpcCat16w717: resource { blocks: 1 total }` and
`spec inputs.maintenance@RepCat13: resource { blocks: 307 total, logical_ancilla: 1 total }`, and factory
outputs of 39 and 13 qubits.

**Installed in the audit folder.** The listings above are of the program before its Fourier readout, on a
probe machine. The audit's stage of this chip is the current program under the header `code RepCat13 d=13`
(`FormalRV/Audit/AliceBob/AliceBobLdpc.{prog,qppm,qec}`), on the layout above, with the machine of the
audits' standard derived for the chip, its listing and the VM's verdict in
`FormalRV/Audit/AliceBob/Resource/Inputs/Standard_ldpc_cat`: 11.57 days a run on a peak of 23,619 qubits. The
readout's phase gradient stands on the discrete-logarithm register, so on the block: the Y-controlled gate of
a rotation item is there a call of the block's Y ladder, which `cat-rotations-outside` leaves as written with
the item (`QEC_TO_SYS_PASSES.md`). The same recipe with the exponent alone on the block is
`Resource/Inputs/Counterfactual_exponent_block` (7.81 days on 22,571 qubits). Both are compiled with the
overlap check (E, below), which accepts them: 52 covers in 36 units and 19 covers in 17 units, no two that may
face one qubit alive at once.

### D: a row a table word selects

**The statement.** D was proposed as a product with selected factors. A table word is not a record, and the
form the encoded stage has for factors a parameter expression selects is the family of a merge
(`* PROD v from lo to hi if mask . FACTOR`). The cover statement takes that family:

    transversal CX F[e] PROD v from lo to hi if mask . X[G[b][j]]

The cover is laid over the union of the supports of the rows `j(v)`, `v` in `[lo, hi)`, whatever the masks.
With `q_0 < q_1 < ..` the qubits of the union, covering qubit `i` is paired with `q_i`; the CNOT of a pair,
the cover its control, runs when an odd number of the rows with mask 1 hold its data qubit. The layer is the
CX from the cover onto the product of the selected rows. The bounds, the block and every row are numbers in
the unit and no row is named twice; the mask is a 0/1 parameter expression (no input or record mask). In the
syntax tree it is a statement of its own, `Qec_ast.TransversalFan`, so that no existing construction of a
transversal statement changes.

**The certificate** (`Sysc_transversal.realise_cover_union`). T1 with the union's size; then each row alone,
through its own pairs of the union pairing, passes T2 and T3. Every selection then does: its layer is the
product of its rows' layers, a pair two of them share cancelling, and images and claims multiply the same way.
One certificate serves the `2^(hi - lo)` words.

**The lowering** (`cover-fanout`, with `cover-gates`). The loop `fuse-fanout` matches,
`for v: if mask(v): CX(c, t(v))`, with the targets rows of one block a chain can be laid over
(`Lower_alloc.fan_cover`: a layout, numbered rows, the chain over their union certified):

    alloc, prepare |+> of a fresh block of Chain<u>Zd<d>, u the union's size
    transversal CX C[s] PROD v from lo to hi if mask . X[D[b][j(v)]]
    merge Z[C[s]] Z[c] -> m1; the block's rounds; measure X[C[s]] -> m2
    for v: for g < mask: frame on m1 X[D[b][j(v)]]
    frame on m2 Z[c]

under the guard `fuse-fanout` puts around its block (some member selected). A family on blocks of the ancilla
code, or with a row that is not a number in the unit, is not matched and lowers as before.

**The listing.** One gate a pair of the union, each the arm of a `case` on the parity of the masks of the rows
that hold its data qubit. A `case` is a barrier of the scheduler (200 ns a pair with its route, one after the
other); with `pack-loops` and `case-windows` the cases are items of one segment and the layer is one moment.

**Tests.** `cover_gates`: the union certificate, four refusals, and the physical protocol on the stabilizer
simulator with every logical qubit in a Bell pair: every selection of three rows of the toy block (the empty
one leaves block and control as they were), every selection of its six rows, and on the block
`[[5045, 1434, 16]]` the register a lookup of the audit writes, 31 rows whose union has 246 qubits, with every
other row selected. `cover_lowering`: a source whose three CNOTs a table word selects, at each of its eight
values: the encoded stage acts as the selected CNOTs, with `cover-fanout` (one chain of eight qubits) and
without it (a covering block a CNOT); the stage reads back and prints the same text; the listing is in a cat
qubit's operations.

**The RSA-2048 program with D.** The encoded stage of the first listing, compiled again with `cover-fanout`
(328 s, 9.2 GB): the 31 guarded CNOTs of ComputeExponent's word, from a product qubit onto the
discrete-logarithm register, are one statement on a block of `Chain246Zd16`. The same probe machine, the VM
`0a2ebfcc`; every row is `RESOURCE_VALIDATED`, and every listing holds CNOT gates, Hadamards on fresh qubits
and X and Z readouts only.

| Encoded stage | Staged options beside the standard run's | A run | Peak qubits | A prime | A word, one address value | A window of ComputeExponent |
|---|---|---:|---:|---:|---:|---:|
| without D | none | 59.30 d | 20,043 | 226.1 s | 3,929.9 µs | 777.6 ms |
| without D | `pack-loops` | 37.20 d | 23,555 | 141.9 s | 2,906.9 µs | 533.8 ms |
| with D | none | 45.82 d | 20,188 | 174.7 s | 177.4 µs | 537.5 ms |
| with D | `pack-loops`, `case-windows` | 26.99 d | 23,555 | 102.9 s | 64.2 µs | 351.9 ms |
| without D | `pack-loops`, `case-windows`, `min-arms` | 24.80 d | 23,555 | 94.6 s | 2,906.9 µs | 312.8 ms |
| with D | `pack-loops`, `case-windows`, `min-arms` | **14.59 d** | 23,555 | 55.6 s | 64.2 µs | 130.9 ms |

The word of a lookup goes from 2.9 ms to 64.2 µs: one chain, one layer, one product with the control, 16
rounds of the block (52.8 µs of the 64.2). Under the same options D takes a run from 24.80 to 14.59 days. The
paper's shot is 7.84 hours on 22,593 qubits; the last row is 44.7 times that, on 962 qubits more.

`min-arms` is not about the cover. ComputeExponent copies `min(w1, m − j·w1)` exponent qubits onto the
address, and without the option the scheduler bounds that minimum by its larger arm (finding F41 of the staged
compiler, an over-count of ours): each cascade is charged up to 1,280 CNOTs where it runs 6, and a window has two. On
the repetition-cat listing a CNOT of that cascade is a transversal gate and the over-count is small; here it
is a covering block and 16 rounds of the block, 86.7 µs, and the over-count is 221 ms of every window. The
first listing's 59.30 days hold the same over-count.

Where a prime's 55.6 s go in the last row: ComputeExponent 28.0 s (50.3%), the inverse of ComputeResidue
20.3 s (36.4%), ComputeResidue 4.9 s, ReduceExponent and its inverse 1.6 s, AccumulateResidue 0.8 s. A window
of ComputeExponent is 130.9 ms: the adder on the 31 qubits of the register 53.5 ms, the power products'
release 37.2 ms, the power products 31.4 ms, the word 4.1 ms. The products and the adders' registers are
repetition blocks, and a CNOT between two of them is lowered here through a third block and a product of 13
rounds; the repetition-cat listing writes it as a transversal gate of one round, which the lowering of a
layout with two codes does not select (`transversal-gates` is an option of the lowering of one code).

Files: `compiler/_scratch/alicebob-cover-2026-11-16/full_fan/` (`enc.sh --opt cover-fanout`, then
`back2.sh TAG OPTIONS`).

**A CNOT between two repetition blocks as a transversal gate** (`transversal-cx`, an option of the pass
chain). `transversal-gates` is lowered by R1 alone, and R1 does not lower a layout of two codes. The chain
takes R1's rule for a CX: control and target logical 0 of two data blocks of one code with one logical qubit
whose transversal CX is certified, the gate, one round of each block, their decodes. On a source of one code
it prints R1's file (`test/transversal_cx_chain.ml`). With it the encoded stage has 43 covering statements
where it had 194 (151 CNOTs between repetition blocks are transversal gates), and the same staged options
(`pack-loops`, `case-windows`, `min-arms`) give, `RESOURCE_VALIDATED` on the probe machine:

| Encoded stage | A run | Peak qubits | A prime | A window of ComputeExponent |
|---|---:|---:|---:|---:|
| with D | 14.59 d | 23,555 | 55.6 s | 130.9 ms |
| with D and `transversal-cx` | **11.02 d** | 23,555 | 42.0 s | 121.4 ms |

A prime's 42.0 s: ComputeExponent 26.0 s (61.8%), the inverse of ComputeResidue 11.5 s, ComputeResidue 2.6 s,
ReduceExponent and its inverse 1.6 s, AccumulateResidue 0.4 s. A window of ComputeExponent is now the adder on
the register of the block, 53.5 ms of 121.4, the release of the power products 37.0 ms and the power products
22.0 ms. Files: `full_tx/`.

### E: the overlap rule

**The rule.** A covering qubit is the one qubit that faces its data qubit (§1), so two covers that face one
data qubit hold that same qubit and are not alive at once. It is a property of this machine and not of the
statement. The listing gives each cover ancilla qubits of its own; the VM keeps two gates on one data qubit
apart and does not see the rule.

**The check** (`cover-overlap`, an option of `qec_sys_staged`, as `cat-gates` is; `Sysc_cover_overlap`;
[QEC_TO_SYS_PASSES](QEC_TO_SYS_PASSES.md), "`cover-overlap`"). It reads the schedule P6 wrote, changes no
unit, and refuses the compile when two covers that may face one qubit can be alive at once. An accepted
listing is the one written without the option, byte for byte.
- A cover is the group of qubits its unit requests for the covering block; P2 records it at the statement.
- Its support is every qubit of another block that a two-qubit gate couples to it: the certified pairs of
  rows named by numbers, the pairs of a family whatever its masks, and for a row that is not a number in its
  unit every row of the code, so that the check holds at every value the row takes.
- It is alive from the start of its request (the reset of its qubits) to the end of its readout; where not
  every one of its qubits is read in the sequence of the request, to its release.
- Time is the printed start of each operation in P6's schedule: a loop's trips a period apart, a callee's
  operations from the call's start.

**What it decides.** Two covers of one sequence are ordered in time or face different qubits. The covers of
two trips of a loop are compared a period apart, and the loop then counts in the sequence around it from its
first trip's start to its last trip's end. A callee's covers are placed at the call, at its arguments, so a
cover the caller holds across a call and two calls packed together are compared. The alternatives of a
`case` exclude each other.

**What it refuses as undecided.** Times the provers do not order; supports not shown apart (two rows that
are not numbers on one block; an address that reads the index of a loop whose range is not a number); the
trips of a loop with a declared step; a unit that calls itself and holds a cover; a cover that is a stored
block; a cover handed to a gadget; a cover whose request and release are not in one sequence.

**What it assumes.** The VM runs the printed schedule, no operation before its printed start. P4, P5 and P6
keep each unit's operations in the unit's order, which the check verifies as far as it reads (the kinds one
by one, and that each operation of a cover names that cover's qubits). A unit's carried precondition holds
at its calls, as P6 takes it. A listing compiled without the option, or edited after the compile, is not
checked.

**Measured on the toy block** (`compiler/test/cover_overlap.ml`; logical X rows 0 and 4 share data qubit 7).

| Source | Staged options | Verdict |
|---|---|---|
| CNOTs onto qubits 0 and 2, two controls | the LDPC-cat listing's (`pack-calls`, `pack-loops`, ..) | accepted: both covers requested at 0 ns, alive together on different qubits |
| CNOTs onto qubits 0 and 4, two controls | the basic schedule and `late-items` | accepted: the second cover is requested at its first use, after the first is read |
| the same | the basic schedule | refused: the second cover is requested at 24,775 ns, when the readout of the first starts (it ends at 25,325 ns) |
| the same | the LDPC-cat listing's | refused: both covers requested at 0 ns (`.. alive from 0 ns to 6125 ns and .. from 0 ns to 16365 ns: both face data[7]`) |
| a loop of two CNOTs onto qubits 0 and 4 | the basic schedule; the LDPC-cat listing's | accepted: a trip's cover ends before the next trip starts |
| the sources of `cover_lowering`, the family form at each table word | the LDPC-cat listing's | accepted |

In the basic schedule a request waits for nothing and is placed at the start of its segment, so two covers
written one after the other in one sequence overlap by the readout of the first, 550 ns. `late-items` places
a request at the cover's first use.

**Measured on the audit's program at its small point** (the stages of "The audit's program on two kinds of
block": `small/` on the block `[[149, 98, 2]]`, `small2/` on `[[53, 34, 2]]`, `small2f/` the latter lowered
with `cover-fanout` and `transversal-cx`; the option added to the staged options; 3 to 25 s and under 1 GB a
compile).

| Staged options beside `colour-rounds,layered-rounds,derive-contracts,cat-gates` | `small` | `small2` | `small2f` |
|---|---|---|---|
| none | accepted: 162 covers in 69 units | accepted: 195 in 77 | accepted: 93 in 38 |
| `late-items` | accepted | accepted | accepted |
| `pack-calls` | refused: a cover requested while the one before is read | refused, the same | refused, the same |
| `pack-calls,late-items` | accepted | accepted | accepted |
| `pack-calls,pack-loops,late-items` | accepted | refused: two covers of one repetition block alive together | accepted |
| the same and `unroll-small` | refused: two covers of one repetition block alive together | refused, the same | accepted by the check |
| the LDPC-cat listing's options | refused: two covers of the block requested at 0 ns | refused, the same | refused, the same |

- The basic schedule, where a call and a loop are barriers of the scheduler, is accepted: no two covers that
  may face one qubit are alive together. On `small2` 20 pairs of covers are alive together, each pair on
  different qubits.
- With `pack-calls` and no `late-items` the next cover's request is placed during the readout of the one
  before (`gidneyFirst`, `small`: `.. alive from 274765 ns to 297840 ns and .. from 297290 ns to 330195 ns`).
  Both rows are not numbers in the gadget, so the check does not tell their qubits apart.
- With `pack-loops` (`small2`) or `unroll-small` (`small`, `small2`) two covers of one repetition block, the
  covers of two CNOTs onto it, are alive together (`powerProduct__s2..`, `small`: `.. alive from 38305 ns to
  115985 ns and .. from 86255 ns to 96930 ns: both face data[5*qecSpecial47 + 159]`). `transversal-cx` writes
  a CNOT between two repetition blocks as a transversal gate, without a cover: `small2f` has 93 covers where
  `small2` has 195.
- Under the LDPC-cat listing's options the three stages are refused by L3 (record discipline) without the
  option, so these points have no listing under them; with the option the check, which runs before L3, refuses
  first. `small2f` with `unroll-small` (the row above) passes the check and is then refused by L3.
- The RSA-2048 listings above (the program before its readout, on a probe machine) were compiled without the
  option. The audit's installed listing is compiled with it, among the options `pack-calls,late-items,..,
  pack-loops,case-windows,min-arms`, and accepted: `[sysc] cover-overlap: 52 covers in 36 units, no two that may face one qubit alive at once; 0 pairs alive together face different qubits`. Without `late-items` it is refused on the
  two chains of the adder's first cell, both requested at the unit's start. Two shapes of that program are
  decided by what the check verifies there: a decode the scheduler lists in two forms is read as the unit's
  one decode where the two forms read the same records and their counts are the scheduler's at the machine's
  threshold; an end that reads a trip count written as a minimum with an arm that is a number is taken at
  that arm ([QEC_TO_SYS_PASSES](QEC_TO_SYS_PASSES.md), "`cover-overlap`").

**Not done.** Two rows that are not numbers in their unit are not told apart, so two such covers on one block
are accepted only one after the other; a table of the rows that share no qubit would decide it. The rule is
applied to every covered block, a repetition block under a repetition block included.
