# Cat-state measurement on high-rate blocks: proposal

[Documentation guide](../README.md) · [IonQ audit](../../FormalRV/Audit/IonQ/README.md) · [Transversal gates](TRANSVERSAL_GATES.md) · [Premise layer](PREMISE_LAYER.md) · [Clifford frames](CLIFFORD_FRAME_PBC.md)

Status: approved by the owner on 2026-11-16 (the four decisions at the end); implementation in progress,
state in "State" below. Decisions of 2026-11-24 and the lanes and relays: below "State".

The first user is the IonQ audit (`FormalRV/Audit/IonQ`, arXiv:2609.05625, built on the Walking Cat
architecture, arXiv:2604.19481). Its logical program is authored and compiles to `.qppm` with the present
language. Its architecture does not lower: the `.qec` and `.sysprog` stages have no construct for five things
the paper relies on. This note says what each one is, what the language can already say, and what would have
to be added.

## What the architecture does

- **Blocks.** 69 memory blocks of the generalized-bicycle code `[[102, 22, 9]]`, 22 logical qubits each; a
  `[[66, 4, 10]]` block in each of four factories, fed by `[[6, 2, 2]]` blocks.
- **Logical measurement.** A logical Pauli product is measured by coupling a verified cat state of weight at
  most 30 to one physical representative of the product, once per syndrome-extraction cycle, and repeating
  until one outcome leads by a vote margin of five (the "Viterbi" rule). The number of cycles is random:
  5.17 on average for one measurement, 5.46 for three run together.
- **Parallel measurement.** Up to three products with pairwise-disjoint representatives are measured on one
  block in the same cycles; 24 measurements at most run at once on the device.
- **Clifford frames.** A Clifford gate inside a block is never executed. The controller keeps a frame per
  block and measures the conjugated operator, for which the paper checks by sampling that a representative
  of weight at most 30 exists.
- **Frame clearing.** A block's frame is reset by logical CliNR: two resource blocks are prepared by about
  41 cycles of cat-state measurements, a transversal CX couples the data block to one of them, and two
  destructive readouts teleport the state.
- **Factory.** A `CCZ` state is made in the `[[66, 4, 10]]` block by Eastin's synthillation from eight
  post-selected `|H>` states; a detected error restarts the attempt (15.94 % of attempts).
- **Time and transport.** One operation cycle is 200 µs; a transport step is a twentieth of it; a
  syndrome-extraction cycle of the memory code is 27 operation cycles, about 15 of them ancilla transport.

## What the language can say today

| Feature | Today | Missing |
|---|---|---|
| The three codes | A code is declared by explicit stabilizer and logical rows, with `k > 1` (`codes:`); the rows of a generalized-bicycle code are generated in OCaml (`pinnacle_code.ml` does this for the Pinnacle codes) | nothing in the syntax |
| A product measured on one block or two | canonical merge, surgery window, `mergebatch`: lattice or graph surgery with fixed `rounds=` | a measurement through a cat state; a physical representative other than the declared logical row; a vote over repeated outcomes |
| Several products on one block at once | a surgery window with `measures=M` | disjoint representatives chosen per statement |
| Clifford frames | compile-time conjugation at `.qppm` (`clifford-frames`, `frame-*`), within a weight guard and flushed at gadget, call and loop boundaries; the run-time frame of `CLIFFORD_FRAME_PBC.md` §7 is approved and not implemented | a frame held per block at `.qec`; a measurement whose representative is chosen at run time |
| Logical CliNR | `transversal CX` between two blocks of one code is certified for `k > 1`; fresh-block preparation | destructive readout of a block with `k > 1` at the system stage; the resource-state preparation (it is a batch of cat-state measurements) |
| Factory | a contract `spec factory_ccz` (latency, footprint, error rate); rejection judged outside the verdict by `Factory_yield` | a compiled factory; post-selection and restart |
| Random durations | none: every operation has one duration; a premise prices a construction at a declared figure and the verdict lists it | an expected duration |
| Time and transport | one latency per class of operation, in nanoseconds; `route` with a constant latency and a bandwidth | transport of different lengths; loss, leakage and reloading (noise, outside the listing) |

## Proposal

### A. Cat-state measurement as a `.qec` primitive (new syntax)

A general primitive, for every CSS code and not only this paper: measure commuting Pauli products of one or
two blocks, each through its own verified cat state on a declared physical representative, for a fixed number
of cycles.

Declaration, beside the code in `codes:` (the form of a surgery `part`):

    cat NAME on CODE weight=W verify=M:
      gives[0] Z[3] Z[7] = Z[1] Z[14] Z[20] ...     a logical product and its physical representative
      gives[1] X[0]      = X[5] X[9] ...

Statement (the form of a surgery window):

    NAME W0 = catmeasure Z[D[b][3]] Z[D[b][7]] & X[D[b][0]] on D[b] with ancilla[lo, hi) rounds=R -> c[lo, hi) commuting=proved disjoint=proved
    decode rounds=R c[lo, hi)

On two blocks, as implemented ("What changed while implementing" below):

    CATD+CATF W1 = catmeasure Z[D[b][3]] Z[F[e][0]] on D[b], F[e] stitch=4 with ancilla[lo, hi) rounds=R -> c[lo, lo + 2) commuting=proved disjoint=proved
    decode rounds=R c[lo, lo + 2)
    frame on c[lo + 1, lo + 2) Z[D[b][3]]

Certificate (in the admission stage, beside the surgery certificate):
- each representative equals its declared logical product times stabilizers of the code, with sign;
- its weight is at most `W`;
- the representatives of one statement have pairwise-disjoint supports;
- the statement's products are the declaration's, and their blocks are distinct.

System expansion (existing operations only; the VM is not changed):
- per cycle and per product: the cat preparation (`⌈log₂ W⌉ + 1` layers of two-qubit gates), `M`
  verification rounds (two gate layers and a readout each), one `route` to the block, one coupling layer, the
  readout of the cat in `X` and a `parity` into one record bit;
- the block's own syndrome round between two couplings;
- after `R` cycles, the majority of the `R` bits as the outcome (a `parity`/`decode` of the record band).

Fixed `R` is the error-corrected measurement that the Walking Cat paper defines (`ECM-R`) and compares with
the Viterbi rule. A two-block product (the paper's `LM2`) uses the same statement with `on D[a], D[b]`; the
Bell pairs that stitch the two cats are part of the expansion.

Not covered by A: a rejected cat state (a verification failure repeats the preparation) and the Viterbi
stopping rule. Both make the duration random; see C.

### B. Frames per block and frame clearing

1. **First stage, no new syntax.** Lower with the compile-time frame passes that exist. An unconditional
   Clifford inside a block conjugates the later measurements; a Clifford under a record is executed by
   measurements. Blocks are then not cleared by CliNR, and the listing is slower than the paper's. This gives
   an audited figure with nothing assumed.
2. **Second stage, the approved run-time frame.** Implement `cframe` and `measure ... via F` of
   `CLIFFORD_FRAME_PBC.md` §7–8 for a block of a high-rate code: the cat measurement then declares a family
   of representatives and is charged at the widest. This is the paper's mechanism. It needs the frame
   operations in `.sysprog` and their VM charges, which that note already specifies as a VM edit.
3. **CliNR** as a library gadget of `.qec`: cat measurements (A), `transversal CX`, and the destructive
   readout of a `k > 1` block, which `sysc_expand` does not expand yet (an implementation gap, not syntax).

### C. Random durations (no VM change proposed)

The VM gives every operation one duration, and its two sources are pinned by hash in every stored verdict.
The proposal keeps the VM as it is:
- the audited listing uses fixed rounds (`ECM-R` with the `R` that reaches the paper's error target) and a
  factory contract at the paper's mean depth per accepted state;
- the paper's means enter as premises of the existing premise layer, each with its `source` line: the mean
  duration of a Viterbi measurement (5.17 cycles), of three together (5.46), and the mean depth of a factory
  attempt with restarts (555.75 operation cycles). A verdict that uses them is reported as conditional on
  them, and the difference from the audited figure is the share of the gap that the adaptive rule accounts for.

The alternative is an expected-duration rule in the VM. It would be a VM edit, every stored machine point
would have to be run again, and a sound rule for the expected length of a schedule with random durations in
parallel branches is not the sum the paper uses (the mean of a maximum is not the maximum of the means).

### D. Factory

Keep the factory a contract (`spec factory_ccz`: 319 qubits, the mean depth as latency, the paper's error
rate), four of them. The VM's supply rule then decides whether four factories sustain the listing's demand.
The measurement schedule of the factory (the paper's Fig. `eastin-synthillation-factory-measurements`) is
checked separately as a small logical program on a state vector: that it prepares a `CCZ` state on every
branch of its eight injections. A compiled factory needs A and post-selection, and is left open.

### E. Transport inside a cycle

The standing rule is that movement is the `route` system call with one constant latency. A syndrome-extraction
cycle of the memory code moves its ancillas seven times over different distances, 14.75 operation cycles in
all by the Walking Cat paper's rule (`FormalRV/Audit/IonQ/Resource/Logical/SyndromeCycle.lean`). One constant
cannot be both a seven-step shift and a 51-step one. Within the rule there are two readings:
- one `route` latency chosen so that the seven routes of a cycle take the 14.75 cycles of transport, stated
  in the machine input's README as derived from the paper's schedule; every other route (a cat state to its
  block, a bundle across the device) then costs the same constant;
- the cycle as a maintenance contract of 27 operation cycles, its transport not expanded.

## Owner decisions (2026-11-16)

1. **A approved as proposed**: the `cat` declaration and the `catmeasure` statement, with the certificate and
   the expansion above. The VM is not changed.
2. **C: fixed rounds and premises.** The audited listing uses fixed-round majority measurement and a factory
   contract; the paper's means enter as premises with their source lines.
3. **B: compile-time frames first.** The existing frame passes; a Clifford under a record is executed by
   measurements; logical CliNR is priced as a premise. Run-time frames follow later.
4. **E: one route constant**, chosen so that the seven routes of a memory cycle take its 14.75 operation
   cycles of transport, stated in the machine input's README as derived from the paper's schedule.

## State (2026-11-16)

Implemented in OCaml on branch `audit/ionq`. The statement is tested on the `[[6, 2, 2]]` code and, at the
paper's scale, on Q102 blocks up to a VM verdict of single measurements. The paper's program is not lowered
(see "Not done", 1).

| Piece | State |
|---|---|
| The three codes | `compiler/analysis/ionq_codes/ionq_code.ml`: Q102 and Q66 from their polynomials (the bicycle rule of `Pinnacle_code.support_rows`), Q102 with the Walking Cat paper's weight-reduced basis, C6 with the four logical operators the paper prints. `Code.check_wf` accepts each. |
| The paper's Q66 table | `FormalRV/Audit/IonQ/Resource/Inputs/Q66Representatives.txt` (190 rows, transcribed). `ionq_code_cases` checks it: every row commutes with the checks and has the printed weight, the rows of a layer are disjoint, the cat-mediated layers stay at weight 16, and the names are the logical operators of one basis, which is then Q66's declared basis. |
| The catalog | `FormalRV/Audit/IonQ/Resource/Inputs/IonQCodes.codes`, written by `export_ionq_codes`: the three codes and `cat CatQ102 on Q102 weight=30 verify=2` with a representative of each of the 43,725 products of at most three logical qubits, none heavier than 30, the bound the Walking Cat paper states without printing the operators. The representatives come from a search (`Ionq_representatives.search`: information-set decoding of the X part and the Z part, then the lightest pairing of the kept elements); every row is checked by `ionq_code_cases` with the certificate. |
| Algebra | `compiler/lib/qec_admission/cat_measure_certificate.ml`: C1 (representative = declared rows' product times checks, sign included), C2 (weight), C3 (disjoint supports); a consistency check and a derived basis for a table without a basis. |
| `.qec` declaration and statement | `Qec_ast.cat_decl` (`SCat`) and `Qec_ast.CatMeasure`, on one block or on two; read by `Qec_text_input`, printed by `Qec_print` (a fixed point); arms in the admission checks, the frame and factory passes, the runtime planner and the legacy lowering (which refuses the statement). |
| Admission | `Qec_cat_measure_certificate.validate`, run by `Sysc_admit` after the surgery windows: A-C0 to A-C3 and A-T1 to A-T5 as listed in the module's header. |
| System expansion | `Sysc_cat_measure.cycle` (the physical cycle of a product: a cat state for its part on each block, the stitch of two) and `Sysc_expand.expand_cat_measure` (the cycles, each block's round between two couplings through the block's round helper, the decodes, the outcome parities, the parity of the stitches). A symbolic logical qubit is dispatched over the declared rows, each under its presence. The VM is unchanged. |
| Lowering | `prepare_qec --opt cat-measure` (`Cat_measure_pass`): every product measurement of the pass chain, the ones inside a fused gate included, becomes a `catmeasure` on the representatives of the catalog's declaration, with its `decode` and, on two blocks, the frame update of the stitch. A data wire's logical qubit `e mod k` is written out as one arm a residue. A product whose wires are not one wire plus numbers (two wires that move apart with a loop index, a wire chosen by a condition: the phase-fix lookup of the paper's program) is written out trip by trip, one arm for each trip of the loops around it, when their bounds are numbers and they have at most 64 trips together (added 2026-11-24); else, when its wires are independent (two formals' wires, `q + si + 1` and `q + 2·si + 1`), one arm for each combination of their residues, at most 64 (added 2026-11-25). The output declares only the rows it uses. |
| Tests | `compiler/test/cat_measure.ml`: reader and printer, the refusals, a state-vector control of one cycle on one block and on two (the parity of the value bits is an eigenvalue of the representative, the data are left in its eigenspace, and with the stitch's parity 1 they carry the first block's representative besides), the staged compile. `compiler/test/cat_measure_pass.ml`: the lowering on one block, on two, with a residue, its declared rows, its two refusals. VM verdicts of single points: [Validation](../../FormalRV/Audit/IonQ/Resource/Reports/Validation.md). |

What changed while implementing:
- **The statement owns its cat qubits.** No `alloc ancilla` precedes it. Its `with ancilla[lo, hi)` band is the
  room it declares: for each product, `2 W` for every block it is on (a register and a bank) and `2 K` for
  its stitch. Each cycle requests fresh qubits and releases them (a request is the reset).
- **A cat is as wide as its representative**, not as the declared `W`: `W` is the bound of the certificate
  and the room. A part with several possible representatives (a symbolic logical qubit) takes the widest.
- **One block or two.** `on F[e]` or `on F[e], G[e']`, with one declaration a block (`CATF+CATG`). Every
  product has its factors on these blocks; a product on both is stitched. Two things were added to the
  proposal's syntax for this: `stitch=K`, the number of Bell pairs of a stitch (the Walking Cat paper's
  protocol, four in both papers), and one outcome bit more for each product on both blocks.
- **The stitch's flip is a frame update.** When the parity of a stitch is 1 the two cats are one cat with the
  first block's qubits flipped, and the coupling leaves the first block's representative on the data (the
  Walking Cat paper: "a known X error on all qubits of C1, which can be tracked"). The statement writes the
  parity over its cycles into the product's second bit, and admission (A-T5) requires the frame update of
  the product's part on the first block under that bit to follow in the statement's sequence. The
  state-vector control checks the flip.
- **No commuting check beside C3.** Disjoint representatives commute, and so do their products.
- **A rejected cat is not repeated** and the links' and the stitches' bits are decoded with the rest
  (decision C).
- **Cycles.** The lowering takes the measurement protocol's rounds: the code's (9 for Q102). This is the
  fixed-round measurement of decision C; no error target has been derived for it.

Not done:
1. **Products on more than two blocks.** Done for three blocks with a single X or Z factor on a data block
   ("Lanes and relays"); the text below is the state before 2026-11-24. The lowering refuses them by name. The paper's program has them
   as it is written: its registers are contiguous, so the two targets of a carry's CNOT pair, or the two
   data wires of a quarter rotation with its ancilla, lie on three blocks. The paper avoids such products
   by its layout plans (an adder lane interleaves the two registers and the carries, seven triples a block,
   the 22nd logical qubit kept as a hole) and by the block's run-time frame; it publishes the plan of the
   adder only. Three ways forward, the owner's choice: (a) a hub: the lowering measures a product on n
   blocks through n - 1 logical qubits of a fresh block and n two-block measurements (general, ours, about
   five measurement statements for a three-block product); (b) lanes: the program's registers are laid out
   as the paper's adder lane, which needs a block of fewer wires than logical qubits in the layout file (a
   change of that input format) and a rewrite of the program's maps; (c) the run-time frame (B, second
   stage), the paper's mechanism.
2. Products measured together on one block from the lowering: it writes one product a statement, because
   the catalog has one representative a product, not disjoint families. The scheduler overlaps statements
   on different blocks.
3. The magic port: the lowering keeps the chain's model, each port of a `CCZ` state logical qubit 0 of a
   fresh block of the ancilla code. The paper holds the state in three logical qubits of one Q66 block, with
   the disjoint representatives of its injection table; the catalog has no cat declaration of Q66 yet.
4. Representatives of products of more than three logical qubits of Q102.
5. The Lean syntax (`QParamQEC.Syntax`, the artifact reader and printer). `Lean_export` refuses the statement.
6. Shared code with the cover access of `COVER_ACCESS_PROPOSAL.md` (a cover is a cat that is prepared once and
   kept by its links). That note's section 7 lists the differences. The coupling layer is the common part;
   whether the two become one primitive is the owner's decision.
7. The syndrome cycle of the paper. The listing's round is the staged compiler's generic one (for Q102, 18
   layers of gates and one route with the audits' standard options: 4.02 ms with a route of 421.4 µs); the
   paper's is 27 operation cycles (5.4 ms), about 12 of gates and seven transports. Decision E fixed the
   route constant from seven routes a cycle; the generic round has one.
8. The machine input, the factory contract and the premises of decision C; a listing of the paper's program.

## Owner decisions (2026-11-24)

Asked in plain terms after "Not done" 1, 7 and the cycles of decision C:

- **D1 B: the paper's lanes.** A layout family may hold fewer wires a block than the code's `k` (`per=N`), and
  families may share blocks (`lane=L slot=S`): the program's registers interleaved bit by bit, the rest of a
  block its holes. A product on three blocks is relayed through a hole (below, "Lanes and relays"), the
  paper's use of the 22nd qubit of a block. This is a change of the layout input format.
- **D2 A: the compiler's syndrome round.** The listing's round stays the generic one (18 gate layers and one
  route for Q102); the paper's 27 operation cycles are reported, not checked.
- **D3 A: nine cycles.** A measurement runs the code's nine cycles; the paper's mean of 5.46 cycles under its
  stopping rule enters only as a stated premise for its average runtime.
- **D4 A: the paper's rates.** The logical error rates of the codes, the cat-state measurements and the
  factory are the paper's figures, as premises of the fault budget.

## Lanes and relays (implemented 2026-11-24)

**Layout.** `NAME CODE d=D wires=[LO,HI) [per=N] [lane=L slot=S]` (`compiler/lib/qec_admission/code_layout.ml`).
Wire `LO + j·N + r` of a family in lane `L` is logical qubit `S + r` of block `j` of `L`; the `.qec` declares
the lane, with as many blocks as its widest family needs (`Code_layout.block_families`). A block's logical
qubits that no family holds are its holes (`Code_layout.holes`). The lowering places a wire by
`Code_layout.place`; `cat-measure` writes a symbolic wire's logical qubit as one arm a residue modulo `N`.
Without attributes a family is what it was.

**Relays.** A product on two data blocks and a third block (a magic port) is measured through a hole of one
data block (`Cat_measure_pass`, `arm_of`). A data block's single factor `P` (X or Z) is copied into a hole `h`
of the other data block. The product is then measured with `h` in its place, and `h` is measured out:

| Factor | Hole | Statements |
|---|---|---|
| `X_a` | the block's first hole, at rest in `\|0>` | `X_a X_h` (copy), frame `Z_h` under its outcome; the product with `X_h`; `Z_h` (readout), frames `X_a`, `X_h` under its outcome |
| `Z_a` | the second hole, prepared each time | `X_h`, frame `Z_h` (to `\|+>`); `Z_a Z_h`, frame `X_h`; the product with `Z_h`; `X_h`, frames `Z_a`, `Z_h` |

An X factor is moved when there is one, since its hole needs no preparation. A relay is three or four
measurements where the paper has one copy and one readout; its outcome is the product's statement's first
record. A product on four blocks or more, or whose single factors are all `Y`, is refused by name.
`compiler/test/cat_measure_pass.ml` (part 5) checks both relays on `[[6,4,2]]` blocks at the logical level:
on random states and on every branch of outcomes the statements leave the state the product's measurement
leaves, with its probability, and the hole back at rest. A mutant without the copy's frame fails it.

**What the lanes leave open: the blocks' Clifford frames.** In the paper a CNOT inside a block is never
executed; the block's frame absorbs it and later measurements on the block are conjugated ("Clifford
frames", above). The program's stage executes every Clifford: a CNOT of the `.qppm` is three quarter rotations
through `|Y+>` states. The authored program has about 10.9 M Clifford gates a point addition without its
lookups (nine a Toffoli) and about 42 M in its three lookups of `2^16` entries: about `1.5·10^9` in the
program, against the paper's 75 M measurement layers for 40 M Toffolis. Measured one by one, they make a
listing years long and its fault budget vacuous. Decision B (2026-11-16) took compile-time frames first; the
existing frame passes (`clifford-frames`, `frame-families`, `frame-contracts`) absorb unconditional quarter
rotations at `.qppm`, before the layout, so they do not keep a conjugated measurement on its block. A frame
per block, with the lookups' controls relayed into the target blocks as the paper does, is not built.

## Run-time block frames (owner approval 2026-11-24, implemented)

Compile-time frames do not carry the paper's: the compiler's frame passes (`clifford-frames`, `frame-families`,
`frame-contracts`, `frame-entries`) on the program at the paper's point, laid out in lanes, absorbed 2,060
quarter rotations and emitted 2,029 of them again at loop and call boundaries. In an adder a trip's CNOT
changes what the next trip measures, and the compiled program keeps its loops. The paper's controller tracks
each block's frame while the program runs. The owner approved two `.qec` statements for it, with no change of
the VM:

| Statement | Meaning | At the system stage |
|---|---|---|
| `frame clifford on F[b] [-]P` | the quarter rotation `exp(-i pi/4 P)` (`exp(+i pi/4 P)` with `-`) on logical qubits of the one block `F[b]`, composed into the block's run-time frame, not executed | the premise `clifford_frame` (`docs/design/PREMISE_LAYER.md`): one operation holding the block for the declared latency, so the block's later operations wait for it; refused without `--opt premise=clifford_frame` and its `spec premise.clifford_frame` |
| `catmeasure ... via frame` | the products measured as the blocks' frames conjugate them; the representative is chosen at run time | our cycle, each part's cat as wide as its declaration's weight (30 for Q102, the bound the paper states and samples); the coupling is drawn on the catalog's representative of the product as written |

The lowering is the option `block-frames` (with a layout and `cat-measure`; `Lower_fuse.match_block_frame`):
ppmc's quarter rotation (its `|Y+>` port, `M(P Z_y)`, `M(X_y)`, the frames, a negative one's frame `P`) whose
data factors are all on one block becomes a `frame clifford`; under a record guard (a fix-up) the frame is
under that guard. A quarter with factors on two blocks stays measured, through a relay when the port makes it
three blocks. Every `catmeasure` is then `via frame`. A verdict on such a listing is conditional on the
premise, listed in it with its source line: the audited figure is the one compiled without `block-frames`.

`compiler/test/cat_measure_pass.ml`, part 6, on `[[6,4,2]]` blocks: a CX inside a block becomes three frames,
one across two blocks keeps its two-block quarter (relayed) and turns its two single quarters into frames; the
printer and the reader agree, admission (A-F1) accepts the output and refuses a frame across two blocks; the
staged compiler lowers the frames to the premise and refuses them without it. At the logical level (each
statement an ideal measurement, the frames applied, a `frame clifford` as its rotation) both lowerings, with
and without `block-frames`, are the source on random states and paths of outcomes. A mutant with the frame's
sign reversed fails it.

