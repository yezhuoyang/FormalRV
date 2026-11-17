# Transversal logical gates at the `.qec` layer

Status: 2026-10-18. Stage 1 (transversal CX), stage 2 (declared single-block gates, H̄ of the
rotated surface code, CZ through H̄) and stage 3 (LogicalAncilla blocks, XCX, the CCZ state and the
Toffoli through transversal gates) implemented in OCaml and in Lean syntax; their Lean semantics
and template theorem pending (see "State of stages 1 to 3").

Owner decisions (2026-10-18):
- A transversal logical gate is a **logical primitive of the `.qec` layer**, general for every code that
  admits it, not a paper-specific construct.
- **No machine movement model.** Atom movement, shuttling or any transport between the two blocks of a
  transversal gate is the existing routing system call (`route`, constant latency, routing bandwidth).
  No machine field for distance, acceleration or move time is added.
- Gate set: CX between two blocks first, through every layer; then single-block H, S, S† with a
  declared qubit permutation.

The first user is Zhou et al. 2025 (`FormalRV/Audit/Zhou2025`), whose architecture applies its
Cliffords transversally; any code whose transversal action is certified can use the primitive.

## What exists

- Lattice surgery is the only two-block logical gate: a fused CX is two merges through a helper block
  (`docs/design/QPPM_TO_QEC_PASSES.md` §8.11; R1 `lower_fused`; verified chain `Lower_fuse`,
  `Lower_alloc.fused_block`).
- Transversal single-block operations exist: the destructive readout (`measure P[F[b][l]] -> c[..)`)
  and the transversal `|+>` preparation; both expand at P2 into one physical operation per qubit
  (`sysc_expand.expand_measure`, `expand_prepare`) and re-encode.
- The system stage has physical two-qubit gates (`G2`, printed `CNOT`/`CZ`), routes inserted before
  every two-qubit gate (P4), round helpers for syndrome extraction, and a direct `extract` of a block
  outside a merge (parsed, admitted, expanded).

## The statement

    transversal G F[e1] F[e2]        two blocks, G in {CX, CZ, XCX}; F[e1] is the control
    transversal G F[e]               one block,  G in {H, S, Sdg}            (stage 2)

`F[e]` is a block of family `F` (a data family or `LogicalAncilla`), the address form `extract` and
`measure` already use, without a logical index: the gate acts on the whole block, on every logical at
once. Both blocks of a two-block gate have the same code. The statement writes no record and reads
none. It is a unitary. `XCX` is Stim's name for X on the target when the control is |->:
X̄c -> X̄c, Z̄c -> Z̄c X̄t, X̄t -> X̄t, Z̄t -> X̄c Z̄t.

A block is held as a factor naming only its family and patch (`Qec_ast.block_factor`: logical 0,
kind Z; Lean `LTarget`). A `LogicalAncilla` block keeps the loop depth it was bound at, so a gadget
body that a call or a loop relocates moves the statement with the block's own `alloc`
(`Qec_ast.shift_lanc`, Lean `LogicalRelocation.target`), as it moves every other use of the block.

The `.qec` file's count line gains `transversals: N`, printed only when N > 0, so every existing
`.qec` file prints as before.

## When a code admits a transversal gate

A code admits `transversal G` when the physical layer of G (on pairs of corresponding qubits, or on
each qubit through a permutation) maps the stabilizer group of the block (or of the two blocks) onto
itself and acts on the logical operators as a known logical gate.

- CX, identity pairing: every CSS code with positive check and logical rows. X-type checks and
  logicals of the control are copied onto the target, Z-type ones of the target onto the control:
  the logical action is CX from logical i of the control to logical i of the target, for every i.
- H, S, S† (stage 2): declared in the `codes:` block with the permutation they use, e.g. the surface
  code's fold-transversal gates; never assumed.
- CZ on a code without a direct CZ, and XCX: H̄ on one block (the target for CZ, the control for
  XCX), CX, H̄⁻¹ on it. The certificate conjugates the exact list of physical ops P2 emits
  (`Sysc_transversal.two_block_ops`): no qubit moves, the relabelling is tracked per code qubit,
  and the list is refused if H̄⁻¹ does not restore the layout.

The compiler computes the images of every check and logical row under the layer and refuses a code
whose images are not the claimed ones (`Sysc_transversal`, beside the template checker C2, which
already certifies every emitted check and merge with the same stabilizer simulator). Lean states
the same as a theorem about the declared code (below).

## Where the statement comes from

The opt-in `.qppm → .qec` option `transversal-gates` lowers the CX pattern that `fuse-cx` recognises
(three `|Y+>` injections of `.qppm`, `QPPM_TO_QEC_PASSES.md` §8.11), and the CZ pattern of `fuse-cz`,
to

    transversal CX F[c] F[t]
    extract F[c][0] rounds=r ... -> syndrome[..)   ;  extract F[t][0] rounds=r ... -> syndrome[..)
    decode rounds=r syndrome[..)

when control and target are blocks of one code that admits it; otherwise the pattern is lowered by
lattice surgery as before. `r` is the number of physical layers the block sees (1 for a direct gate,
3 for the target of CZ through H̄): Zhou's architecture runs one syndrome round per transversal
gate. The pattern's six records are internal to it and are not written.

## System stage

P2 emits the certified op list: for a direct gate one physical `CNOT` (or `CZ`) per qubit pair,
`A[i] -> B[i]`, i < n, as one loop; through H̄, the layer of H̄ (a loop when one gate covers the
block), the pairs (written out where the relabelling made them non-affine) and the inverse layer.
P4 puts a `route` before each two-qubit gate, as before every two-qubit gate between patches
(`local-rounds` exempts only gates inside one planar patch): that route is where the blocks are
brought together, on every architecture. The syndrome rounds after it are the explicit `extract`
statements, expanded by the existing round helpers. The VM needs no new operation: it already
checks `CNOT` and `route`, their times, their services and exclusive use.

A layer's loop runs its trips one after another by default. With `pipeline-loops,adaptive-pitch`
(the existing general optimisations) P6 proves that the trips touch disjoint qubits and runs every
trip at once (`every 0 ns`) when they fit the machine's services (`max_parallel_gates`, routing
bandwidth): a transversal layer then takes one route and one gate time, as on the architectures that
run it in parallel.

## The CCZ state through transversal gates

With `fuse-ccz` (or `fuse-toffoli`) and `transversal-gates`, R1 consumes a CCZ state through
transversal gates (`Rules1.transversal_ccz`). The surgery protocol couples each data operand to its
port x of the CCZ state by M(P_a Z_x), then reads x in X and applies the frame P_a^sx. That pair
equals U† M(X_x) M(Z_x) U for the transversal gate U with U (P_a Z_x) U† = Z_x and U X_x U† = X_x,
and U† on x in an X eigenstate s is P_a^s, which cancels the frame. So each port becomes

    transversal CX  A[a] LogicalAncilla[x]      (P = Z: a control, a CCZ operand)
    transversal XCX A[t] LogicalAncilla[z]      (P = X: the Toffoli target)
    measure Z[LogicalAncilla[x][0]] -> c[..)     (the destructive readout of the port)

with no X readout of the ports and no frame P_a^sx. The corrections are those of the surgery
protocol (CZ_bc^ma, CZ_ac^mb, CZ_ab^mc, for the Toffoli target CX; then Z_c^(ma mb), Z_b^(ma mc),
Z_a^(mb mc)), each fused gate lowered transversally in turn. Expanding the phase
(-1)^((a+ma)(b+mb)(c+mc)) gives exactly these corrections; the test checks the protocol against CCZ
and CCX on all 8 outcome branches as a state vector, and that it fails without the frame
Z_c^(ma mb). The data blocks take one syndrome round per physical layer (three for the Toffoli
target, which carries H̄); a port takes none: it is read out next, and its destructive readout
supplies its last syndrome. (An `extract` names its block by an address without a bound depth, so
a round of a `LogicalAncilla` block inside a relocated body would not move with it; R1 emits none.)
Applies when the operands are logical 0 of data blocks of the ports' k = 1 code and the code
realises CX (and XCX); otherwise the surgery protocol is used as before.

## Port couplings through transversal gates

The same identity serves every port of ppmc's injection idioms: a |Y+> quarter rotation and a |T>
injection (and so every item of a synthesized rotation word) couple their port x by M(P_f Z_x) -> r0,
read x in X -> r1 and apply P_f^r1 among their frames. With `transversal-gates`, R1 lowers that
window (`Rules1.transversal_port_window`, tried after the fusions, so a fused pattern keeps its own
lowering) to U and the Z readout of x into r0, U = CX(f -> x) for P = Z and XCX(f, x) for P = X; the
frame P_f^r1 is dropped with r1, the other frames follow. r1 is not written, so the rule applies only
when r1 has no writer in the unit yet and is not a kept register's: a later read is then refused by
name (`of_csite`), never served another value. A Y factor keeps its surgery (its U needs S̄, stage 4).
The test checks the identity on random states for every pair of outcomes, and that it fails without
the frame.

Two more surgery patterns have a transversal form under the option:
- a fused CX pair (one control, two targets, `fuse-cx-pair`) is one transversal CX per target;
- a nondestructive measurement of one Z or X factor f of a data block is a fresh port x in |0>,
  U (CX(f -> x) for Z, XCX(f, x) for X) and the Z readout of x (`Rules1.transversal_measurement`):
  U is its own inverse and maps Z_x to P_f Z_x, so the readout of x measures P_f and leaves f
  projected. The port's |0> takes the code's preparation rounds, so in the default timing model
  this is not cheaper than the surgery measurement it replaces; it is the measurement an
  architecture without lattice surgery performs.

The masked fan-out of `fuse-fanout` stays one multi-target surgery measurement: as transversal CX
from one control it would run its targets one after another on the shared control, where Zhou et
al. fan out through GHZ copies of the control (Sec. III.8), which is not implemented.

## Lean

- `QParamQEC.Syntax.Stmt` gains `transversal` (appended), with its reader and printer arms
  (`Compile/Artifact/ArtifactRead`, `ArtifactSurface`, the count line).
- `QecSemantics.stmt`: `conj U` with U the physical layer on the blocks' wires.
- The template theorem: for a declared CSS code, `U · E_pair = E_pair · CX̄` (each logical pair),
  from the signed CNOT conjugation (`SignedEncoderPrimitives.cnot_conjugation`), the tableau word
  lemma (`SignedEncoderTableau.word`) and the encoder transport (`EncodingIsometry.conjugation_transport`).

## Stages and gates

Owner decisions on the single-block gates (2026-10-18):
- **H on the surface code: the compiler tracks the layout.** H̄ is H on every data qubit followed by
  a relabelling π (for the rotated surface code, the π/2 patch rotation (r, c) -> (c, d-1-r), as
  in arXiv:2412.01391, Fig. 1). The compiler tracks, per block and program point, which physical
  qubit holds which code qubit; later rounds, readouts and gates on the block use that map; the
  atoms' move is the `route` before the layer. A layout that depends on a loop trip is refused.
- **S on the rotated surface code: the mid-round fold** of arXiv:2412.01391 (Fig. 2): after the
  first CNOT layers of one SE round, S and S† alternating on the diagonal and CZ on each pair
  mirrored across it, over data and measure qubits, then the rest of the round. A code declares
  such an in-round gate; its certificate simulates the whole round, measure qubits and boundaries
  included. Zhou et al. assume this S (Sec. II.4: H and S "permutation-transversal and
  fold-transversal").

Order, by what the arithmetic of Zhou2025 needs (its Cliffords are CX, CZ fixups and readouts; the
rotation-synthesis words act on Pauli frames, not on data blocks):
1. **CX** (done, below).
2. **H and CZ** (done, below, except the standalone H). The certificate takes a layer of physical gates with a relabelling; a code declares
   its single-block gates in its `codes:` block (the built-in rotated surface code's H̄ is attached by
   `transversal-gates`, so stored stages print as before). `transversal CZ A B` on a code without a
   direct CZ is H̄ on B, CX, H̄⁻¹ on B, the layout restored within the statement; a standalone H
   with layout tracking follows.
3. **Blocks of `LogicalAncilla`** in transversal statements, XCX, and the CCZ state and the
   Toffoli through transversal gates (done, above): Zhou's adder and lookups. The GHZ fan-out of
   Zhou's lookup (Sec. III.8) and `pipeline-carry` on transversal statements follow.
4. **S**, the mid-round fold.
5. **Zhou2025**: the encoded stage with transversal Cliffords, the machine file, the listing and the
   VM verdict; what remains not representable is stated in the audit.

Each stage has its tests: the certificate against hand-computed images and refusals, the expansion
and the lowering with and without the option, and an end-to-end program through `prepare_qec`,
`qec_sys_staged` and the VM with a surgery control.

Non-goals: movement, distance or atom-transport timing (owner decision above); a transversal gate
between two whole blocks of different codes.

## A block and logical rows of another code

`transversal CX F[e] X[G[b][j]] ..` and `transversal CX Z[G[b][j]] .. F[e]` pair a block, the cover,
with the support of a product of logical rows of a block of another code: one CNOT a pair, the
cover the control for X rows and the target for Z rows. The certificate is this note's, on that
pairing (`Sysc_transversal.realise_cover`); the statement, its fresh blocks `LogicalAncilla@CODE`,
its lowerings (`cover-gates`) and its tests are in
[COVER_ACCESS_PROPOSAL.md](COVER_ACCESS_PROPOSAL.md).

`transversal CX F[e] PROD v from lo to hi if mask . X[G[b][j]]` lays the cover over the union of the
supports of a family of X rows of one block, the family written as a merge writes one. Covering qubit
`i` is paired with the `i`-th qubit of the union, whatever the masks; the CNOT of a pair runs when an
odd number of the rows with mask 1 hold its data qubit, so the layer is the CX from the cover onto the
product of the selected rows. The certificate is taken row by row on that pairing
(`Sysc_transversal.realise_cover_union`): the layer of a selection is the product of its rows' layers.
Lowering: `cover-fanout`.

## State of stages 1 to 3 (2026-10-18)

| Piece | State |
|---|---|
| `.qec` statement (`Qec_ast.Transversal`, printer, parser, count line) | Done for CX, CZ, XCX (two blocks) and H, S, Sdg (one block). Blocks are factors (`block_factor`): data blocks and `LogicalAncilla` blocks, the latter relocated with their own `alloc` by the depth they were bound at (`shift_lanc`; the surgery-window pass's relocations too). Admission checks their families as every factor's (`Qec_operand_families`). |
| Code gate declarations (stage 2) | A `codes:` block may declare single-block gates, one row each: `gate H layer H[0] ... H[8] relabel 2,5,8,1,4,7,0,3,6` (the physical ops, then the content of qubit q is labelled `relabel[q]`). `Code.tgate`, parsed with arity, range and permutation checks (`Qppm_parse`), printed only when declared (`Qec_print`), read and printed byte-identically in Lean (`QParamQEC.Syntax.CodeGate`, `ArtifactRead`, `ArtifactSurface`). With `transversal-gates`, `prepare_qec` attaches the built-in rotated surface code's H̄ (`Code.with_builtin_tgates`): H on every qubit, then the π/2 rotation (r, c) -> (c, d-1-r); a stored stage without the option prints as before. |
| Certificate (`Sysc_transversal.realise`) | CX and CZ with the identity pairing (`Direct`); a declared H, S or S† on its logical action, sign included (`Declared`); CZ without a direct CZ, and XCX, through H̄ on the target or the control (`Via_h (side, h)`), certified on the exact op list P2 emits (`two_block_ops`). Accepted: CX on the rotated surface code (d = 3, 5) and the Steane code, CZ on the Steane code, H̄ of the rotated surface code at d = 3, 5, 7 (both rotations), CZ and XCX through it, Steane's S on every qubit as its S̄†, its XCX through H on every qubit. Refused: CZ on the surface code without H̄, CX on the five-qubit code, a negated check, a wrongly declared X̄, the transpose and H without a move as H̄ (and as the H̄ of an XCX), an identity declared as H̄, the data-only diagonal fold as S (the rotated code's S is the mid-round fold, stage 4), S on every Steane qubit as S̄, an undeclared gate. Memoised by the code value. |
| P2 expansion (`Sysc_expand.expand_transversal`) | The certified op list, uniform layers as loops, each two-qubit gate routed by P4; a single-block statement is refused ("not expanded yet"); the legacy R2 refuses the statement. |
| Lowering (`--opt transversal-gates`, R1 only: `Qec_lowering.r1_only`, the verified chain's Lean theorem does not cover it) | A fused CX or CZ between logical 0 of two data blocks of one k = 1 code (one round per physical layer of each block); the CCZ state of `fuse-ccz` and the Toffoli of `fuse-toffoli` (above: CX or XCX into each port, its Z readout, the corrections transversal in turn); the port of a Z or X quarter rotation or T injection (`transversal_port_window`); a fused CX pair; a nondestructive Z or X measurement of one data factor (`transversal_measurement`). Anything else is lowered by surgery as before. On Zhou2025's logical stage (GE2021's recipe without `pipeline-carry` and `autoccz`), 39 transversal CX, 10 CZ and 6 XCX are emitted and 5 merges remain: the masked fan-outs of `cPrepMasked` and `unaryQROMSegCoh` (two merges each) and one Y-axis synthesis item. |
| VM | No change. At d = 3, by default (serial layer trips) / with `pipeline-loops,adaptive-pitch` (every trip of a layer at once), each program ending in nondestructive Z measurements of its data blocks: transversal CX 68 qubits, 146,700 / 121,500 ns (surgery 60 qubits, 216,175 / 211,375 ns); transversal CZ through H̄ 68 qubits, 152,200 / 135,000 ns (surgery the same as CX's); one Toffoli through a CCZ state, two transversal CX, one XCX and the transversal corrections, 702 qubits (the factory's workspace), 495,200 / 435,600 ns (surgery 703 qubits, 846,675 / 832,275 ns). With the measurements by surgery instead, the transversal CX program took 43 qubits and 104,750 / 94,050 ns: each |0> port costs its preparation rounds. Every protocol finding 0. |
| Lean | `QParamQEC.Syntax.Stmt.transversal` with an `LTarget` of blocks; the reader (`ArtifactRead`), the printer and count line (`ArtifactSurface`), relocation (`LogicalRelocation.target`, as every factor), equality, metadata, scalar scope and the case analyses of the pass proofs. `QecSemantics.stmt` gives it the existing "outside the R1 fragment" answer, so no pass theorem claims a program that holds one. Pending: the conjugation semantics and the template theorem `U · E_pair = E_pair · CX̄`. |
