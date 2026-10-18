# Transversal logical gates at the `.qec` layer

Status: 2026-10-18. Stage 1 (transversal CX) implemented in OCaml and in Lean syntax; its Lean
semantics and template theorem pending (see "State of stage 1").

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

    transversal G F[e1] F[e2]        two blocks, G in {CX, CZ}; F[e2] is the target
    transversal G F[e]               one block,  G in {H, S, Sdg}            (stage 2)

`F[e]` is a block of family `F` (a data family or `LogicalAncilla`), the address form `extract` and
`measure` already use, without a logical index: the gate acts on the whole block, on every logical at
once. Both blocks of a two-block gate have the same code. The statement writes no record and reads
none. It is a unitary.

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

The compiler computes the images of every check and logical row under the layer and refuses a code
whose images are not the claimed ones (`Sysc_transversal`, beside the template checker C2, which
already certifies every emitted check and merge with the same stabilizer simulator). Lean states
the same as a theorem about the declared code (below).

## Where the statement comes from

The opt-in `.qppm → .qec` option `transversal-cx` lowers the CX pattern that `fuse-cx` recognises
(three `|Y+>` injections of `.qppm`, `QPPM_TO_QEC_PASSES.md` §8.11) to

    transversal CX F[c] F[t]
    extract F[c][0] rounds=r ... -> syndrome[..)   ;  extract F[t][0] rounds=r ... -> syndrome[..)
    decode rounds=r syndrome[..)

when control and target are blocks of one code that admits it; otherwise the pattern is lowered by
lattice surgery as before. `r` (default 1) is the number of syndrome-extraction rounds after the gate,
an option argument (`transversal-cx=R`); Zhou's architecture uses one round per gate. The pattern's
six records are internal to it and are not written.

## System stage

P2 expands `transversal CX A B` into one physical `CNOT` per qubit pair, `A[i] -> B[i]`, i < n. P4
puts a `route` before each, as before every two-qubit gate between patches (`local-rounds` exempts
only gates inside one planar patch): that route is where the blocks are brought together, on every
architecture. The syndrome rounds after it are the explicit `extract` statements, expanded by the
existing round helpers. The VM needs no new operation: it already checks `CNOT` and `route`, their
times, their services and exclusive use.

## Lean

- `QParamQEC.Syntax.Stmt` gains `transversal` (appended), with its reader and printer arms
  (`Compile/Artifact/ArtifactRead`, `ArtifactSurface`, the count line).
- `QecSemantics.stmt`: `conj U` with U the physical layer on the blocks' wires.
- The template theorem: for a declared CSS code, `U · E_pair = E_pair · CX̄` (each logical pair),
  from the signed CNOT conjugation (`SignedEncoderPrimitives.cnot_conjugation`), the tableau word
  lemma (`SignedEncoderTableau.word`) and the encoder transport (`EncodingIsometry.conjugation_transport`).

## Stages and gates

1. **CX.** Syntax, admission, `Sysc_transversal` certificate, P2 expansion, the `transversal-cx`
   option; tests: parse/print round trip, admission (CSS accepted, a non-CSS or signed code refused),
   the certificate against hand-computed images, an end-to-end CX program through `prepare_qec`,
   `qec_sys_staged` and the VM, and a control that lowers the same program by surgery. Lean syntax,
   reader, semantics arm and the template theorem.
2. **H, S, S†** with declared permutations, the same gates.
3. **Zhou2025**: the encoded stage with transversal Cliffords, the machine file, the listing and the
   VM verdict; what remains not representable is stated in the audit.

Non-goals: movement, distance or atom-transport timing (owner decision above); a transversal gate
between blocks of different codes.

## State of stage 1 (2026-10-18)

| Piece | State |
|---|---|
| `.qec` statement (`Qec_ast.Transversal`, printer, parser, count line) | Done. Blocks are **data blocks only** for now: a `LogicalAncilla` block is relocated by the loop depth it was bound at, which a block address does not carry (`Qec_operand_families` refuses one). |
| Certificate (`Sysc_transversal.admits`) | Done for CX and CZ with the identity pairing. Accepts CX on the rotated surface code (d = 3, 5) and the Steane code, CZ on the Steane code; refuses CZ on the surface code, CX on the five-qubit code, a code with a negated check and a code whose X̄ is declared wrongly (`compiler/test/transversal_gates.ml`). |
| P2 expansion (`Sysc_expand.expand_transversal`) | Done: `for i < n: CNOT A[i], B[i]`, each routed by P4. The legacy R2 refuses the statement. |
| Lowering (`--opt transversal-gates`, R1) | Done for a fused CX between logical 0 of two data blocks of one k = 1 code; anything else is lowered by surgery as before. R1 only (`Qec_lowering.r1_only`): the verified chain's Lean theorem does not cover it. |
| VM | No change. A transversal CX of the rotated surface code at d = 3 (two blocks, one round each after the gate, readouts) validates: peak 43 qubits, 104,750 ns, every protocol finding 0; the same program by surgery: 60 qubits, 216,175 ns. |
| Lean | `QParamQEC.Syntax.Stmt.transversal`; the reader (`ArtifactRead`), the printer and count line (`ArtifactSurface`), relocation (identity on data blocks), equality, metadata, scalar scope and the case analyses of the pass proofs. `QecSemantics.stmt` gives it the existing "outside the R1 fragment" answer, so no pass theorem claims a program that holds one. Pending: the conjugation semantics and the template theorem `U · E_pair = E_pair · CX̄`. |
