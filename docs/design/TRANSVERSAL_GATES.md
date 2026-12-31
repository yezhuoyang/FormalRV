# Transversal logical gates

[Documentation guide](../README.md) · [Covering blocks](COVER_ACCESS_PROPOSAL.md) ·
[Passes from `.qppm` to `.qec`](QPPM_TO_QEC_PASSES.md) ·
[Zhou 2025 audit](../../FormalRV/Audit/Zhou2025/README.md)

A transversal gate applies one layer of physical gates, one on each qubit or on each pair of corresponding
qubits, and thereby acts on the logical qubits of a code block. It needs no merge and one round of syndrome
extraction instead of `d`. Architectures that can bring two blocks together, such as neutral atoms, use it for
their Clifford gates. In `.qec` it is a statement for any code. The compiler computes, for the declared code,
whether the layer has the claimed logical action, and refuses the code if it has not. The first user is the
audit of Zhou et al. 2025.

## The statement

From `FormalRV/Audit/Zhou2025/Zhou2025.qec`:

```text
transversal CX LogicData[rv_database + a] LogicData[rv_database + b]
transversal XCX LogicData[rv_database + base + i] LogicalAncilla[i*3 + 1]
```

| Form | Gates | Blocks |
|---|---|---|
| `transversal G F[e1] F[e2]` | `CX`, `CZ`, `XCX` | two different blocks of one code; the first is the control |
| `transversal G F[e]` | `H`, `S`, `Sdg` | one block |

A block is a data block or a `LogicalAncilla` block. The gate acts on every logical qubit of the block at
once, so the address has no logical index. The statement is a unitary: it reads and writes no record. `XCX`
applies X to the second block when the first is in the state `|->`. A file that holds such statements prints
their number in its count line as `transversals: N`.

A third form lays a block over the support of logical rows of another code. It is described in
[COVER_ACCESS_PROPOSAL.md](COVER_ACCESS_PROPOSAL.md).

## When a code admits a gate

A code admits a gate if the physical layer maps the group of its checks to itself, and each logical operator
to the one that the logical gate gives, up to checks. Signs count.

| Gate | Condition | Codes |
|---|---|---|
| CX, qubit `i` with qubit `i` | CSS code with positive checks and logical rows | surface code, Steane code |
| CZ, qubit `i` with qubit `i` | the X and Z checks have the same supports | Steane code |
| CZ otherwise, and XCX | the code declares a transversal H and admits CX: H on one block, CX, the inverse of H | rotated surface code |
| H, S, Sdg | declared by the code | a row in the `codes:` block |

A code declares a single-block gate with its physical gates and, if the gate moves the code within the block,
the relabeling of the qubits. The transversal H of the rotated surface code of distance 3 is H on each qubit
followed by a quarter turn of the patch:

```text
    gate H layer H[0] H[1] H[2] H[3] H[4] H[5] H[6] H[7] H[8] relabel 2,5,8,1,4,7,0,3,6
```

The content of qubit `q` is afterwards labeled `relabel[q]`. The compiler attaches this gate to the built-in
rotated surface code when the option `transversal-gates` is on.

`Sysc_transversal.realise` (`compiler/lib/algebra/sysc_transversal.ml`) decides the condition. It conjugates
each check and logical row by the layer, with the signed row rules of the stabilizer simulator, and tests by
Gaussian elimination that the image lies in the check group times the expected logical operator. For CZ and
XCX through H it conjugates the exact list of physical gates that the next stage emits (`two_block_ops`), and
refuses the list if the last layer does not restore the layout. The computation concerns the declared code
alone, so it holds for every program that uses the code.

## The options

| Option of `prepare_qec` | What it lowers |
|---|---|
| `transversal-gates` | with `fuse-cx`, `fuse-cz`, `fuse-ccz` or `fuse-toffoli`: the gates below |
| `transversal-cx` | the CX of `transversal-gates` in the Lean-verified chain of passes, also under a layout |
| `transversal-s` | a quarter rotation about a logical Z, on a code that declares S or Sdg without a relabeling |
| `transversal-autoccz` | with `transversal-gates`: the couplings of an AutoCCZ state |
| `transversal-ghz` | with `transversal-gates` and `fuse-fanout`: a fan-out through a GHZ copy of the control |

`Rules1` implements all of them except `transversal-cx`; naming one of them selects `Rules1` instead of the
chain. They apply to blocks with one logical qubit. A pattern that has no certified transversal form keeps its
lattice surgery.

A fused CX or CZ becomes the statement and then syndrome rounds of both blocks:

```text
    transversal CX LogicData[rv_database + cin] LogicData[rv_database + a]
    extract ... rounds=1 ...
    decode rounds=1 ...
```

Each block gets one round for each physical layer that acts on it: one for a direct gate, three for the block
that carries H, CX and the inverse of H.

### The CCZ state through transversal gates

The surgery protocol couples a data qubit `a` to a block `x` of the CCZ state by measuring `P_a Z_x`, reads
`x` in X with outcome `s`, and applies the frame `P_a` if `s` is 1. Let U be the transversal gate that maps
`P_a Z_x` to `Z_x` and leaves `X_x` unchanged. Then the two measurements equal U, a Z and an X readout of `x`,
and the inverse of U. On `x` in an eigenstate of X the inverse of U is `P_a` to the power `s`, which cancels
the frame. Each port therefore becomes

```text
transversal CX  A[a] LogicalAncilla[x]       (P = Z: an operand of the CCZ)
transversal XCX A[t] LogicalAncilla[z]       (P = X: the target of a Toffoli)
measure Z[LogicalAncilla[x][0]] -> c[..)     (the destructive readout of the port)
```

without a readout in X and without the frame. The corrections of the surgery protocol stay: three CZ gates (CX
for the target of a Toffoli), each under an outcome and each transversal in turn, and the frames
`Z_c^(ma mb)`, `Z_b^(ma mc)`, `Z_a^(mb mc)`.

### Other patterns

- **Ports of rotations.** The identity above also couples the port of a `|Y+>` quarter rotation or of a T
  injection, for a Z or X axis. The X outcome of the port is then not written, so the rule applies only if
  nothing has written or kept that record. An axis with a Y factor keeps its surgery.
- **One control and two targets** (`fuse-cx-pair`): one transversal CX for each target.
- **A Z or X measurement of a data block that keeps the block:** a fresh port in `|0>`, CX or XCX into it, and
  its readout. The preparation rounds of the port are charged, so this is not cheaper than surgery. It serves
  architectures without surgery.
- **S:** a quarter rotation is S up to a phase, so with `transversal-s` it is the declared gate and one round.

## From `.qec` to `.sysprog`

`Expand_states.expand_transversal` emits the list of physical gates that was certified. A layer over the whole
block is a loop, and the scheduler puts a `route` before each two-qubit gate. This route stands for whatever
brings the blocks together on the machine, with the constant latency and the bandwidth of the machine file;
see [MachineSpectable.md](../../MachineSpectable.md). The rounds after the gate are the explicit `extract`
statements.

By default the trips of a layer run one after another. With `pipeline-loops` and `adaptive-pitch` the staged
compiler starts all of them at once if it can prove that they touch different qubits and the machine's
services admit it. `transversal-layers` supplies the fact that the two blocks of a gate share no qubit, also
where their addresses are symbolic. The resource VM checks the overlap itself in every case.

## How it is checked

| Test in `compiler/test` | What it checks |
|---|---|
| `transversal_gates.ml` | the codes that are admitted and refused, with wrong signs, wrong logical rows and wrong relabelings; the lowering with and without the option; the CCZ, Toffoli, port and GHZ identities on state vectors for every outcome, and that they fail if a frame is left out |
| `transversal_s.ml` | the S rule on a code that declares the gate |
| `transversal_cx_chain.ml` | that the chain with `transversal-cx` prints the file that `Rules1` prints with `transversal-gates` |
| `spacelike_transversal.ml` | Pauli frames that `pipeline-carry` moves past a transversal gate, against the stabilizer simulator |

## Limits

- **Lean.** `QParamQEC.Syntax.Stmt.transversal` is read, printed and relocated in Lean. The semantics of the
  `.qec` layer in Lean does not interpret it, so no compilation theorem covers a program that contains one.
  That the physical layer acts as the logical gate is computed by the OCaml certificate for each code, not
  proved in Lean.
- A single-block gate that moves the code within its block, such as H on the surface code, is certified and
  used inside CZ and XCX. As a statement of its own it is refused by the staged compiler
  (`is not expanded yet (it moves the block's layout)`), because the compiler does not track a changed layout
  from one statement to the next.
- S on the rotated surface code needs a fold in the middle of a syndrome round. The compiler does not have it,
  so S keeps its surgery on that code.
- Two whole blocks of different codes cannot be paired.
- One round after a gate is the assumption of the architectures that use it, with decoding across several
  gates. The compiler emits the rounds. That they suffice for the error rate is a premise of the paper, not a
  result here.
- The time and distance of a movement of atoms are not modeled apart from the route.
