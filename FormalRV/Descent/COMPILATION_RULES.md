# Rules of the direct compiler from circuits to PPM

The direct compiler translates a circuit program (`Circ`) into a program of Pauli-product measurements
(`PPMProg`) in two steps: circuit to Pauli rotations, and rotations to measurements. This document lists the
rules with the Lean lemma for each, and says what is proved about the inverse QFT and the full algorithm. The
definitions are in [PPMCompile.lean](PPMCompile.lean). The source program is
[the order-finding program](../Shor/Program/SHOR_PROGRAM.md). The compiler chain that corresponds to the OCaml
compiler is a different one, described in [Passes](Passes/README.md).

## Preparation: from `Circ` to a smaller `Circ`

The rules of the next section refuse calls, quantum control and named unitaries. Separate functions remove
them first.

| Function | Removes | File | Theorem |
|---|---|---|---|
| `Circ.expand` | `call` | [CallInv.lean](CallInv.lean) | `shorProgram_expand9_noCall`: 9 levels remove every call of `shorProgram` |
| `Circ.elimCtrl` | `ctrl` | [CtrlElim.lean](CtrlElim.lean) | `elimCtrl_applyNat`: same action, and the ancilla returns to 0, for one level of control |
| `expandPrims` | `prim` stages that have a body | [Prims.lean](Prims.lean) | see [the last section](#the-quantum-stages-of-shors-algorithm) |

A Toffoli gate with one more control has no counterpart among the gates, so `elimCtrl` uses an ancilla that
starts at 0:

```
ctrl c (CCX a b t)  =  CCX c a anc ; CCX anc b t ; CCX c a anc
```

The third gate returns the ancilla to 0. One ancilla is therefore enough for a whole body, loops included, and
one more is needed for each deeper level of control. `elimCtrl` refuses a control around an `embed`
(`elimCtrl_embed_eq_none`), because the wire of the control can lie outside the embedded register.

## Step 1: from `Circ` to rotations (`Circ.rots?`)

`Γ ⊢ c ⇝⟨off⟩ rs` means: with the parameter values `Γ` and the qubit offset `off`, the program `c` compiles to
the list of rotations `rs`. `⟦e⟧` is the value of the expression `e`.

| Lemma | Program | Result | Condition |
|---|---|---|---|
| `S_Skip` | `skip` | `[]` | |
| `S_X` | `X q` | `gateRots (X (off+⟦q⟧))` | |
| `S_CX` | `CX a b` | `gateRots (CX (off+⟦a⟧) (off+⟦b⟧))` | |
| `S_CCX` | `CCX a b c` | `gateRots (CCX (off+⟦a⟧) (off+⟦b⟧) (off+⟦c⟧))` | |
| `S_Seq` | `a ⨾ b` | `rs ++ ss` | `Γ ⊢ a ⇝⟨off⟩ rs` and `Γ ⊢ b ⇝⟨off⟩ ss` |
| `S_Embed` | `embed o b` | `rs` | `Γ ⊢ b ⇝⟨off+⟦o⟧⟩ rs` |
| `S_Ite` | `ite p a b` | result of the selected branch | the selected branch compiles |
| `S_ForRange` | `for v in lo ..< hi do b` | the results of the trips, joined in order | trip `k` compiles with `v = ⟦lo⟧+k` |

`S_ForRangeH` and `S_ForRangeDown` are the rules of the other two loops: the same range joined from the other
end, and a descending range. `S_H`, `S_Rz`, `S_Measure`, `S_Cif`, `S_CifPar`, `S_Prim` and `S_Call` state that
the constructor is refused. There is no rule for `ctrl`. The final theorem `soundAt` has the hypothesis
`c.ctrlFree = true`.

`gateRots` ([GateBridge.lean](../PauliRotation/Compiler/GateBridge.lean)) is the dictionary for the gates. It
is the only place where non-Clifford rotations appear:

| Gate | Rotations | T count |
|---|---|---:|
| `X q` | `+π/2` about `X[q]` | 0 |
| `CX c t` | `+π/4` about `Z[c]X[t]`, `−π/4` about `Z[c]`, `−π/4` about `X[t]` | 0 |
| `CCX a b t` | `H` on `t`, CCZ on the sorted wires, `H` on `t` | 7 |

`H q` is three rotations by `+π/4` about `Z[q]`, `X[q]`, `Z[q]` (`hGate`). CCZ is seven rotations by `±π/8`
about the products of `Z` on its three wires (`cczGate`). The sign is minus for the three products of two
wires.

## Step 2: from rotations to measurements (`lowerRot`, `lowerFlat`)

`a` is the next free ancilla, `s` the next free outcome slot, and `P` the axis of the rotation.

| Rotation | Output | Ancillas | Slots |
|---|---|---:|---:|
| `±π` | nothing (global phase) | 0 | 0 |
| `±π/2` | `frame P` | 0 | 0 |
| `±π/4` | measure `P·Z[a]` into `s`; measure `X[a]` into `s+1`; apply `P` if `s ⊕ s+1 = 1`; for the minus sign also `frame P` | 1 | 2 |
| `±π/8` | T state on `a`; measure `P·Z[a]` into `s`; measure `Y[a]` if `s = 1`, else `X[a]`, into `s+1`; apply `P` if `s+1 = 1` (plus sign) or `s ⊕ s+1 = 1` (minus sign) | 1 | 2 |

`lowerFlat` handles a list by adding the ancillas and slots of each rotation to the counters. The basis of the
second measurement of a `π/8` rotation depends on the first outcome (`measureSel`). This is the only adaptive
measurement, and it is needed because the two outcomes differ by a `π/4` rotation, which a Pauli correction
cannot repair.

## What is proved about a control-free program

- `soundAt`: `Circ.rots?` gives the rotations of the gate list that `Circ.toGate?` gives.
- `toPPM?_denote`: on every sequence of measurement outcomes, the PPM program acts as the gate list, up to an
  explicit scalar and a global phase. It follows from `lowerGate_denote`
  ([GadgetLowering.lean](../PauliRotation/Compiler/ToPPM/GadgetLowering.lean)), which rests on
  `lowerFlat_denote` ([Induction.lean](../PauliRotation/Compiler/ToPPM/Induction.lean)).
- `toPPM?_magicT`: the number of T states of the PPM program equals the T count of the gate list.
- `toPPMSym_elab` ([Parametric.lean](Parametric.lean)): the parametric compiler `Circ.toPPMSym`, which keeps
  parameters and loops, gives the same program after elaboration.

As an example, the modular multiplier `shorArith` with `bits = 2`, `N = 3`, `a = ainv = 2` has the T count
448. A `#guard` in PPMCompile.lean checks this number.

## The quantum stages of Shor's algorithm

`qpeRots k oracle` ([QFTLadder.lean](../PauliRotation/Compiler/QFTLadder.lean)) is the list of rotations of
the full algorithm:

```
hLayerRots k  ++  oracle  ++  aqft2Rots k
```

`aqft2Rots` is the banded inverse QFT with cutoff 2: it keeps the Hadamard gates and the controlled rotations
between neighboring qubits, and drops the smaller ones. Its T count is `3·(k−1)` (`aqft2Schedule_countPi8`).
The kept angles are exact in the rotation language. `QFTinv_rung_not_representable` proves that the angle
needed at distance 2 or more is not one of its four angles.

| Statement | Lean |
|---|---|
| For an oracle given as a gate list, the PPM program of `qpeRots` acts as the matrix of the banded circuit on every sequence of outcomes | `lowerShorQPE_denote` |
| Dropping one phase rotation by `θ` costs at most `\|θ\|`, and the dropped angles of one ladder add up to at most `2π/2^c` | `dropRotationError_le`, `aqft_ladder_error_budget` |
| One ladder with cutoff `c` is within `2π/2^c` of the ladder without cutoff, in operator norm | `compileLadder_error_le_tail` |
| `bandedIQFT`, a circuit in the gate language with `uc_eval` semantics, has the matrix of the banded rotations, up to bit reversal and a scalar | `bandedIQFT_dictionary` |
| The exact inverse QFT `QFTinv` has the matrix of an explicit rotation list with smaller angles, up to bit reversal and a scalar | `uc_eval_QFTinv_eq_exactIQFT` |
| On a basis state, the measurement of the phase register reads its wires, sets them to 0 and leaves the other wires unchanged | `measurePhasePPM_denote_basis` |

## Limits

- No theorem bounds the distance between the whole banded inverse QFT (`aqft2Rots`) and `QFTinv`. The error
  bound above is for one ladder.
- The direct compiler does not compile `shorProgram` as a whole. `shorProgram_expandPrims_rotsH?_none` proves
  the refusal. `lowerShorQPE_denote` takes the controlled arithmetic as a gate list.
- No theorem of this folder derives a success probability of the algorithm from the PPM program of the direct
  compiler.
- The output of `Circ.toPPM?` is one program for each choice of the parameters. The multiplier has `112·bits²`
  T gates when no addend `a·2^w mod N` is 0, and each `CCX` becomes 46 statements, so only small parameters
  are practical. The parametric output does not grow ([SHOR_PPM_PROGRAM.md](SHOR_PPM_PROGRAM.md)).
