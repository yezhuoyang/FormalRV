# Specifications of the standard gadgets

This document gives the specification of each constructor of `Circ` and of the gadgets that Shor's algorithm
is built from, in the form `W`, `S`, `A`, `R`, `N` of [SPEC_NORM.md](SPEC_NORM.md). The Lean files cite the
sections by their labels. The line **Lean** names the theorems that prove the specification on the canonical
path of [CANONICAL.md](CANONICAL.md), and states what is not proved. All statements hold for every value of
the parameters.

References of the form `main.tex:485` are lines of the source of Gidney and Ekerå, *How to factor 2048 bit RSA
integers in 8 hours using 20 million noisy qubits* (arXiv:1905.09749). A gadget without such a line is
internal.

| Labels | Subject | Lean file |
|---|---|---|
| A1–A3 | `skip`, `seq`, `X`, `CX`, `CCX` | [ExA_Reversible.lean](ExA_Reversible.lean) |
| B1, B2 | Hadamard layer, phase ladder | [Ex1_ParallelH.lean](Ex1_ParallelH.lean), [ExB_HPhase.lean](ExB_HPhase.lean) |
| C1 | measurement and classical control | [Examples/MeasAdder](../Examples/MeasAdder/GadgetSpec.lean) |
| D1, D2 | `ctrl`, `embed`, `ite` | [Elab.lean](Elab.lean), [EmbedIsAMap.lean](EmbedIsAMap.lean) |
| E1 | loops | [ExE_Loops.lean](ExE_Loops.lean) |
| F1–F3 | `call`, inversion, `prim` | [Elab.lean](Elab.lean) |
| G1 | nested loops around a borrowing call | [ExG_NestedShape.lean](ExG_NestedShape.lean) |
| H1 | quantum Fourier transform | [ExH_QFT.lean](ExH_QFT.lean) |
| I1 | ripple-carry adder | [CorpusArithCuccaro.lean](../Arithmetic/Corpus/CorpusArithCuccaro.lean) |
| J1, K1 | modular multiplication and exponentiation | [ExJK_ModExp.lean](ExJK_ModExp.lean) |
| §1–§5 | complete programs | [Examples](../Examples/README.md) |

## Constructors

### A1. `skip`: the empty circuit

- **W.** none.
- **S.** the identity on every state, at every `dim`.
- **A.** none borrowed.
- **R.** count: 0 | depth: 0 | space: 0.
- **N.** moves: nothing. The unit laws of A2 give this specification its content.
- **Lean.** `skip_S`, `skip_R_count`, `skip_R_depth`, `skip_N_pair`.

### A2. `seq`: composition

- **W.** both operands lower.
- **S.** `U(a ⨾ b) = U(b) · U(a)`. `skip ⨾ a` and `a ⨾ skip` act as `a`; they are not equal to `a` as terms.
- **A.** clean if both operands are.
- **R.** count: the sum | depth: at most the sum | space: the union of the wires. The depth is the sum when
  the last operation of `a` and the first of `b` share a wire. A common wire alone is not enough: "equality if
  and only if the supports meet" is false (`depth_meet_but_strictly_less`).
- **N.** moves: `X q ⨾ X q` is the identity and `X q` is not | false at: the unit law read as an equation of
  terms.
- **Lean.** `seq_S`, `seq_skip_left_S`, `seq_skip_right_S`, `seq_R_count`, `circDepth?_seq_le`,
  `circDepth?_seq_eq_of_meet`, `circDepth?_seq_lt_of_disjoint`, `seq_R_space`.

### A3. `X`, `CX`, `CCX`: the reversible gates

- **W.** every wire is below `dim`; `CX a b` needs `a ≠ b`; `CCX a b c` needs three distinct wires. `CX q q`
  resets the wire and is not its own inverse, although `Circ.reverseOk` accepts it.
- **S.** `X q`: `|x⟩ ↦ |x ⊕ e_q⟩`. `CX a b`: `|x⟩ ↦ |x ⊕ x_a·e_b⟩`. `CCX a b c`:
  `|x⟩ ↦ |x ⊕ (x_a ∧ x_b)·e_c⟩`.
- **A.** none borrowed.
- **R.** count: 1 Clifford for `X` and `CX`, 1 Toffoli for `CCX` | depth: 1 | space: 1, 2 and 3 wires.
- **N.** moves: `|0⟩` to `|1⟩` under `X` | false at: `CX` with `a = b`.
- **Lean.** `X_S`, `CX_S`, `CCX_S`, their `_R_count`, `_R_depth` and `_R_space`, `CX_N_false_at_self`,
  `CX_self_resets`, `CX_self_not_involutive`, `reverseOk_CX_self`.

### B1. `hLayer base n`: a Hadamard gate on each of `n` wires

- **W.** `base + n ≤ dim`.
- **S.** `|0…0⟩` on `[base, base+n)` goes to `2^(−n/2) Σ_x |x⟩`. General:
  `H^⊗n |x⟩ = 2^(−n/2) Σ_y (−1)^(x·y) |y⟩`.
- **A.** none borrowed.
- **R.** count: exactly `n` Hadamard, 0 others | depth: 1, because the wires `base+i` are pairwise disjoint |
  space: `n` qubits, no reuse.
- **N.** moves: `|0…0⟩`, to a state of support `2^n` | false at: `n = 0`, where the gadget is `skip`.
- **Paper.** `main.tex:485`: "The two exponent registers are initialized to uniform superpositions".
- **Lean.** `hLayer_uniform_superposition`, `hLayer_R_count`, `hLayer_R_depth`, `hLayer_A_and_space`. The
  general formula is not proved; the theorem is the case `x = 0`.

### B2. `Rz` and the phase ladder

- **W.** the target wire is below `dim`.
- **S.** `Rz θ q`: `|x⟩ ↦ e^(iθ·x_q)|x⟩`. `n` rotations on one wire apply the product of their phases. In the
  language the angle is given by an index: `Rz q k` has the angle −π/2^k, so every angle is a dyadic multiple
  of π.
- **A.** none borrowed.
- **R.** count: `n` rotations when every index is at least 3; index 0 and 1 count as Clifford gates and index
  2 as a T gate | depth: `n`, because all gates share one wire | space: 1 wire.
- **N.** moves: `|1⟩` to `e^(iθ)|1⟩`, not the identity for `θ ∉ 2πℤ` | false at: `θ = 0`.
- **Paper.** `main.tex:530`, the phase shifts of the Fourier transform.
- **Lean.** `rzLadder_S`, `rzChainU_on_basis`, `rzLadder_R_count`, `rzLadderCost_rot`, `rzLadderCost_cliff`,
  `rzLadder_R_depth`, `rzLadder_N_not_identity`, `rzLadder_N_false_at_zero_angle`. The phase is visible on
  kets and superpositions only: on a basis state the density matrix does not change (`rzLadder_S_density`).

### C1. `measure` and `cif`: measurement-based uncomputation

- **W.** the ancilla is outside the data; the record wire is a wire of its own that starts at `|0⟩`. The
  classical register lives on wires of the target (step 2 of [CANONICAL.md](CANONICAL.md)).
- **S.** the data register is unchanged and the ancilla goes to `|0⟩`. This holds for a measurement in the X
  basis with a phase correction. It fails for the release `Circ.mz`, a measurement in the Z basis: on an
  ancilla that carries a function of the data it measures the data.
- **A.** the ancilla returns to `|0⟩` on both outcomes.
- **R.** count: 1 measurement and the controlled Clifford gates | depth: 1 measurement | space: 1 ancilla,
  free for reuse. The release needs fewer Toffoli gates than the reversed computation.
- **N.** moves: a dirty ancilla to `|0⟩` | false at: `Circ.mz` as the release of an entangled ancilla.
- **Paper.** `main.tex:595`.
- **Lean.** Proved where the construct is used: the releases of the measured adder (§3) and of the table
  lookup (§4), whose older Z-basis form is refuted by `lookupS_fails_at_the_old_lowering`.

### D1. `ctrl`

- **W.** the control is outside the support of the body. If the body is a loop, the control index must not
  mention the loop variable.
- **S.** `ctrl c U = |0⟩⟨0|_c ⊗ I + |1⟩⟨1|_c ⊗ U`.
- **A.** clean if `U` is.
- **R.** count: larger than that of `U` in the expensive gates; a controlled `CX` is a `CCX`
  (`costN?_ctrl_CCX` for a controlled Toffoli) | depth: at least that of `U` | space: one more wire.
- **N.** moves: acts as `U` for `c = |1⟩`, as the identity for `c = |0⟩` | false at: `ctrl q (X q)`.
- **Lean.** `elab_ctrl`, `lower_ctrl_of_fresh`, `c_eval_control?_eq`.

### D2. `embed` and `ite`

- **W.** the shifted wires fit in `dim`; the predicate of `ite` depends on parameters only.
- **S.** `embed o b` acts as `b` with each wire shifted by `o`. It does not shift record indices. `ite p a b`
  is resolved during elaboration and does not reach the circuit.
- **A.** clean if the body is.
- **R.** `embed` costs what its body costs; `ite` costs what the chosen branch costs.
- **N.** moves: `embed 5 (X 0)` touches wire 5 and not wire 0 | false at: an offset beyond `dim`.
- **Lean.** `embed_is_a_wire_map`, `embed_place_cost`, `elab_ite_true`, `elab_ite_false`.

### E1. `forRange`, `forRangeH`, `forRangeDown`

- **W.** the bound is a name in scope. An unbound name has the value 0, and the loop elaborates to `skip`
  without an error. The loop variable differs from every parameter that the body uses.
- **S.** the composition of the bodies over the index range. `forRange` and `forRangeH` differ in the
  association of `seq`: they are different terms (`unrollAsc_ne_unrollHead`) with the same channel and the
  same unitary.
- **A.** clean if the body is, and if no trip uses the ancilla of another trip before it is released.
- **R.** count: the sum over the trips, `n` times the body when its cost does not depend on the index | depth:
  that of the body if the supports are pairwise disjoint (as in B1), `n` times it if all trips share a wire
  (as in I1) | space: the union over the trips.
- **N.** moves: one trip is not `skip` | false at: `n = 0`.
- **Lean.** `forRangeH_same_channel`, `forRangeH_same_unitary`, `costSym_forRange_eq_forRangeH`,
  `circLayerDepth_forRangeH_eq`, `elab_forRangeDown_as_unrollAsc`, `hBand_depth_one`,
  `sameWire_ladder_depth_n`.

### F1. `call`

- **W.** three conditions: no argument mentions a loop variable of the called body; the number of arguments
  equals the number of parameters (the arguments are paired by `zip`, which truncates); the name is defined,
  because an unknown name elaborates to itself. `Circ.callsWellFormed` computes the check of the arity;
  elaboration does not call it.
- **S.** `call f args` elaborates to the elaborated body of `f` with the arguments for the parameters.
- **A.** clean if the called gadget is.
- **R.** the cost of the substituted body.
- **N.** moves: a call is not `skip` | false at: a call with one argument to a gadget with two parameters,
  which takes the missing value from the environment of the caller.
- **Lean.** `elab_call`, `elab_call_placed`, `elab_call_unknown`.

### F2. Inversion

- **W.** the body is in the reversible fragment and its gates have distinct wires (A3).
- **S.** the reversed gadget followed by the gadget acts as the identity. In a program this is `uncompute`, a
  call whose marked name asks for the reversed body (`Circ.callRev`).
- **A.** clean if the gadget is.
- **R.** the same counts as the gadget.
- **N.** moves: the gadget alone is not the identity | false at: `CX q q`.
- **Lean.** `elab_callRev`, and `cost_reverse` in [CostAlgebra.lean](../QParamSpec/Basis/CostAlgebra.lean) for
  the counts. No theorem states `S` for an arbitrary reversible body.

### F3. `prim`: a named unitary

- **W.** the name is defined in a dictionary of unitaries.
- **S.** the named unitary. `Circ.toBaseCom` refuses `prim`, so the canonical path cannot state this.
- **A, R.** per name.
- **N.** false at: an unknown name.
- **Lean.** `lower_prim_never` in [LoweringDomain.lean](../QParamSpec/LoweringDomain.lean). Programs define
  their gadgets as circuits instead.

### G1. A nested gadget with a borrowed ancilla

An outer loop of `m` trips and an inner loop of `k` trips around a call that borrows and returns one ancilla,
all inside an `embed`.

- **W.** the three conditions of F1, the condition of E1 on both loop variables, and an ancilla outside the
  data.
- **S.** the composition over both loops, given the action of the inner gadget.
- **A.** the ancilla is `|0⟩` after every trip.
- **R.** count: outer · inner · body | depth: per E1 | space: the ancilla is reused, so the number of qubits
  is not multiplied by the number of trips.
- **N.** moves: the composite is not `skip` | false at: an ancilla that aliases the data band, where `A` fails
  while `S` still appears to hold, the defect that no proof about values detects.
- **Lean.** `nested_S`, `nested_A`, `nested_R_count`, `nested_R_space` (from `nodup_eraseDups` and
  `footprint_nodup`), `nested_R_depth`, `nested_N_false_at_alias`.

## Gadgets of Shor's algorithm

### H1. `QFT_n` and `IQFT_n`

- **W.** the register fits in `dim`; `n ≥ 1`.
- **S.** `|x⟩ ↦ 2^(−n/2) Σ_y e^(2πi·xy/2ⁿ)|y⟩`, and `IQFT_n ∘ QFT_n = id`. The gadget without swaps realizes
  the transform up to bit reversal, and the specification must say so.
- **A.** none borrowed.
- **R.** count: n H + n(n−1)/2 controlled phase rotations | depth: `n(n+1)/2` for the gates in program order;
  `O(n)` needs a schedule that reorders the commuting phases | space: `n`, no reuse.
- **N.** moves: `|0…0⟩`, to the uniform superposition | false at: `n = 2` without the bit reversal.
- **Paper.** `main.tex:533`: the analysis assumes an ideal transform.
- **Lean.** `qft_S` for the inverse transform, `qft_A`, `qft_R_count`, `qft_R_depth_closed`,
  `qft_N_bitRev_required`. The identity `IQFT_n ∘ QFT_n = id` is not proved for programs: reversal keeps the
  sign of a phase (`inv_does_not_conjugate_Rz`), so `Circ` does not obtain the forward transform from the
  inverse one.

### I1. Ripple-carry adder (Cuccaro)

- **W.** the two operands and the carry ancilla are disjoint; the operands have equal width.
- **S.** `|a⟩|b⟩ ↦ |a⟩|a + b mod 2^n⟩`.
- **A.** the carry ancilla returns to `|0⟩`.
- **R.** count: `2n` Toffoli | depth: linear in `n`, because each carry needs the one before it | space:
  `2n + O(1)`.
- **N.** moves: `a = 1, b = 0` to `b = 1` | false at: overlapping operands.
- **Paper.** `main.tex:519`.
- **Lean.** `ccAdder_correct`, which proves `S` and `A` from the parsed specification of the program.

### J1. Controlled modular multiplication

- **W.** `gcd(a, N) = 1`; the value `x` is below `N`; the workspace is disjoint from both registers.
- **S.** `|c⟩|x⟩ ↦ |c⟩|x · a^c mod N⟩`.
- **A.** the workspace returns to `|0⟩`.
- **R.** count: `O(n)` modular additions, `O(n²)` Toffoli | depth: `O(n²)` | space: a constant multiple of
  `n`.
- **N.** moves: `c = 1, x = 1` to `a` | false at: `gcd(a, N) ≠ 1`, where the map is not injective.
- **Paper.** `main.tex:511`.
- **Lean.** On numbers: `ctrlMul_left_inverse`, `ctrlMulVal_moves`, `ctrlMul_not_injective_of_common_divisor`.
  For the circuit see `modMulMCP_toGate` in [SHOR_PROGRAM.md](../Shor/Program/SHOR_PROGRAM.md).

### K1. Modular exponentiation

- **W.** `gcd(g, N) = 1`; the accumulator starts at 1.
- **S.** `|e⟩|1⟩ ↦ |e⟩|g^e mod N⟩`.
- **A.** the workspace is clean. `S` must hold simultaneously for every `e` in superposition, which follows
  from linearity only if the stage is measurement-free, or else through the measured channel.
- **R.** count: `n_e` controlled multiplications | depth: the trips share the multiplier, so they are serial |
  space: the exponent register plus one multiplier. The register is not recycled.
- **N.** moves: `e = 1` to `g` | false at: `gcd(g, N) ≠ 1`.
- **Paper.** `main.tex:507-508`.
- **Lean.** `ladder_eq_pow`, `modExpStage_measurement_free`, `costN?_unrollAsc_const`,
  `modExpStage_trips_share_a_wire`, `modExpStage_wires_iff`. Not proved in that file: `S` of the composed
  stage, the clean workspace, and a number for the depth.

## Complete programs

The sections below give the textbook statement of five programs. The Lean specification of each is a
`GadgetSpec`; it is stricter than the text in several lines, and the file named under **Lean** lists the
differences.

### §1. Deutsch–Jozsa

- **W.** `n ≥ 1`; `a < 2^n`; the records are disjoint from `[0, n]`. Promise: `a = 0` gives a constant
  function, `a ≠ 0` a balanced one.
- **S.** the probability that all `n` records read 0: 1 for a constant function, 0 for a balanced one.
- **A.** the target qubit is borrowed and returned in the state `|−⟩`, not in `|0⟩`.
- **R.** count: `2n+2` H, 1 X, `n` measurements and the oracle | depth: `4 + depth(U_f) + 1`. Lean corrects
  both: the Clifford count is `3n + 2 + p` and the depth is `p + 5`, or 4 for `p = 0`, where `p` is the number
  of ones in `a`.
- **N.** moves: a constant and a balanced instance give probabilities 1 and 0 | false at: `n = 0`. In Lean the
  false configuration is `n = 1, a = 2`, because at `n = 0` the statement is vacuous.
- **Lean.** `djSpecProved` in [Examples/DJ](../Examples/DJ/GadgetSpec.lean), with every field proved.

### §2. Grover search with one solution

- **W.** `s < 2^n`; inputs, ancillas and records are disjoint.
- **S.** `P(measure = s) = sin²((2k+1)θ)` after `k` iterations, with `sin θ = 2^(−n/2)`.
- **A.** the ancillas of the AND chain return to `|0⟩`.
- **R.** count and depth: `k` times one iteration plus preparation and readout.
- **N.** moves: one iteration changes the probability | false at: `k = 0`, and an oracle that marks two
  strings. In Lean `S` is true at `k = 0`; the first witness is that the values at `k = 0` and `k = 1` differ.
- **Lean.** `groverSpecFull` in [Examples/Grover](../Examples/Grover/GadgetSpec.lean), with every field
  proved.

### §3. Measured adder (Gidney)

- **W.** `n ≥ 2`; operands, carries and records are disjoint.
- **S.** the action of I1.
- **A.** every carry returns to `|0⟩`: in each measurement branch after its correction, and as a channel
  averaged over the outcomes.
- **R.** count: `n` Toffoli and `n` measurements | depth: `12n − 5` | space: `n` ancillas, all released
  mid-circuit.
- **N.** moves: 1 + 1 = 2 sets bit 1 of the target | false at: `n = 1`, where the only carry is released
  twice.
- **Lean.** `measAdderSpecProved` in [Examples/MeasAdder](../Examples/MeasAdder/Ancilla.lean), with every
  field proved. `S` is stated for computational-basis inputs; the statement for superposed inputs is open.

### §4. Table lookup

- **W.** the table has `2^d` entries below `2^W`; the bands of address, ancillas, word, control and records
  are disjoint.
- **S.** `|k⟩|y⟩ ↦ |k⟩|y ⊕ T[k]⟩`, also for a superposed address.
- **A.** the ancillas return to `|0⟩`. In Lean the control wire is part of `A`: it ends in `|1⟩`.
- **R.** count: `2^d − d − 1` Toffoli for the textbook circuit; the program in the tree uses `2^d − 1` Toffoli
  gates and as many measurements | depth: the Toffoli gates are serial.
- **N.** moves: with the table `[0, 1]` the word reads 0 at address 0 and 1 at address 1 | false at: a table
  with fewer than `2^d` entries, whose missing rows read as 0, so that `W` must refuse it.
- **Lean.** `lookupSpec` in [Examples/Lookup](../Examples/Lookup/GadgetSpec.lean). The count is proved for all
  `d` (`lookup_R_count_holds`), and `A` follows from `S` (`lookup_A_holds_of_S`). `S` and the depth are open.
  The outcomes stay on the record wires, so `S` as an action on pure states (`lookupS`) is false for the
  program (`lookupS_holds_is_refuted_at_demoTbl`); the field states the form with records, `lookupS_recorded`.

### §5. Shor's algorithm

The specification is V0–V5 of [SPECS_SHOR.md](SPECS_SHOR.md), section I. The statement that a nontrivial
divisor `d ∣ N` with `1 < d < N` follows from the measured order is a corollary about numbers and not part of
`S`.

- **Lean.** `shorSpec` in [Examples/Shor](../Examples/Shor/GadgetSpec.lean) takes its obligations as
  hypotheses. `shorSpec_rdnFilled` reduces them to three, which are open: `ShorRailBridge`, from which `S` and
  `N` follow, `shor_A_holds` and `shor_R_holds`.

### Note D3: loops after elaboration

The field `loopsLive` of `GadgetSpec` asks that no loop of the elaborated program has zero trips. Elaboration
unrolls every loop, so the elaborated term has none and the field holds for every program. On the source
program the test returns `true` at a call and does not look inside the called gadget. The conditions that
exclude an empty loop are the lower bounds in `W`, such as `1 ≤ n`.

## Limits

- The lines `R` with `O(…)` are textbook statements. Lean proves a count or a depth only where a theorem is
  named.
- Theorems about J1 and K1 are about numbers or about one property of the stage. The proof chain for a
  complete factoring program is in [Audit/Textbook](../Audit/Textbook/README.md).
