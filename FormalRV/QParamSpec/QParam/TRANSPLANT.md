# Reusing a gate-level theorem in a proof about a program

`FormalRV/Arithmetic` proves adders, comparators and modular multipliers for circuits of the type `Gate` (`I`,
`X`, `CX`, `CCX`, `seq`), as statements about bit functions. A program is specified differently: its circuit
is the parsed `.prog` text, and its obligation is the triple `specTriple` over density matrices. This document
gives the method that turns the first kind of theorem into the second without proving the arithmetic again.

The lemmas are in [Basis/Rail](../Basis/Rail.lean). A section number such as §12c refers to the numbered
headings inside those files. The running example is the Cuccaro adder in
[CorpusArithCuccaro.lean](../../Arithmetic/Corpus/CorpusArithCuccaro.lean).

## The four obligations

| # | Obligation | Statement | Source |
|---|---|---|---|
| 1 | Circuit | the parsed call lowers to `gateCom dim G`, the gate circuit of the old theorem | a proof per gadget (`ccAdder_lower`) |
| 2 | Semantics | the channel of `gateCom dim G` acts on basis states as `Gate.applyNat G` | `c_eval_gateCom` (§12) |
| 3 | Precondition | the state that `assumes` describes is the input encoding of the old theorem | the encoding bridge (`adder_basisOf`) |
| 4 | Postcondition | each bit that `ensures` describes is a bit of the old theorem's output | the old theorem, read bit by bit |

The second obligation is proved once for all gates. `specTriple_of_gate_transplant` (§12c) packages it. Given
the gate circuit `G`, `Gate.WellTyped dim G` and the encoding `enc`, a triple follows from two facts under the
binders of the specification:

```
(A)  basisOf de fuel c' pre (fun _ => false) = enc c'
(B)  ∀ p ∈ writerCells de fuel c' post, p.1 < dim ∧ Gate.applyNat G (enc c') p.1 = p.2
```

`pre` and `post` are the states written in `assumes` and `ensures`; `writerCells` lists the wires of a state
with their bits. Obligation (A) is the third obligation of the table and (B) the fourth.

`enc` is the state to which this gadget is applied. For a gadget in the middle of a larger circuit, such as
the inverse of a carry chain, it is the state after the earlier gates and not the input of the whole circuit.

## Obligation 1: the circuit

The left side of the lemma is `elabAt` applied to the parsed gadgets and a call, never a circuit written by
hand:

```lean
theorem ccAdder_lower (dim N B : Nat) :
    (FormalRV.QParam.elabAt ccGadgets [] 8 [("n", N), ("base", B)]
        (Circ.call "ccAdder" [GExpr.var "n", GExpr.var "base"] MapExpr.idM)).toBaseCom
          [] dim [("n", N), ("base", B)] 0
      = some (gateCom dim (cuccaro_n_bit_adder_full N B)) :=
  ccAdder_lower_G dim N B 0 _ _
```

| Body of the gadget | Rule |
|---|---|
| gates only | `rfl` |
| `for lo ≤ v < hi` | `toBaseCom_unrollAsc` (§10) |
| the same loop with `headfirst` | `toBaseCom_unrollHead_gate` (§12b) |
| `for hi > v ≥ lo` | `toBaseCom_downFrom_gate` (§12b) |
| a sequence | `toBaseCom_seq` (§13), once for each `;` |
| a condition on the loop index | a case split on the index |
| a condition on a parameter | define the cell with the same condition, then `elab_ite` |

- The three loop forms need three inductions. The ascending loop adds a trip at the end, the head-first loop
  adds one at the front and shifts the index, and the descending loop changes the start value.
  `downGate_succ_outer` peels the other end of a descending chain.
- The elaborator emits indices such as `0 + (base + 2*(0+k))`. `0 + x` does not reduce to `x` by `rfl`. State
  the lemma in the emitted form and simplify with `Nat.zero_add` afterwards.
- State the lemma for literal arguments, an arbitrary environment and an arbitrary fuel `F + k`, as
  `ccAdder_lower_G` does. Elaboration evaluates arguments at once, so this form equals every other spelling of
  the call by definition, and a caller can use it at its own fuel.

## Obligation (A): the encoding bridge

The two sides are functions from wires to bits and must be equal as functions. Agreement on the wires of
interest is not enough. The proof takes a wire `w` and asks which register contains it. `writeBits_stride_at`
gives the bit of a wire inside a strided register, `writeBits_stride_off` the unchanged value of a wire
outside.

- The bounds of the binders are needed. Beyond the register the specification writes `false`, while the old
  encoding reads higher bits of the value. The two agree only because `u, v < 2^n`.
- The registers must cover exactly the wires on which the old encoding is not `false`.
- For a gadget in the middle of a circuit the bridge also needs lemmas that the earlier gates leave other
  wires alone, for example `cuccaro_maj_chain_frame_below` and `cuccaro_maj_chain_frame_above`.
- `enc` is a function of the context, because the values of the binders are in the context. Rewrite it to its
  value inside each of the two branches. Before `refine ⟨_, _⟩` the goal is still under `underBinders`, and
  `rw` finds nothing.

## Obligation (B): the old theorem per bit

The arithmetic theorems state a decoded number, `ensures` names bits. Lemmas such as
`cuccaro_target_val_testBit` and `cuccaro_read_val_testBit`
([Cuccaro.lean](../../Arithmetic/Adder/Cuccaro.lean)) give bit `i` of the decoded number as the value of a
wire.

For a loop, choose the invariant with care. After `k` trips the register holds a partial value, and that value
is in general not the final formula with `k` in place of `n`.

## Composite gadgets

A triple is about one specification, and the state between two parts of a body is named by neither part. The
unit that composes is the action on basis states:

```
∀ f, c_eval C (pureOf dim f) = pureOf dim (a f)
```

`c_eval_gateCom` and the loop rule `c_eval_loop_basis` (§5) produce this form, and `c_eval_useq_basis` (§13)
chains two of them.

An old theorem is stated for an encoding that is `false` on every wire outside its block. A composite has
other wires with other values, for example a flag. Locality closes this gap (§12d). `gWithin lo hi g` says
that all wires of `g` lie in `[lo, hi)`. Then:

| Lemma | Statement |
|---|---|
| `applyNat_frame_out` | wires outside `[lo, hi)` do not change |
| `applyNat_congr_within` | the result inside depends only on the input inside |
| `applyNat_update_out` | the value of an outside wire passes through and has no influence on the block |

The proof of `condAdd_correct` in
[PrepAndCondAdd.lean](../../Audit/Textbook/Semantic/Composition/Proof/PrepAndCondAdd.lean) follows this
pattern: write a masked constant, add, erase the constant.

## Conditions for a valid reuse

1. The circuit is the parse. `elabAt` is applied to gadgets read from the program file by `prog_env`.
2. The obligation is the parse. `assumes`, `ensures` and the binders come from the constant that
   `qparmspec_def` defines. Lemmas proved by `rfl` state their content (`ccAdder_assumes`, `ccAdder_ensures`,
   `ccAdder_binders`), so a change of the program file breaks the build.
3. The definitions are those of the file. Values are computed with the file's `define` table and never with an
   empty one, because an unknown name evaluates to 0.
4. The encoding bridge is an equality of functions.
5. `#verify_clean` accepts the final theorem. A `sorry` in a helper lemma appears only in the axioms of the
   theorem that uses it.

A row also has a lemma that its hypotheses can be met, with the circuit supplied by the lowering and not
assumed (`ccAdder_row_is_satisfiable`).

## Limits

The method covers gadgets whose specification maps basis states to basis states and whose circuit has no `H`,
no rotation and no measurement. Phases have their own rules (§14), and measured gadgets use the triple rules
in [Hoare](../Hoare/README.md).
