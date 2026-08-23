# TRANSPLANT — moving an ALREADY-PROVED theorem onto the QParam/QParamSpec rail

**The situation.** Most of what the corpus asserts has been proved before, in the previous design,
over the **`Gate` IR** (`FormalRV/Core/Gate.lean`: `I | X | CX | CCX | seq`) — `FormalRV/Arithmetic/`
holds Cuccaro, RippleCarryAdder, ModularAdder, ModMult, ModExp and more. Those proofs are not
directly compatible with `QParam`/`QParamSpec`, which speaks `Circ → elabAt → toBaseCom → c_eval`
and reads its obligations out of a `.prog` parse.

**This file is the recipe for the join, and the definition of not cheating.** It was extracted
after six transplants (`adder`, `majChain`, `umaChainRev`, `majChainInv`, and the two chain
lowerings); every claim below is discharged somewhere in `CorpusShor.lean`.

---

## The four obligations, and where each one is already solved

A transplanted row owes exactly four things. Two of them are now free.

| # | obligation | how |
|---|---|---|
| 1 | **CIRCUIT** — the parse IS the old `Gate` tree | `X_lower : (elabAt genv [] F env (call "X" args idM)).toBaseCom [] dim env 0 = some (gateCom dim G)` |
| 2 | **SEMANTICS** — `Gate.applyNat` facts become `c_eval` facts | **free**: `CorpusRail` §12 `c_eval_gateCom` |
| 3 | **ASSUMES** — the parsed writer's assignment IS the old encoding | `X_basisOf : basisOf de F cc pre (fun _ => false) = enc` |
| 4 | **ENSURES** — the old theorem, read per cell | the old conclusion + its `testBit` form |

`CorpusRail` §12c's **`specTriple_of_gate_transplant`** packages 2 and 4's plumbing: give it the
`Gate`, the two writer pins, `Gate.WellTyped`, and an `enc`, and the row reduces to

```
(A) basisOf de fuel c' pre (fun _ => false) = enc c'        -- the ENCODING BRIDGE
(B) ∀ p ∈ writerCells de fuel c' post,
      p.1 < dim ∧ Gate.applyNat G (enc c') p.1 = p.2        -- the OLD THEOREM, per cell
```

under the block's own binders. Nothing else.

⚠ **`enc` is the state the GADGET's circuit is applied to — not the pipeline's input.** For
`majChainInv` the `assumes` is the MID state, so `enc = Gate.applyNat cuccaro_maj_chain (input_F …)`.
Getting this wrong is the first thing that goes wrong.

⚠ `enc` must be written as a function of the CONTEXT, because the binder values live there:
`fun c' => … (toN (SExpr.evalF de fuel c' (.var "u"))) …`. After `intro`, normalise it with one
`have henc : … cc = …` proved by `simp only [valN_toN …]`, then `rw [henc]` **inside each branch** —
`underBinders … []` is only defeq to its body, so a `rw` before the `refine ⟨_,_⟩` finds nothing.

---

## Obligation 1 — the CIRCUIT pin, by body shape

| `.prog` body | rule | example |
|---|---|---|
| straight-line gates | `rfl` (staged — see below) | `gidneyFirst_lower` |
| `for lo ≤ v < hi` | §10 `toBaseCom_unrollAsc` | `finalCxCascade_lower` |
| `for … headfirst` | §12b `toBaseCom_unrollHead_gate` | `majChain_lower` |
| `for hi > v ≥ lo` | §12b `toBaseCom_downFrom_gate` | `umaChainRev_lower`, `majChainInv_lower` |
| `a ; b` | match on both halves | `adder_lower`, `gidneyForward_lower` |
| `if p: …` on the INDEX | `cases k` — `(J+1) != 0` reduces structurally | `gidneyForwardProp_lower` |
| `if p: …` on a PARAMETER | define the cell with the same `if`; `by_cases` + `elab_ite` | `prepConst_lower` |

Then a `chain_eq_*Gate` lemma matches the loop's recursion to the old chain's. All three so far had
the same content: `q + 2*(k+1) = (q+2) + 2*k`.

⚠ **THREE loop shapes, THREE different inductions.** `unrollAsc` appends at the end
(seed-independent); `unrollHead` prepends and SHIFTS (generalise the trip function); `unrollDown`
changes the SEED (generalise the seed) — and if the old chain peels the *other* end, you also need
`downGate_succ_outer`.

⚠ **A `_lower` pin is FUEL-SPECIFIC.** Inside a composite the same call elaborates at a lower fuel.
State cell lemmas at `F + k` where `k` is the body's DEPTH (`call`, `seq`, `seq`, leaf ⇒ `F+4`);
`F+3` does not reduce.

⚠ **Staging.** The elaborator emits `0 + (base + 2*(0+k))`, and `0 + x` is **not** defeq to `x`.
Take the `rfl` pin at the emitted form, then `simp only [Nat.zero_add]`, then `rfl`.

---

## Obligation 3 — the ENCODING BRIDGE, the only genuinely new work

`funext w`, then case on which band owns `w`. §9e supplies both directions:
`writeBits_stride_at` (cell `j` holds bit `j`) and `writeBits_stride_off` (a wire the band does not
name is untouched). `basisOf (.tensor l r) f = basisOf r (basisOf l f)`, so a tensor is read
right-to-left.

⚠ **It must be a FUNCTION equality, not "agrees on the cells I care about".** Off the band both
sides must also agree, and there they only do because of the block's own binder bounds
(`u, v < 2^n`): past the band the corpus writes `false` while the old encoding keeps reading
`v.testBit …`. **Drop the binder bound and the lemma is FALSE, not merely unprovable.** This has
been load-bearing in three separate lemmas.

⚠ The bands must EXACTLY tile the range. If they do not, the `funext` has an uncovered case.

⚠ For a MID-pipeline gadget the bridge also needs the old design's FRAME lemmas
(`cuccaro_maj_chain_frame_below` / `_above`) to say the circuit did not touch anything off-band.

---

## What "not cheating" means — the five conditions

1. **The circuit is the PARSE.** `X_lower`'s left side must be `elabAt` applied to a
   `prog_env`-parsed gadget env and a `Circ.call`. A hand-written `Gate` on the left is a different
   theorem. (`never-add-spec-syntax-and-fix-defective-specs`: a hand-written `Circ` is legal *iff*
   pinned by `rfl`.)
2. **The obligation is the PARSE.** `assumes`/`ensures`/`binders` come from the `qparmspec_def`
   constant, never restated inline. Pin them with `rfl` so a `.prog` drift breaks the build.
3. **The `define` column is the file's own.** State every value chain against `shDefs`/`maDefs`,
   never `[]` — an unresolved `define` evaluates to `0` silently.
4. **The bridge is an equality, not an agreement** (see above).
5. **`#print axioms` shows `[propext, Classical.choice, Quot.sound]` and nothing else.** A missing
   `rfl` inside a helper shows up only as `sorryAx` in a DOWNSTREAM theorem's axiom list — a green
   `lake build` on the row alone will not show it.

Plus the standing anti-vacuity rule: ship a `X_row_is_satisfiable` that discharges the side
conditions AND `hC` together at a concrete setting, with `hC` supplied by the corpus's own lowering
rather than assumed.

---

## Finding the prior proof

* `scripts/survey_basis_rows.py` — which rows are even reachable by the basis rail.
* Then grep `FormalRV/Arithmetic/` for the gadget's shape, not its name.
* ⚠ **Check for a sibling FILE before concluding it does not exist.** `cuccaro_maj_chain` is in
  `CuccaroFull.lean`; `cuccaro_maj_chain_inv` is in `CuccaroSQIRStyle.lean`. The first grep for the
  inverse came up empty.
* ⚠ Look for the **bitwise** form as well as the decoded one — `cuccaro_target_val_testBit` /
  `_read_val_testBit` (in `Adder/Cuccaro.lean`) are what the corpus's cells actually need, and they
  already existed.

---

## The payoff, measured

`majChainInv` was proved **first try, with no new mathematics**: three `rfl` pins said what the
block meant, `cuccaro_maj_chain_inv_after_chain_eq_id` was the content, and §12b's machinery
lowered it. `umaChainRev` needed one new lemma (the mid-state bridge). `majChain` needed three
`define` value chains and reused everything else.

⚠ The one thing that is *not* mechanical: **choosing the loop invariant.** In `prepConst` the
partial state after `k` steps is `u` with only bits `< k` flipped, which is **not** the `ensures`
value `xorN k u C` (that one zeroes the bits above `k`). Running the induction on the `ensures`
value is false at every intermediate step.
