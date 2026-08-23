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

---

## COMPOSITES — a gadget whose body is a SEQUENCE of proved gadgets

Verified on `condAdd` (`prepMasked ⨾ adder ⨾ prepMasked`, closed 2026-08-23). **None of the eight
composite Shor rows was blocked on mathematics.** They were blocked on three plumbing facts, all of
which now exist.

### 1. The composable unit is the basis ACTION, not `specTriple`

A triple is about ONE block's `assumes`/`ensures`; a composite's MID-state is named by neither.
What composes is

```
∀ f, c_eval C (pureOf dim f) = pureOf dim (a f)
```

`CorpusRail` §13 `c_eval_useq_basis` chains two of those; §12 `c_eval_gateCom` and §5
`c_eval_loop_basis` already produce exactly that shape, so a three-statement body costs two
applications of one lemma and no new semantics. §13 `toBaseCom_seq` does the matching LOWERING half
(`Circ.toBaseCom` is an `Option`, so the `some`-ness has to be carried). A `k`-statement body needs
`k-1` of each.

### 2. Every pin must be ENV-, ARG- and FUEL-general

⚠ **This is what stops a shelf pin from being quotable.** Inlining literalises the arguments
(`elab_call_idM`), so the inner statement reads `call "adder" [lit bits, lit B]` — not
`[var "n", var "base"]` — and it elaborates in the CALLER's env.

It costs nothing to fix: `elabAt` literalises immediately, so two calls whose args EVALUATE the same
in their own envs reduce to the same term in one step. A pin stated at LITERAL args and an
ARBITRARY env is therefore definitionally equal to every spelling, and the specific pins become
`pin_G … _ _`.

⚠ `.seq` DECREMENTS fuel (`elab_seq` is `f+1 ↦ f`) and bodies parse RIGHT-nested as `s₁ ⨾ (s₂ ⨾ s₃)`.
From an outer `F+11` the three statements sit at `F+9`, `F+8`, `F+8`. One fixed fuel cannot serve
all three positions.

⚠ `Nat.add 0 k` does not reduce at symbolic `k`. State a chain pin with the `0 + k` the unroller
actually emits.

### 3. `Gate` LOCALITY (§12d) — the fact everything was really stuck on

The prior design's theorems are stated at ONE encoding (`cuccaro_input_F q_start false a b`), which
is `false` on every wire outside the block. A composite's `assumes` is not: `condAdd` carries a
`flag` qubit the block never touches but the state must remember.

⚠ **`Gate.applyNat_congr` cannot bridge that gap** — it demands agreement on ALL of `[0, dim)`, and
the two states differ exactly at `flag`. This is not obvious from either side, and it is the reason
"just reuse the old proof" does not compose.

What closes it is INTERVAL locality — `gWithin lo hi g` (every index of `g` in `[lo, hi)`) gives

* `applyNat_frame_out` — wires outside `[lo, hi)` are untouched;
* `applyNat_congr_within` — inside, the result depends only on the input inside;
* **`applyNat_update_out`** — `applyNat g (update f w b) = update (applyNat g f) w b` for
  `w ∉ [lo, hi)`: an off-block wire passes through AND cannot change what the block computes.

`gWithin base (base + 2n + 1)` is discharged for `cuccaro_maj_chain`, `cuccaro_uma_chain_reverse`,
`cuccaro_maj_chain_inv` and the full adder — i.e. the `q: base + 2*n + 1` window each `.prog` gadget
header declares, read as a theorem about the prior design's gate.

### Two habits that made the difference

* **Characterise a loop POINTWISE first** (`pmAct_at`/`pmAct_off` → `pm_fold_at`/`pm_fold_off`), then
  derive the band form. A composite's mid-state is `Gate.applyNat …`, not a `writeBits`, so a
  band-shaped lemma simply does not apply to it.
* **Take a loop's constant ABSTRACTLY.** `pm_fold`'s hypothesis is
  `∀ k, testBit Cm k = (testBit C k && init flag)`, not "loads `f*cst`". The SAME `prepMasked` loop
  both LOADS the `a` register and UNCOMPUTES it; only the abstract form covers both, and a
  concretely-phrased lemma would have needed a second lemma for the uncompute.

### The state chain, as a template

```
s₀  the parsed `assumes`   →  the prior design's encoding, with the extra qubits written on top
s₁  after stage 1          →  same encoding, one register changed        (an `_a_congr`-style lemma)
s₂  after the reused gate  →  `update (old theorem's output) extra …`    (§12d)
s₃  after the uncompute    →  read the ensures cells off it pointwise
```

⚠ **The binder and `requires` bounds are load-bearing at every step.** `input_F_a_congr` says the
encoding does not depend on the `a` register off the `a`-band — but only because BOTH candidates
(`0` and `f * cst`) fit in `2^bits`, which needs `cst < 2^bits` from `requires` AND `f < 2` from the
binder. Drop either and the bridge is FALSE past the band, not merely unprovable. That is now five
separate lemmas where this has been the case.

### Still open, and the shape of the remaining work  (as of 2026-08-23, PROVING 30/75)

**Closed since this file was written:** `condAdd`, `condSub`, `compareConst`, `ctrlCompare`,
`revRegSwap`, `encodeAdapter`, `swapAccMult`, `andChain`, `andChainRev`.  `01_primer` (4/4),
`20_Grover` (2/2) and `30_MeasAdder` (6/6) have their whole basis columns closed; `50_Shor` is
18/22.  **Every one of them reused a prior theorem or an existing rule; none needed new
mathematics about arithmetic.**

**The four habits that paid for themselves, in order of value:**

1. **SEARCH THE OLD TREE BEFORE PROVING.**  `compareConst`'s forward gate AND its carry theorem
   were already in `CuccaroCompare.lean`; `rev`'s bit lemma was already in `BitReverseVal.lean`.
   Both would have been re-derived by anyone who started writing instead of grepping.
2. **STATE SHAPE LEMMAS OVER SLOTS, NOT VARIABLE NAMES.**  `condSub` and `encodeAdapter` each cost
   NO new proof, because `condAdd_shape_correct` opens the `cst` SLOT and `revSwap_shape_correct`
   opens the four band-endpoint expressions.
3. **STATE FOLD LEMMAS OVER ARBITRARY WIRE MAPS.**  §S's `swapFold_at` takes `wa`/`wb` abstractly
   with injectivity + disjointness — exactly what a `requires` supplies — and three rows share it.
4. **GENERALISE A `define` LEMMA OVER THE `DefEnv`.**  `bit_value_gen` serves both `50_Shor` and
   `20_Grover`, which declare the same `define bit(e,k)`.

**What is left is `cAddModN` and the three `modMul*` downstream of it — four rows, one chunk.**

`cAddModN`'s four obligations stand at **2 of 4 done**:

* CIRCUIT — done (§N.20).  Five statements, four of them composites, under a compile-time branch;
  four `toBaseCom_seq` and four pin quotes, no new machinery.
* SEMANTICS — free via §13.
* MATHEMATICS — done (§N.21, `cAddModN_arith`): the accumulator lands on `(u + d*cst) % N` and the
  flag returns to ZERO.  ⚠ The flag half is the subtle one and every hypothesis is load-bearing:
  `2*N ≤ 2^bits` stops the first addition wrapping, and `cst < N` with `u < N` is what makes the
  flag cancel — at `cst ≥ N` the `ctrlCompare` step reads the wrong side and the flag SURVIVES.
* PLUMBING — **OWED.**  Each of the five statements' basis ACTION at the SHARED state shape
  `update (update (cuccaro_input_F B false 0 v) flag bf) ctrl bd`, since a `specTriple` is not
  composable (§13).  Note the two off-block wires swap roles: `condAdd` is controlled by `ctrl`
  with `flag` a spectator, `condSub` is `condAdd` controlled by `flag` with `ctrl` a spectator —
  so the action lemma must take the control and the spectator as PARAMETERS, not fix them.
  Every ingredient exists (`pmF_eq_prep`, `applyNat_update_out`, `cuccaro_adder_correct_full`,
  `cuccaro_compareConstForward_top_carry`, `prepareConstRead_involutive`); they are not assembled.

⚠ **THE 29 NON-BASIS-REACHABLE BLOCKS ARE A DIFFERENT PROBLEM.**  They need the
PHASE/SUM/MEASUREMENT layer — `H` creates superposition and `CZ` is diagonal-with-phase, so neither
can have a `gate_*_acts_on_basis` and no amount of this machinery reaches them.  Do not read
"30/75" as "40% of the way through the same work".
