# `.prog` FILES UNDER `FormalRV/Arithmetic/` — WHAT EXISTS, AND WHAT IS STILL OWED

Every `.prog` here is the **readable form** of the `Gate` definitions in the Lean file it names —
QParam for the circuit, QParamSpec for the specification, in the syntax of
[`../QParamSpec/QParam/00_GRAMMAR.md`](../QParamSpec/QParam/00_GRAMMAR.md).

**These files are checked, not decorative.** Run:

```
python scripts/check_arith_progs.py         # both readers, through `lake env lean`
python scripts/check_gadget_body_scope.py   # a free name in a body elaborates to 0
python scripts/check_prog_no_dup_gadget.py  # one name, one declaring file
```

⚠ `check_arith_progs.py` must use `lake env lean`, never `lake build`: a `.prog` edit does not
invalidate any olean, so `lake build` replays a stale green. All three discover files **by glob**,
so a new `.prog` is covered the moment it lands.

---

## What each file carries

| file | Lean source | gadgets | spec'd | headline theorem it transcribes |
|---|---|---:|---:|---|
| [`Adder/cuccaro.prog`](Adder/cuccaro.prog) | `Cuccaro/CuccaroAdderDef.lean`, `CuccaroAddConst`, `CuccaroSubConst`, `CuccaroCompare`, `CuccaroModReduce`, `CuccaroSQIRCondAdd`, `CuccaroSQIRStyle`, `CuccaroSQIRDirtyFlag/` | 18 | 17 | `cuccaro_adder_correct_full` |
| [`Adder/gidney.prog`](Adder/gidney.prog) | `RippleCarryAdder/RippleCarryAdderDef.lean` | 15 | 11 | `gidney_adder_correct_full` (`…Correctness.lean:78`) |
| [`ModMult/modmult.prog`](ModMult/modmult.prog) | `ModMult/ModMultDef.lean` (+ `use ../Adder/cuccaro.prog`) | 5 own | 4 | `modmult_inplace_candidate_state_eq` (`…/InverseAndInPlace.lean:87`) |
| [`ModularAdder/gidney_modadd.prog`](ModularAdder/gidney_modadd.prog) | `ModularAdder/Gidney/Def.lean` (+ `use ../Adder/gidney.prog`) | 15 own | 3 | `controlledModAddConst_correct` (`Gidney/Correctness.lean:59`) |

**Read `Adder/cuccaro.prog` first.** It is the base of the other two and carries the layout
convention every file here uses.

---

## ★★ WHICH ROWS ARE **PROVED**, not merely written

A `.prog` block is a *claim* only once a Lean theorem is discharged **about its parse**. That
binding lives in [`../QParamSpec/CorpusArithCuccaro.lean`](../QParamSpec/CorpusArithCuccaro.lean),
which is imported by `FormalRV/QParamSpec.lean` — so it is built, not green-and-dead.

| block | theorem | what closes it |
|---|---|---|
| `ccAdder` | `ccAdder_correct` / `ccAdder_meets_its_spec` | `CorpusRail` §12c + `cuccaro_adder_correct_full` |
| `ccPrepareConstRead` | `ccPrep_correct` / `ccPrep_meets_its_spec` | `CorpusRail` §12c + `cuccaro_prepareConstRead_at_read` |
| `gidFinalCxCascade` | `gidFinalCx_correct` / `gidFinalCx_meets_its_spec` | `CorpusRail` §12c + `gidney_final_cx_cascade_applyNat` / `_target_action` / `_preserves_read` |
| `gidAdder` | `gidAdder_correct` / `gidAdder_meets_its_spec` | `CorpusRail` §12c + **`gidney_adder_correct_full`** + `gidney_target_val_testBit` |
| `maModAddConst` | `maModAddConst_correct` / `_meets_its_spec` | `CorpusRail` §12c (`specTriple_of_gate_transplant`) + the FILE-LOCAL **`maRegister_basisOf`** (`:611`) + **`modAddConstGate_state_eq`** |

⚠ That row used to be credited to `CorpusRail` §11b `basisOf_ketConst_of_agrees`. **Checked 2026-08-24: that name does not occur in `CorpusArithModularAdder.lean` at all.** §11b is real and is on the rail; the band→`adder_input_F` bridge this row actually uses is the file-local one, and that is the one a multiplier row should reuse.

(the Gidney row lives in [`../QParamSpec/CorpusArithGidney.lean`](../QParamSpec/CorpusArithGidney.lean),
the modular one in [`../QParamSpec/CorpusArithModularAdder.lean`](../QParamSpec/CorpusArithModularAdder.lean))

### `ModularAdder/gidney_modadd.prog` — LOWERED AND BRIDGED, beyond the proved row

Every gadget in the file is pinned to its legacy `Gate` and its action, even where no `spec` is
written.  A lowering says *the parse IS this gate*; an `_applyNat` says *and it DOES what the
legacy gate does*.

| gadget | lowering | action bridge → legacy (`ModularAdder/Gidney/Def.lean`) |
|---|---|---|
| `maPrepConst` | `maPrepConst_lower_G` | `prepareConstRead_eq_ascGate` (:240) |
| `maPrepMasked` | `maPrepMasked_lower_G` | `prepareMaskedConstRead_eq_ascGate` (:200) |
| `maAddConst` | `maAddConst_lower` | `maAddConstG_applyNat` → `addConstGate` (:251) |
| `maSubConst` | `maSubConst_lower` | `maSubConstG_applyNat` → `subConstGate` (:259) |
| `maCondAdd` | `maCondAdd_lower` | `maCondAddG_applyNat` → `conditionalAddConstGate` |
| `maCopyFlag` | `maCopyFlag_lower` | `maCopyFlagG_eq` → `copyTargetHighBitToFlag` (:278), an `rfl` |
| `maModAddDirty` | `maModAddDirty_lower` | `maModAddDirtyG_applyNat` → `modAddConstGate_dirtyFlag` (:289) |
| `maFlagUncompute` | `maFlagUncompute_lower` | `maFlagUncomputeG_applyNat` → `flagUncomputeGate` (:300) |
| `maModAddConst` | `maModAddConst_lower` | `maModAddConstG_applyNat` → `modAddConstGate` (:309) |
| `maCtrlModAddConst` | `maCtrlModAddConst_lower` | `maCtrlModAddConstG_applyNat` → `controlledModAddConstGate` (:343) |
| `maModMultConst` ✨ | `maModMultConst_lower` (fuel 30) | `maModMultConstG_applyNat` → **`modMultConstGate`** (:386) |
| `maMultTargetSwap` ✨ | `maMultTargetSwap_lower` (fuel 5) | ★ **`maMultTargetSwapG_eq` → `mult_target_swap` (:513) — a TERM PIN, not a bridge** |
| `maModMultInPlace` ✨ | `maModMultInPlace_lower` (fuel 33) | `maModMultInPlaceG_applyNat` → **`modMultInPlace`** (:528) |
| `maRegSwap` ✨ | `maRegSwap_lower` (fuel 5) | ★ `maRegSwapG_eq` → `register_swap` (:486) — TERM PIN |
| `maRevRegSwap` ✨ | `maRevRegSwap_lower` (fuel 5) | ★ `maRevRegSwapG_eq` → `reverse_register_swap` (:556) — TERM PIN |

✨ **The swap family is now complete** — Ticks 14 and 20 of `Gidney/Def.lean`, all three maps. Each
is `ascGate` over a different wire map with the LEGACY `qubit_swap` as its cell, so all three pin at
the term level.

★★ **ONE STRUCTURAL DIFFERENCE DECIDES THE INDUCTION.** `register_swap`'s cell depends on `k` alone,
so a plain induction on the trip count works. `reverse_register_swap`'s cell is `offB + (n-1-k)` —
it **closes over `n`, the very number the induction shrinks** — so its trip count has to be
generalised separately, the same shape §12's fold needed because the shared flag closed over
`multBits`. Collapsing the two would state a different (and false) theorem. ⚠ Its anti-vacuity
witness is at `n = 2` on purpose: at `n = 1` the forward and reversed pairings COINCIDE, so a
one-trip witness proves nothing about the reversal.

✨ **`maModMultInPlace` — the GIDNEY-layout in-place multiplier, all three stages owned by this
file.** Multiply-accumulate by `a`, swap multiplier↔target, multiply-accumulate by `(N - ainv) % N`
— which undoes the target because `a·ainv ≡ 1 (mod N)`.

★★ **It is the SECOND independent use of `Elab.lean` §7b, on a different layout.** Outer 33 ⇒ s₁ at
31, s₂/s₃ at 30 — so the two `maModMultConst` calls again land at DIFFERENT depths, the exact wall
that blocked `mmInPlace` on the Cuccaro side, while their lowering is pinned to 30 and the swap's to
5. Both lift through `elab_ge_of_groundAfter`, whose side condition is `rfl` at symbolic `bits`,
`N`, `a`, `multBits`. ⚠ Stages 1 and 3 bridge at `applyNat`; stage 2 is a term pin — so the
composition mixes both kinds, which is exactly what §6c predicts a real chain looks like.

✨ **NEW 2026-08-24 — the multiplier, and the first row written after `Elab.lean` §7b.** An
ascending fold of `maCtrlModAddConst` over the multiplier register: constant `(a * 2^k) % N`,
control `3*bits + 5 + k`, and a SHARED flag at `3*bits + 5 + multBits`, clean before and after every
iteration. The `3*bits + 5` is `adder_n_qubits (bits+1)`, pinned by `adder_n_qubits_succ`.

✨ **`maMultTargetSwap` — stage 2 of the in-place multiplier, and the file's first REAL TERM PIN.**
`mult_target_swap` exchanges multiplier qubit `3*bits + 5 + k` with adder TARGET qubit
`target_idx k = 3*k + 1`; its own docstring records why it cannot reuse `register_swap` (the target
band is INTERLEAVED with read/carry, so the pairs are non-contiguous).

★★★ **AND IT SHOWS EXACTLY WHEN A TERM PIN IS AVAILABLE AND WHEN IT IS NOT.** `maModMultConst`
folds over `maCtrlModAddConstG`, a corpus gate that is provably not its legacy counterpart as a
term, so it can only bridge at `applyNat`. `maMultTargetSwap`'s cell IS the legacy `qubit_swap`:
the three CNOTs are written INLINE and three statements parse RIGHT-nested to
`seq (CX a b) (seq (CX b a) (CX a b))` — `qubit_swap`'s definition, term for term. **The
distinction is not effort; it is whether the corpus re-associated anything on the way down.**
⚠ Written inline rather than as a `maQubitSwap` gadget on purpose — `modmult.prog` already declares
`mmQubitSwap`, and a second declaration of the same three-CNOT block would be a duplicate circuit
under a different name.

★★ **ITS CORRESPONDENCE IS AN ACTION BRIDGE, AND THAT IS DELIBERATE, NOT A SHORTCUT.**
`maCtrlModAddConstG` is not `controlledModAddConstGate` as a term, so no `gateCom` equality up to
`modMultConstGate` can exist — see the ModMult §6c entry above for what happens when that
distinction is glossed. The fold is therefore built over the CORPUS gate and bridged at `applyNat`,
where the difference is invisible. ⚠ Stated at `bits = m+1`, because `maCtrlModAddConstG_applyNat`
is: at `bits = 0` the `3*bits + 1` wire its two `CCX`s touch collapses into the band.

⚠ **`maCtrlModAddConst` IS LOWERED BUT ITS ROW IS NOT STATED.**  The spec has FIVE bands and TWO
binders, and its control band is `ketE (.var "d")` — a *variable* value — so the encoding is not
plain `adder_input_F` and §11's bridge does not cover it as written.  A genuine gap, not assembly.

### `ModMult/modmult.prog` — ⚠ **CUCCARO LAYOUT, NOT GIDNEY**

Bound in [`../QParamSpec/CorpusArithModMult.lean`](../QParamSpec/CorpusArithModMult.lean).
`modmult.prog` opens `use ../Adder/cuccaro.prog` and its steps call `ccCtrlModAddConst`, so the
register is **stride-2** (base = carry-in, `base+2i+1` target, `base+2i+2` read) — **not** the
stride-3 layout every row in `CorpusArithModularAdder` is written against. Reading a band here
against `3*k` would silently be about different wires and nothing would flag it.

| gadget | lowering | action |
|---|---|---|
| `mmQubitSwap` | `mmQubitSwap_lower` | `mmSwapG_applyNat` → `CorpusRail` §S `swapAct` |
| `mmSwapAccMult` | `mmSwapAccMult_lower` (+ `_lower_ge`, any fuel ≥ 5) | `mmSwapAccMultG_applyNat` → §S `swapFold` |
| `mmStep` | `mmStep_lower` | via `ccCtrlModAddConst` |
| `mmConstGate` | `mmConstGate_lower` (+ `_lower_ge`, any fuel ≥ 22) | — |
| `mmInPlace` | ✅ `mmInPlace_lower` (§6b, 2026-08-24) | — ⚠ see below |

⚠ **`mmInPlace_lower` IS THE CIRCUIT HALF ONLY.** It says *the parse of `mmInPlace` IS
`mmInPlaceG`* — obligation (1) of the four. Its `spec` block (`assumes`/`ensures`, the
`(a * ainv) % N = 1` uncompute) is **not** discharged: that needs `modmult_inplace_candidate_state_eq`
(`InverseAndInPlace.lean:87`) transplanted through `CorpusRail` §12c, and it is the next thing this
file owes. Do not read the ✅ as a spec row.

★★ `CorpusRail` §S was written **for** this file — its banner names `swapAccMult` as one of three
rows that are "the same loop of three-CNOT swaps over DIFFERENT wire maps". `swapAct`,
`swapAct_at_A/at_B/off`, `swapCell_basis`, `swapFold`, `swapFold_at` all already existed.

### ✅ THE CUCCARO CHAIN UNDER `ModMult` IS COMPLETE

All nine gadgets `ModMult` depends on are lowered in
[`../QParamSpec/CorpusArithCuccaro.lean`](../QParamSpec/CorpusArithCuccaro.lean) §M–§M7:

`ccPrepareMaskedConstRead` → `ccCondAdd` → `ccCondSub` → `ccCompareConstForward` →
`ccSubConstReverseOnly` → `ccMajChainInv` → `ccCompareConst` → `ccCtrlCompareConst` →
`ccCtrlModAddConst`

⚠⚠ **A PARSER FACT WORTH KNOWING BEFORE WRITING ANY GUARD.** `ccCtrlModAddConst`'s source reads
`if not cst = 0:` and the PARSE is `Circ.ite (GPred.isZero (var "cst")) Circ.skip <body>` — the
predicate is `isZero` and the **branches are swapped**. `GPred` has only three constructors
(`testBit`, `isZero`, `nonzero`, `GateLang.lean:169`): there is no `not` and no `eq`, so a negation
is normalised into the branch ORDER. Guessing `GPred.nonzero` from the source text does not
elaborate. **Read the parse, not the text.**

⚠ Two rewrite walls, both live for any future conditional body:
* `elab_ite` is stated at `?f + 1`, and a **numeral fuel does not match that pattern** — use `F+k`.
* after `elab_call_idM` the body is still wrapped in `Circ.substE`, so its head is not syntactically
  a `Circ.ite` and `elab_ite` cannot fire. A `show` performing the substitution is what unblocks it.

★ **LEAF vs COMPOSITE FUEL.** A leaf lowering (body must fully reduce to a `Com`) needs a NUMERAL;
a composite takes `F + k` and its sub-lemmas absorb the offset. Six composites here were written at
numerals first and had to be re-generalised — an `n`-statement caller puts its callees at `n`
different depths and one numeral cannot serve them all.

`mmStep` ✅ and `mmConstGate` ✅ are lowered (§4, §5 of `CorpusArithModMult.lean`), through
`ccCtrlModAddConst_env_agrees_at19` — `mmGadgets` is not `ccGadgets`, and that bridge is `rfl`-true
only at a CONCRETE fuel, exactly as `gidAdder_env_agrees_at17` was for Gidney.

### ✅ `mmInPlace` IS **PROVED** (2026-08-24) — and the "missing rail lemma" was two mistakes

**`mmInPlace_lower` is closed** (`CorpusArithModMult` §6b), through `QParam/Elab.lean` **§7b
`elab_ge_of_ground`**. Everything from here to the end of this subsection is the diagnosis as it
stood before that, kept because the two refuted shapes below are still refuted — but the
**conclusion drawn from them was wrong twice over**:

1. **"Grepped the rail, `QParam/` and `Descent/`: nothing"** — the grep used `elab_mono` /
   `fuel_mono` / `elabAt_stable`. The shipped name is **`elab_saturates`** (`Elab.lean` §7), and
   `isGround` + `elab_id_of_ground` + `elab_idem` are precisely the "structural predicate over
   `Circ`, hereditarily, plus a composition law" this file prescribes as the correct shape. It was
   already built. ⚠ **A negative search is only as good as the names you guess.**
2. **And `elab_saturates`' `hasCall = false` was an artefact of the INDUCTION, not a real limit.**
   At `.call` elaboration continues on `d.body.substE …`, which is not a subterm — so a TERM
   induction has no hypothesis for it. Inducting on the **FUEL** gives an IH at every circuit and
   the call arm goes through. §7b holds for the whole language: calls, **recursive** gadget
   environments, non-identity placements, reversed calls.

★ The repair both refuted shapes needed is the same one: hypothesise that the **RESULT** is ground
(`isGround (elabAt f env c)`), not that the SOURCE is simple. And a third shape was refuted while
checking whether something cheaper would do — *agreement at two consecutive fuels*:
`(X q ⨾ X q) ⨾ (X q ⨾ X q)` is unchanged at fuel 1 **and** 2, and changes at 3. Nesting defeats any
fixed number of steps (`elab_oneStep_stability_is_not_stability`).

★★ **THE PRACTICAL HALF — §7b′ `groundAfter`.** `isGround (elabAt …)` is `rfl` at concrete
parameters but a corpus row is stated at SYMBOLIC ones, where `elabAt` leaves
`unrollAsc … (bits - 0)` — a fold over `List.range` of a stuck term that no kernel reduction
finishes. `groundAfter` mirrors `instantiate` but **never evaluates an index, a loop bound or a
branch predicate**, so it decides by `rfl` on the gadget graph alone. Measured on this corpus:
`mmStep`@20, `mmConstGate`@22, `mmInPlace`@25 all `rfl` with every parameter a variable, and it
correctly returns `false` at 17. ⚠ Sound, **not complete**: it is blind to substitution, so a leaf
whose params ARE its wire indices (`mmQubitSwap`, ground at fuel **1**) is only certified at 6 —
those take the direct `isGround` route.

**Measured ground fuels:** `mmQubitSwap` 1, `mmSwapAccMult` 3, `mmStep` 16, `mmConstGate` 18,
`mmInPlace` 21. Every pin already written (5, 20, 22) was ALREADY above its ground fuel, so nothing
had to be re-pinned — only lifted.

<details><summary>THE ORIGINAL (REFUTED) DIAGNOSIS, kept for the two counterexamples</summary>

### ⚠⚠ `mmInPlace` IS BLOCKED BY A MISSING RAIL LEMMA, NOT BY EFFORT — **`elabAt` FUEL MONOTONICITY**

`mmInPlace`'s three statements put its callees at `G-2`, `G-3`, `G-3`, so its two `mmConstGate`
calls land at DIFFERENT depths and its `mmSwapAccMult` call at a third. Normally a composite is
stated at `F + k` and absorbs the offset — **but this chain cannot be**:

* `mmConstGate_lower` is pinned to fuel 22, because its cells must be at 20 for `mmStep_lower`;
* `mmStep_lower` is pinned to 20, because `ccCtrlModAddConst_env_agrees_at19` is `rfl` only at 19;
* `mmSwapAccMult_lower` is pinned to 5, because `mmSwapCell_lower` is a LEAF and needs a numeral.

**So the `use`-boundary and every leaf are where symbolic fuel stops.** Duplicating each chain at
each fuel (a bridge at 20, `mmStep` at 21, `mmConstGate` at 23, …) would work and is the wrong
shape — it multiplies lemmas by call depth.

★ **THE RIGHT FIX IS ONE RAIL LEMMA THAT DOES NOT EXIST YET** — `elabAt` fuel stability. Grepped
for it (`elab_mono` / `fuel_mono` / `elabAt_stable`) across the rail, `QParam/` and `Descent/`:
**nothing.** With it, every lowering could be stated at its MINIMAL fuel and lifted to whatever a
caller needs, and the numeral-vs-`F+k` distinction would stop mattering at call sites.

⚠⚠ **BUT THE OBVIOUS STATEMENT OF IT IS FALSE, AND I WROTE IT DOWN BEFORE CHECKING.** I first
proposed *"if `elabAt f c` is call-free then `elabAt (f+n) c = elabAt f c`"*. `Elab.lean:101` is

```
theorem elab_fuel_zero (c : Circ) : elabAt genv aenv 0 env c = c := rfl
```

— **at zero fuel elaboration is the IDENTITY**, not a failure. So take `c = .X q` and `f = 0`:
`elabAt 0 c = .X q`, which IS call-free, yet `elabAt 1 c = .X (.lit (q.eval env))` ≠ `.X q`.
Call-freedom is not enough, because elaboration also LITERALISES indices.

⚠⚠ **AND THE FIXED-POINT REPAIR IS FALSE TOO.** The natural second try is *"if `elabAt f env c = c`
then `elabAt g env c = c` for every `g`"*. `Elab.lean:144` is

```
theorem elab_seq (a b : Circ) :
    elabAt genv aenv (f + 1) env (a ⨾ b)
      = (elabAt genv aenv f env a ⨾ elabAt genv aenv f env b) := rfl
```

— **fuel is spent per DEPTH.** So take `c = .X q ⨾ .X q` with `q` not a literal, and `f = 1`:

* `elabAt 1 c = elabAt 0 (.X q) ⨾ elabAt 0 (.X q) = c` — a genuine fixed point at fuel 1;
* `elabAt 2 c = .X (.lit (q.eval env)) ⨾ .X (.lit (q.eval env)) ≠ c`.

★ **THE ROOT CAUSE, WHICH BOTH FAILED SHAPES SHARE:** a term can be a fixed point at fuel `f`
*because its subterms received fuel `0`*, where elaboration is the identity. "Elaborated" is not a
property any single fuel level can witness. The hypothesis has to be a STRUCTURAL predicate —
"call-free and every index is a `.lit`, hereditarily" — proved by induction on `Circ`, not an
equation at one fuel.

⚠ Neither shape is attempted here, and **both counterexamples are recorded precisely so the refuted
shapes cannot be picked up from the commit log and "proved"**. A wrong lemma on the rail is worse
than a missing one.

</details>

★ Both counterexamples now live as THEOREMS — `elab_callFree_is_not_fuel_stable` and
`elab_fixedPoint_is_not_fuel_stable` (`Elab.lean` §7b″) — so they are checked by the build rather
than by a reader.

⚠ `x ≠ y` in `mmQubitSwap` is LOAD-BEARING: at `x = y` the three CNOTs are self-loops and the gate
is not a swap at all — the same `CX(q,q)` degeneracy `gidLast` had at `i = 0`. And the loop's
disjointness bound is TIGHT: `2*r+3 < 2*bits+3+r` holds for `r < bits` and FAILS at `r = bits`,
where `2*bits+3` is exactly `wb 0`.

### ⚠⚠ TWO REUSE BOUNDARIES FOUND HERE, both easy to get wrong

1. **`WellTyped` DOES NOT TRANSFER FROM THE LEGACY.**  `Correctness.lean:41` proves
   `Gate.WellTyped … (modAddConstGate bits N c)`, which looks like exactly the needed fact.  It is
   not: `WellTyped` is about the **tree**, and the parse equals the legacy gate only at the
   **action** level (`gidAdderG` re-associates the adder and is uniform at 0/1).  **Reuse stops
   precisely where term-equality stops.**  §9 builds the chain for the parsed tree instead.
2. **`maModAddConst_basisOf` IS NOT `gidAdder_basisOf`.**  That row writes `ketE (.var "a")` on the
   read band; this one writes `ketConst false`, because the modular adder starts from a ZEROED read
   register — and `basisOf` sends those down different arms (`foldl setAt` vs `writeBits`), so they
   are not definitionally equal despite both denoting all-zero.

⚠⚠ **A STRUCTURAL FINDING FROM THE LEGACY RECURSIONS, and it decides the order of the remaining
Gidney work.**  `gidney_final_cx_cascade` has the UNIFORM recursion `| 0 => I | n+1 => seq (c n) (cell n)`,
which is exactly the fold `CorpusRail` §10 `toBaseCom_unrollAsc` produces — so its shape bridge is an
induction whose step is `rfl`.  The three CASCADES of `RippleCarryAdderDef.lean` do **not**:
`forward_with_propagation` is `| 0 => I | 1 => first | n+2 => seq (prop (n+1)) (interior (n+1))`, and
that special case at `1` costs exactly one `Gate.I` against the uniform fold.  `gateCom dim Gate.I`
is `Com.cskip`, and `Com.useq Com.cskip x` is **not** `x` as a term — so those three cannot be pinned
by a `gateCom` equality at all and need an `applyNat`-level bridge, where the `I` vanishes.
That is a property of the legacy definition, not of the rail.

`#print axioms` on `ccAdder_lower`, `_correct`, `_meets_its_spec` and `_row_is_satisfiable`:
`[propext, Classical.choice, Quot.sound]` and nothing else.

**The four things that make it a real row**, in the order `TRANSPLANT.md` lists them:

1. **CIRCUIT** — `ccAdder_lower` pins
   `(elabAt ccGadgets … (Circ.call "ccAdder" …)).toBaseCom … = some (gateCom dim (cuccaro_n_bit_adder_full N B))`.
   The left side is the **parse**; a hand-written `Gate` there would be a different theorem.
2. **SEMANTICS** — free, via §12 `c_eval_gateCom`. It never appears in the proof.
3. **ASSUMES/ENSURES** — `ccAdder_binders`/`_assumes`/`_ensures` are `rfl` against the
   `qparmspec_def` constant, so editing a band in `cuccaro.prog` turns the build **red** rather
   than quietly proving something else.
4. **ANTI-VACUITY** — `ccAdder_row_is_satisfiable` discharges the side condition *and* the circuit
   hypothesis together at `n = 1, base = 0, dim = 3`, with the circuit supplied by the corpus's own
   lowering rather than assumed.

⚠ **The row proves no arithmetic.** `adder_basisOf`, `wires_carry/_odd/_even` and the two
chain-shape lemmas are quoted from `CorpusShor` at `ccDefs`/`ccGadgets` — they were already stated
over an arbitrary `DefEnv`. If a lemma ever needs a file-specific copy, that means the original was
under-generalised: fix it there, do not fork it here.

**Every other block in these three files is written and checked but NOT yet proved.** Read them as
reviewed transcriptions, not as theorems.

---

## THE LAYOUTS — read this before any band in any file

The `.prog` files carry **no comments** (the parser discards them anyway: `Parser.lean:128
stripComment` splits on `#` and keeps the head). Everything a reader needs that is not in the
program text lives here.

**Cuccaro — stride 2, from a `base`.** Fixed by `cuccaro_input_F` (`Cuccaro/CuccaroCorrectness.lean:201`):

| wire | holds |
|---|---|
| `base` | carry-in |
| `base + 2*i + 1` | bit `i` of the **target** register — becomes `(a+b+cin) mod 2^n` |
| `base + 2*i + 2` | bit `i` of the **read** register — preserved |

So `cuccaro_target_val` (`CuccaroDecoded.lean:43`) reads the **odd** band and `cuccaro_read_val`
(`:51`) the **even** one. Throughout `Adder/cuccaro.prog`, `v` names the target and `u` the read
register, matching `cuccaro_input_F base false u v`.

**Gidney — stride 3, from 0.** `read_idx`/`target_idx`/`carry_idx` (`RippleCarryAdderDef.lean:40,43,46`):

| wire | band | holds |
|---|---|---|
| `3*i` | `q[0, 3*n : 3)` | **read** — the preserved addend |
| `3*i + 1` | `q[1, 3*n + 1 : 3)` | **target** — becomes `(a+b) mod 2^n` |
| `3*i + 2` | `q[2, 3*n + 2 : 3)` | **carry** — borrowed, returned to 0 |

Total width `3*n + 2` (`adder_n_qubits`, `:49`). ⚠ **Reading one layout for the other is the first
thing that goes wrong.**

**ModMult — the Cuccaro block at `base = 2`, flag at 1, multiplier above.** From
`mult_control_idx bits j = 2 + (2*bits + 1) + j` (`ModMultDef.lean:34`): the multiplier register
`q[2*bits+3, 3*bits+3)` is the **only contiguous** band; everything below it is interleaved.

---

## GADGET → LEAN DEFINITION

Each block is a transcription of exactly one definition. Where a `spec` exists it transcribes the
named theorem; where none exists the row says why.

### `Adder/cuccaro.prog`

| gadget | Lean def | spec transcribes |
|---|---|---|
| `ccMAJ` / `ccUMA` | `cuccaro_MAJ` / `cuccaro_UMA` (`CuccaroAdderDef.lean:33,37`) | the gate's own basis action |
| `ccMAJinv` | `cuccaro_MAJ_inv` (`CuccaroSQIRStyle.lean:54`) | ⚠ the gate-reverse of `ccMAJ`, **not** `ccUMA` — they differ in the last `CX` |
| `ccMajChain` / `ccUmaChainRev` / `ccMajChainInv` | `cuccaro_maj_chain` (`:44`) / `cuccaro_uma_chain_reverse` (`:52`) / `cuccaro_maj_chain_inv` (`SQIRStyle:65`) | the chain mid-states |
| `ccAdder` | `cuccaro_n_bit_adder_full` (`:66`) | **`cuccaro_adder_correct_full`** ✅ proved |
| `ccPrepareConstRead` | `cuccaro_prepareConstRead` (`CuccaroAddConst.lean:38`) | **`_at_read` (`:82`)** ✅ proved |
| `ccAddConst` / `ccSubConst` | `cuccaro_addConstGate` (`:173`) / `cuccaro_subConstGate` (`CuccaroSubConst.lean:38`) | `_target_decode` (`:321`), `_read_decode` (`:333`) |
| `ccCompareConstForward` | `cuccaro_compareConstForwardGate` (`CuccaroCompare.lean:102`) | `cuccaro_compareConstForward_top_carry` |
| `ccSubConstReverseOnly` | `cuccaro_subConstReverseOnlyGate` (`CuccaroModReduce.lean:46`) | the forward/reverse split |
| `ccCompareConst` | `sqir_style_compareConst_candidate` (`CuccaroSQIRStyle.lean:257`) | compute–CNOT–uncompute |
| `ccPrepareMaskedConstRead` | `sqir_prepareMaskedConstRead` (`CuccaroSQIRCondAdd.lean:36`) | `ccPrepareConstRead` with `X` → `CX` off an external control |
| `ccCondAdd` / `ccCondSub` | `sqir_conditionalAddConstGate` (`:192`) / `_Sub` (`:200`) | conditional add / two's-complement |
| `ccCtrlCompareConst` | `sqir_controlledCompareConst` (`CuccaroModularAddDefinitions.lean:52`) | at `d = 0` the flag is untouched |
| `ccCtrlModAddConst` | `sqir_style_controlledModAddConst_gate` (`:70`) | — (no spec; see below) |

### `Adder/gidney.prog`

| gadget | Lean def |
|---|---|
| `gidFinalCxCascade` | `gidney_final_cx_cascade` (`RippleCarryAdderDef.lean:54`) |
| `gidFirst` / `gidInterior` / `gidLast` (+ `Rev`) | `gidney_adder_bit_step_faithful_*` (`:67`–`:112`) |
| `gid*RevPatched` | `*_reverse_patched` (`:178`–`:190`) — each adds one `CX(read[i], carry[i])` clearing the carry |
| `gidForwardProp` / `gidForwardFull` / `gidPropRevPatched` / `gidForwardFullRevPatched` | `:125` / `:133` / `:193` / `:201` — **no spec**, see below |
| `gidAdder` | `gidney_adder_full_faithful_no_measurement_patched` (`:210`), aliased `gidney_adder` (`:169`) |

⚠ **The three per-bit shapes differ by the propagation CXs, and that is the whole design.** `first`
has no chain CX (no carry below); `interior` has chain CX + 2 propagation CXs; `last` has no
propagation (no bit above). The propagation CXs pre-XOR `read[i+1]`/`target[i+1]` by `carry[i]`,
which is what makes the next bit compute Gidney's carry. **Dropping them gives the cost skeleton's
wrong action.**

★ `gidLast` and `gidLastRev` have the **same basis action** — not a copy-paste slip. Both XOR into
`carry[i]` from wires neither touches, so they commute and the pair is its own inverse.

⚠ **The recursion direction and the loop direction must agree.** Forward cascades APPEND
(`prop (n+1) ; interior (n+1)`) = ascending; both reverses PREPEND = descending. Swapping them
reverses the circuit silently.

### `ModMult/modmult.prog`

| gadget | Lean def | term-equal to it? |
|---|---|---|
| `mmQubitSwap` | `qubit_swap` (`ModularAdder/Gidney/Def.lean:470`) — three-CNOT SWAP | ✅ `mmSwapG_eq`, `rfl` |
| `mmSwapAccMult` | `modmult_swap_acc_mult` (`ModMultDef.lean:65`) — strided band against a contiguous one | — (same fold shape; not yet stated) |
| `mmStep` | `modmult_step_gate` (`:40`) — delegates to `cuccaro.prog`'s `ccCtrlModAddConst` via `use` | ❌ `mmStepG_ne_legacy` |
| `mmConstGate` | `modmult_const_gate` (`:50`) — ascending fold; **this is `50_Shor.prog`'s `modMulConst`**, whose circuit obligation is proved (`CorpusShor` `modMulConst_lower_G`) | ❌ `mmConstGateG_ne_legacy` |
| `mmInPlace` | `modmult_inplace_candidate` (`:72`) — `modmult_inplace_candidate_state_eq` | ❌ `mmInPlaceG_ne_legacy` |

⚠⚠⚠ **THIS TABLE USED TO ASSERT THOSE CORRESPONDENCES FLAT, AND THREE OF THEM ARE FALSE AS TERM
EQUALITIES** — refuted 2026-08-24 by `decide` at `bits = 2, N = 3, a = 1, ainv = 1`, a witness whose
constants are all nonzero so the `if C = 0 then Gate.I` guard cannot make the sides agree trivially.
(⚠ the first witness tried, `1 1 1 1`, WAS degenerate — every constant is `0` there and both sides
collapse to `Gate.I`.)

★★ **ONE RE-ASSOCIATION CAUSES ALL THREE.** `ccCompareConstG` (`CorpusArithCuccaro:705`) heads its
chain with `cuccaro_compareConstForwardGate`, itself `seq prep majChain` (`CuccaroCompare.lean:102`)
— so the corpus tree is `seq (seq P M) …` where the legacy `sqir_style_compareConst_candidate`
(`CuccaroSQIRStyle.lean:257`) is `seq P (seq M …)`. Same five factors, same order, different
nesting. It propagates `ccCompareConstG → ccCtrlModAddConstG → mmStepG → mmConstGateG → mmInPlaceG`.
The other links are fine: `ccCtrlCompareConstG_eq` and `mmSwapG_eq` are `rfl`, and `ccCondAddG_eq`
already existed.

⚠ **CONSEQUENCE, AND IT IS THE REASON THE ROW STILL DOES NOT COUNT.**
`modmult_inplace_candidate_state_eq` is stated about the LEGACY gate, so it cannot be quoted for
`mmInPlaceG` through a `gateCom` equality — there isn't one. The route is an `applyNat`-level
bridge, where associativity vanishes. **That is the same obstruction `CorpusArithGidney` §2b records
for the three `RippleCarryAdder` cascades** — newly found on the Cuccaro side, where this file
previously claimed *"here nothing had to be re-associated"*.

⚠ Stage 3 of `mmInPlace` is an **uncompute that works only because `(a * ainv) % N = 1`**. Drop
that `requires` and the accumulator does not return to 0 — the claim becomes false, not unproved.

---

## ★★ A PROVED OBSTRUCTION — `ccBoundedReduce` CANNOT RETURN ITS FLAG CLEAN

`cuccaroBoundedReduceGate` (`Cuccaro/CuccaroBoundedReduce.lean:82`) is `compare(M) ; condSub(M) ;
compare(M)`, and a naive transcription would give it `… ⊗ |0⟩_q[flag]` — flag borrowed and returned.
**That would be FALSE, and the legacy layer proves it.**

* `cuccaroBoundedReduceGate_flag_value` (`:240`) — after the whole gate the flag reads
  `decide (M ≤ acc)`, **not** its input `false`.  The rerun comparator sees the ALREADY-REDUCED
  target `acc % M < M`, so it XORs `decide (M ≤ acc % M) = false` in and leaves the flag unchanged.
* `boundedReduce_flag_not_recoverable` (`:225`) — and it can never be cleaned by any gate reading
  only the reduced register: `acc = 0` and `acc = M` both reduce to `0` yet carry DIFFERENT borrow
  flags (`decide (M ≤ 0) = false` vs `decide (M ≤ M) = true`).  The information is gone.

★ This is the exact-budget modular-reduction blocker, made precise — and it is why
`ModReduceContract` is not dischargeable by this gate alone.  A spec language that let you write
`|0⟩_q[flag]` here without complaint would have hidden it.

## WHICH BLOCKS HAVE NO `spec`, AND WHY

⚠⚠ **A CORRECTION, LEFT VISIBLE BECAUSE THE MISTAKE IS INSTRUCTIVE.**  This section previously
said `maModAddConst` could carry no `spec`: `modAddConst_correct`
(`ModularAdder/Gidney/Correctness.lean:38`) is a five-part conjunction that says **nothing about
`target_idx bits`** — the top target wire, which the body touches — so §8.9 could not be met.

**That was wrong, and it was wrong because I read a WRAPPER and stopped.**  `Correctness.lean` says
of itself: *"THE semantic-correctness theorems … surfaced here as thin wrappers; the heavy proofs
live in the supporting files."*  The heavy proof is `modAddConstGate_state_eq`
(`ForwardFaithfulness/ConditionalAddStateEq.lean:123`), and it is a **FULL STATE EQUALITY**:

```
Gate.applyNat (modAddConstGate bits N c) (adder_input_F (bits+1) 0 x)
  = adder_input_F (bits+1) 0 ((x + c) % N)
```

which fixes **every** wire, top target bit included.  The five-part `modAddConst_correct` is a
WEAKENING of it, and quoting the weakening is what created the phantom gap.
★ `maModAddConst` therefore carries a full `spec`, exactly like `maCtrlModAddConst`.

★★ **THE LESSON GENERALISES: A HEADLINE THEOREM MAY BE WEAKER THAN THE ONE IT WRAPS.**  Read the
file the wrapper points at before concluding something is unprovable — a "gap in the legacy layer"
is far more often a gap in what one has read.



A gadget without a `spec` is legal and is the honest form for a fragment whose contract belongs to
its parent. `assumes none` / `ensures none` are **refused** by the reader (see below), and
`ensures none` would in any case claim an empty footprint (§8.9) and be false.

* **`gidney.prog`'s four cascades** — a cascade's contract is the carry **chain invariant**, a
  statement about the whole adder (`gidAdder`), not about a prefix of it.
* **`cuccaro.prog`'s `ccCtrlModAddConst`** and **`modmult.prog`'s `mmStep`** — `cAddModN`'s
  arithmetic is closed in `CorpusShor` (§N.21) but its **plumbing** — the shared-state basis action
  a composition needs — is recorded OWED in `QParam/TRANSPLANT.md`. A spec here would be a
  conjecture.

⚠⚠ **Every hypothesis on `ccCtrlModAddConst` is load-bearing**: `2*N ≤ 2^bits` stops the first
addition wrapping, and `cst < N` together with `x < N` is what makes the flag **cancel**. At
`cst ≥ N` the `ccCtrlCompareConst` step reads the wrong side and the flag **survives** — the
circuit is then wrong, not merely unproved.

---

## ⚠⚠⚠ THE LEDGER'S PIN TEST IS A PER-LINE REGEX OVER UNSTRIPPED SOURCE — measured 2026-08-24

`build_arith_ledger.py`'s own docstring promises a row is `PINNED` *"only when that occurrence is
inside a `_lower` pin, a `gateCom` bridge or an `abbrev` alias"*. The implementation is

```python
PIN_CTX = re.compile(r'_lower|gateCom|^abbrev|:=\s*$|rfl')   # applied per LINE, comments and all
```

so a mention is credited whenever **the same source line** matches. Two consequences, both hit while
landing `maModMultConst`, both verified by inspection:

1. **PROSE COUNTS AS CODE.** A docstring sentence containing a legacy name and the word `gateCom`
   is read as a `gateCom` bridge — *including a sentence whose content is that no such equality
   exists.* The more carefully a file documents that something is NOT pinned, the likelier it is to
   be scored as pinned.
2. **THE VERDICT DEPENDS ON WHERE THE LINE BREAKS FALL.** `:=\s*$` and `rfl` are not in the promised
   list. A term-mode proof whose statement ends in `:=` scores as a pin; the same proof written
   `:= by exact …` does not. **4 of the 31 `ALREADY-CARRIED` rows are credited only by those two
   loose alternatives** — `subConstGate`, `copyTargetHighBitToFlag`,
   `gidney_adder_bit_step_faithful_first`, `gidney_adder_bit_step_faithful_first_reverse_patched`.

★ `maModMultConst` tripped **both** routes and briefly showed `modMultConstGate` as
`ALREADY-CARRIED` (PORT 164 → 163). Its true status is `DEMOTED` — the correspondence is an
`_applyNat` action bridge, exactly like the other eighteen. Reworded and re-broken so the ledger
reports the truth; **the fix is in the source text, not in the script**, because the rule itself is
the owner's to change (see the open question below). ⚠ Do not "tidy" that wording or line break.

⚠ It INFLATES coverage, and inflates most for rows whose authors documented the gap most carefully.
Comment-stripping alone would not fix it — measured, that changes no row's verdict, because the
loose `:=$`/`rfl` alternatives catch the same rows. Both parts need the owner's decision.

### ★★★ AND IT ERRS IN BOTH DIRECTIONS ON THE SAME THEOREM — `maMultTargetSwapG_eq`, measured

This one is the clincher, because both errors land on one declaration:

* **The real pin is DEMOTED.** `maMultTargetSwapG bits multBits = mult_target_swap bits multBits`
  is a literal term equality between the corpus gate and the legacy def — the strongest
  correspondence the ledger has a category for. It scores `DEMOTED`, because the statement line ends
  `:= by` (not `:=`) and carries none of `PIN_CTX`'s trigger words.
* **A docstring credited the AUXILIARY.** One line of the theorem's own comment read
  *"…`mult_target_swap_aux`'s, so the induction step is `rfl` once…"*. The word `rfl` made
  `mult_target_swap_aux` `ALREADY-CARRIED` — off prose, in a sentence that was merely describing the
  proof.

So the ledger reported the auxiliary as carried and the theorem that actually carries it as owed.

★ **WHAT WAS DONE, AND THE ASYMMETRY IS DELIBERATE.** The docstring was reworded to drop the
accidental credit; **the missing credit for the real pin was NOT manufactured.** Writing a trigger
word next to a legacy name to move a number is the same error pointing the other way, and it would
make the metric depend on prose in the direction nobody would ever audit. The ledger is therefore
back at its HEAD baseline (PORT 164 / ALREADY-CARRIED 31, DEMOTED 20 → 23) and **understates the
truth by at least one genuine pin: `mult_target_swap` IS carried.**

★ THE SHAPE OF THE FIX (owner's call): score a DECLARATION, not a line — a legacy name occurring in
the *statement* of a theorem whose other side is a corpus gate is a pin, wherever the line breaks
fall; a name occurring in a comment is never one.

### ⚠⚠ HOW OFTEN IT FIRES: **three false credits in three consecutive rows**, all from prose

Not a corner case. Landing `maModMultConst`, `maMultTargetSwap` and `maModMultInPlace` back to back
produced a false `ALREADY-CARRIED` **every time**, and every time the culprit was an *explanatory
comment* written by the author to describe the proof:

| row | legacy def falsely credited | the line that did it |
|---|---|---|
| `maModMultConst` | `modMultConstGate` | a docstring saying no `gateCom` equality exists |
| `maMultTargetSwap` | `mult_target_swap_aux` | *"…so the induction step is `rfl` once…"* |
| `maModMultInPlace` | `modMultInPlace` | *"…which `rw`'s closing `rfl` will not do…"* |

★ The pattern is systematic: **explaining a proof means naming the legacy def and naming a tactic in
the same breath**, and `PIN_CTX` reads that as a pin. So the metric penalises exactly the
documentation the repo asks for. All three were reworded; `mult_target_swap`'s genuine pin is still
uncounted.

### ★★★ THE CLEANEST STATEMENT OF IT — two SIBLING theorems, opposite verdicts, same kind

`maRegSwapG_eq` and `maRevRegSwapG_eq` (§15) are the same kind of theorem: a literal
`corpusGate = legacyDef`. They differ in one respect — one proof is an induction, the other a
one-line application — and that is what the ledger scores:

```
:1504   maRegSwapG    n offA offB = register_swap         n offA offB := by   →  DEMOTED
:1558   maRevRegSwapG n offA offB = reverse_register_swap n offA offB :=      →  PINNED
```

**`:= by` versus `:=`.** Nothing about the mathematics differs; the tactic-mode proof simply cannot
end its statement line in a bare `:=`. So the coverage verdict is decided by **proof style**.

★ Left exactly as they are, and the asymmetry is the point. `reverse_register_swap`'s credit is the
RIGHT verdict reached for the wrong reason — term mode is the natural way to write a one-line proof,
nothing was distorted to obtain it, and removing it would make the ledger *more* wrong.
`register_swap`'s non-credit is the WRONG verdict, and it was NOT manufactured away. **The instrument
is reported, not tuned.**

## ★★★ THE SPEC HALF OF THE MULTIPLIER ROWS — surveyed 2026-08-24, and it is ASSEMBLY, not a hole

The five gadgets added 2026-08-24 carry their CIRCUIT obligation only. Before the next session
writes a `spec` block, here is what was checked — **statements read, not wrappers quoted** (the
mistake this file records for `modAddConst_correct`):

| gadget | the legacy semantics | shape |
|---|---|---|
| `maModMultConst` | `modMultConstGate_correct`, `modMultConstGate_on_init_correct` (`ControlledPipeline/MultiplierCorrectness.lean`) | state equality |
| `maMultTargetSwap` | `mult_target_swap_on_mult_input_F` (`Gidney/SwapSemantics.lean`) | state equality |
| `maModMultInPlace` | **`modMultInPlace_correct`** (`Gidney/SwapSemantics.lean:167`) | **FULL state equality** |
| `maRegSwap` / `maRevRegSwap` | `register_swap_aux_at_A/at_B/at_other`, `reverse_register_swap_aux_at_A/at_B/at_other` + `reverse_register_swap_involution` | per-index bundles |

★★ **`modMultInPlace_correct` IS THE RIGHT SHAPE** — not a conjunction of projections:

```
Gate.applyNat (modMultInPlace bits N a ainv multBits) (mult_state_init bits multBits x)
  = mult_input_F bits multBits 0 ((a * x) % N)
```

★★★ **AND ITS ENCODING IS ALREADY THIS FILE'S BAND FORM.**
`mult_input_F bits multBits x m` is `adder_input_F (bits+1) 0 x` — the stride-3 adder block, target
`x` — with a **contiguous** multiplier band written at `adder_n_qubits (bits+1) + j = 3*bits + 5 + j`.
`mult_state_init bits multBits x` is that at target `0`, multiplier `x`. So:

* the **adder-block half of the bridge already exists, in this same corpus file**:
  **`maRegister_basisOf`** (`CorpusArithModularAdder.lean:611`) maps the three-band spec shape onto
  `adder_input_F (bits+1) 0 x`, and `maModAddConst_correct` consumes it through
  `specTriple_of_gate_transplant` (§12c). `maCtrlModAddConst`'s `spec` already writes that block as
  `|0⟩_q[0, 3*bits+3 : 3) ⊗ |x⟩_q[1, 3*bits+4 : 3) ⊗ |0⟩_q[2, 3*bits+5 : 3)`.
  ⚠ This table used to say the row went through `CorpusRail` §11b `basisOf_ketConst_of_agrees`.
  **It does not** — that name does not occur in `CorpusArithModularAdder.lean` at all (checked).
  §11b is real and is on the rail, but the lemma this row actually uses is the file-local one, and
  the file-local one is what a multiplier row should reuse;
* the **only new piece is the multiplier band**, which is plain contiguous `q[3*bits+5, 3*bits+5+multBits)`
  — §9's ordinary band reader, not a strided one.

⚠ **SO THE SPEC HALF IS BLOCKED ON ASSEMBLY, NOT ON A MISSING RAIL CAPABILITY.** That is the
opposite of `mmInPlace`'s old status and worth saying plainly, because the two look alike from
outside.

⚠⚠ **NO `spec` BLOCK WAS WRITTEN, DELIBERATELY.** A `spec` is a CLAIM: it must satisfy §8.9 (every
wire the body touches is constrained), and an unverified band boundary here would be a false claim
in a file whose other rows are proved. `modMultInPlace_correct` carries **thirteen** hypotheses
(`SwapSemantics.lean:169-177`) — twelve side conditions plus the `∀ x < N` binder bound — including
`multBits ≤ bits + 1`, `N ≤ 2^multBits`, and BOTH `0 < (a * 2^j) % N` and
`0 < ((N - ainv) % N * 2^j) % N` for every `j < multBits`. Dropping any makes the row false, not
merely unproved. **Transcribe from the theorem, counting them; do not paraphrase.**

## ⚠⚠⚠ TWO OF `GidneySubtractFixup`'s FIVE "PORT" ROWS ARE THE SAME CIRCUIT TWICE — proved 2026-08-24

The port list names five `GidneySubtractFixup` defs as owed. **Two of them are duplicate
definitions of circuits this tree already carries.**

    loadConst        | 0,_ => I | k+1,d => seq (loadConst k d)        (if d.testBit k then X (read_idx k) else I)
    prepareConstRead | 0,_ => I | k+1,c => seq (prepareConstRead k c) (if c.testBit k then X (read_idx k) else I)

Identical but for the name and the binder letter. `prepareMaskedP` is likewise
`prepareMaskedConstRead` with its arguments permuted (`flagIdx` curried first instead of last).

⚠⚠ **AND THE LEDGER COUNTS THE SAME CIRCUIT TWICE — once CARRIED, once OWED.**
`prepareConstRead`/`prepareMaskedConstRead` are `ALREADY-CARRIED`; `loadConst`/`prepareMaskedP` sit
in `PORT`. So the port is measured as owing work that **does not exist**: the `.prog` already
contains this circuit, as `maPrepConst` and `maPrepMasked`.

★ **NO NEW GADGET WAS ADDED, DELIBERATELY.** Writing `maLoadConst` would put a *third* copy of the
same X-wall in the tree. What was added is the four equalities (§16 of `CorpusArithModularAdder`),
so the duplication is a CHECKED fact — and a future session cannot "port" these two rows by writing
the circuit a third time.

⚠ Whether the legacy duplicates should be **deleted** is NOT decided here: `loadConst` and
`prepareMaskedP` have consumers in `GidneySubtractFixup/Correctness.lean`, and the rule is to delete
by CONSUMER COUNT, never by observation. The measurement is recorded; the deletion is the owner's.

★ The other three (`addConstMeasured`, `conditionalAddP`, `gidneyModAddFixup`) are `EGate`-valued —
they carry the MEASURED adder, so they are behind hole H3, not behind effort.

## The honest coverage number

`FormalRV/QParamSpec/QParam/ARITH_PORT_LEDGER.tsv` partitions all **237** circuit-valued defs in
this tree. **178** are `PORT` — they owe a gadget and a spec. Roughly **33** are covered here.

| subfolder | PORT | covered | file |
|---|---:|---:|---|
| `Windowed/` | 46 | 0 | — ⚠ **31 of 48 take the `Adder` record**; monomorphise-or-refuse (PLAN §1). Last, not first. |
| `ModularAdder/` | 28 | ~10 | `ModularAdder/gidney_modadd.prog` |
| `Cuccaro/` (2nd pass) | 10 | 5 more | the SQIR mod-add family, added to `Adder/cuccaro.prog` |
| `RippleCarryAdder/` | 20 | ~14 | via `Adder/gidney.prog` (the *faithful* family) |
| `ModMult/` | 15 | ~5 | `ModMult/modmult.prog` |
| `PowerProductLookup/` | 12 | 0 | — needs `SExpr.idx` (hole H5) |
| `Cuccaro/` | 11 | ~14 | via `Adder/cuccaro.prog` (also covers 14 `ALREADY-CARRIED`) |
| `UnaryLookup/` | 11 | 0 | — needs `SExpr.idx` (hole H5) |
| `MeasuredAdder/` | 8 | 0 | — needs the measurement rule (hole H3) |
| `MeasuredSqrtUnlookup/` | 6 | 0 | — measurement + phase |
| `BabbushQROM/` | 5 | 0 | — phase (hole H4) ⚠ and a satisfiability audit first |
| `ObliviousRunwayAdder/` | 5 | 0 | — ⚠ its headlines are deviation **BOUNDS**; `specTriple` cannot express one (PLAN §3) |
| `Adder/` | 3 | 0 | transport wrappers — need the placement rule (hole H2) |
| `ModExp/`, `Phaseup/`, `ControlledModAdd/`, misc | 7 | 0 | — |

**16 defs get no state spec at all, ever** (`RESOURCE-ONLY` in the ledger): 6 in
`RippleCarryAdderCostSkeleton.lean`, whose own header says *"deliberately-WRONG … Do NOT build on
anything in this file"*, and 4 count-only chains in `ModExpResource.lean`, plus 6 named skeletons.
A state spec over one of those would be **false**, not merely unproved. They are deliberately
absent from `Adder/gidney.prog`.

---

## Two things found while writing these, recorded so they are not rediscovered

**1. The descending loop's lower bound must be the literal `0`.** `Parser.lean:1198` matches
`d.endsWith ">= 0"` and has no other descending arm, so `for n > i ≥ 1:` is a **parse error**
although `00_GRAMMAR.md` §9.2 reads as though any `lo` were allowed. The repo rule is to fix the
spec, never to add syntax, and the fix costs one token — run `j` from `n-2` down to `0` and index
the callee at `j + 1`. `Adder/gidney.prog`'s `gidPropRevPatched` does exactly that.

**2. `assumes none` / `ensures none` are not accepted**, although §7 lists `none` as a value of
both lines: the reader demands a doubly-braced assertion. So a gadget whose contract genuinely
belongs to its parent gets **no `spec` block at all** — which is legal, and is the honest form.
`Adder/gidney.prog`'s four cascades are that case: a cascade's contract is the carry **chain
invariant**, a statement about the whole adder and not about a prefix of it. Writing
`ensures none` for them would have claimed an empty footprint (§8.9) and been false.

---

## What a reviewer should check

* **The layout comment at the top of each file is the contract.** Cuccaro is stride-2 with the
  target on the odd band; Gidney is stride-3. Reading one for the other is the first thing that
  goes wrong, and it is why both are written out.
* **`resource` lines are derived, not measured.** Only `toffoli:`/`t:` are corroborated by a
  shipped Lean theorem. The `clifford:`/`ops:` derivations are written beside each block so they
  can be checked rather than trusted. ⚠ `50_Shor.prog`'s own resource line is **refuted** upstream
  — treat every count here as a claim under review.
* **`ensures` must constrain every wire the body touches** (§8.9). The carry band in
  `gidAdder`'s `ensures` is not decoration: it is the fourth conjunct of `gidney_adder_correct_full`
  and the whole reason the *patched* family exists.
