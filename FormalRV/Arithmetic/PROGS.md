# `.prog` FILES UNDER `FormalRV/Arithmetic/` — WHAT EXISTS, AND WHAT IS STILL OWED

Every `.prog` here is the **readable form** of the `Gate` definitions in the Lean file it names —
QParam for the circuit, QParamSpec for the specification, in the syntax of
[`../QParamSpec/QParam/GRAMMAR.md`](../QParamSpec/QParam/GRAMMAR.md).

**These files are checked, not decorative.** Run:

```
python scripts/checks/check_arith_progs.py         # both readers, through `lake env lean`
python scripts/checks/check_gadget_body_scope.py   # a free name in a body elaborates to 0
python scripts/checks/check_prog_no_dup_gadget.py  # one name, one declaring file
```

⚠ `check_arith_progs.py` must use `lake env lean`, never `lake build`: a `.prog` edit does not
invalidate any olean, so `lake build` replays a stale green. All three discover files **by glob**,
so a new `.prog` is covered the moment it lands.

---

## What each file carries

| file | Lean source | gadgets | spec'd | headline theorem it transcribes |
|---|---|---:|---:|---|
| [`Cuccaro/cuccaro.prog`](Cuccaro/cuccaro.prog) | `Cuccaro/CuccaroAdderDef.lean`, `CuccaroAddConst`, `CuccaroSubConst`, `CuccaroCompare`, `CuccaroModReduce`, `CuccaroSQIRCondAdd`, `CuccaroSQIRStyle`, `CuccaroSQIRDirtyFlag/` | 18 | 17 | `cuccaro_adder_correct_full` |
| [`RippleCarryAdder/gidney.prog`](RippleCarryAdder/gidney.prog) | `RippleCarryAdder/RippleCarryAdderDef.lean` | 15 | 11 | `gidney_adder_correct_full` (`…Correctness.lean:78`) |
| [`ModMult/modmult.prog`](ModMult/modmult.prog) | `ModMult/ModMultDef.lean` (+ `use ../Cuccaro/cuccaro.prog`) | 5 own | 4 | `modmult_inplace_candidate_state_eq` (`…/InverseAndInPlace.lean:87`) |
| [`ModularAdder/gidney_modadd.prog`](ModularAdder/gidney_modadd.prog) | `ModularAdder/Gidney/Def.lean` (+ `use ../RippleCarryAdder/gidney.prog`) | 15 own | 3 | `controlledModAddConst_correct` (`Gidney/Correctness.lean:59`) |
| [`ObliviousRunwayAdder/runway.prog`](ObliviousRunwayAdder/runway.prog) | `RunwayAdderFunctional/{TwoSegment,KSegment}.lean` (+ `use ../Cuccaro/cuccaro.prog`) | 5 own | 3 | — ⚠ the headline is a deviation BOUND (see below) |
| [`Adder/transport.prog`](Adder/transport.prog) | `Adder/Gidney.lean` (+ `use ../RippleCarryAdder/gidney.prog`) | 1 own | 0 | — ⚠ **1 of the folder's 3 PORT rows; the other two are REFUSED, see §Adder below** |

## ★ WHERE THE PROOFS LIVE — **under `FormalRV/Arithmetic/`, with the `.prog` files** (2026-08-24)

The four binding modules moved from `FormalRV/QParamSpec/` to
[`Corpus/`](Corpus), by owner's instruction: the Arithmetic port's proofs belong beside the
`.prog` files they are about, not in the spec tree.

    FormalRV/Arithmetic/Corpus/CorpusArithCuccaro.lean       (was FormalRV/QParamSpec/…)
    FormalRV/Arithmetic/Corpus/CorpusArithGidney.lean
    FormalRV/Arithmetic/Corpus/CorpusArithModularAdder.lean
    FormalRV/Arithmetic/Corpus/CorpusArithModMult.lean

⚠ FILE NAMES AND NAMESPACES ARE UNCHANGED ON PURPOSE — only the path moved. Every prose reference
in `QParam/Elab.lean`, `CorpusRail` and this file stays valid, and nothing that greps by name breaks.

⚠⚠ **THE MOVE HAD TWO WAYS TO SILENTLY CORRUPT THE LEDGER, AND BOTH WERE FIXED IN THE SAME CHANGE.**
`build_arith_ledger.py` walks `FormalRV/Arithmetic/` for LEGACY DEFS and `FormalRV/QParamSpec/` for
the PINS that carry them. Moving proof modules under `Arithmetic/` would have

1. **lost every pin** they hold (the corpus-mentions walk would no longer see them) — the exact
   failure the 2026-08-23 restructure caused, which took `ALREADY-CARRIED` from 24 to 7 silently; and
2. **invented rows** — their `Gate`-valued corpus gates (`maRegSwapG`, `maModMultConstG`, …) would be
   scanned as Arithmetic defs *owing a port*, inflating the 237-row partition with the port's own
   output.

The scan boundary is now **structural** — `Arithmetic/Corpus/` is excluded from the def walk and
included in the pin walk — so it keeps holding as more proof modules land.
★ **THE ACCEPTANCE TEST FOR THE MOVE WAS THAT THE LEDGER DOES NOT MOVE**: PORT 159 /
RESOURCE-ONLY 16 / EXCLUDED-BY-RULE 26 / ALREADY-CARRIED 36, **zero category changes**. A pure
relocation that changes a coverage number has broken something.

---

**Read `Cuccaro/cuccaro.prog` first.** It is the base of the other two and carries the layout
convention every file here uses.

---

## ★★ WHICH ROWS ARE **PROVED**, not merely written

A `.prog` block is a *claim* only once a Lean theorem is discharged **about its parse**. That
binding lives in [`Corpus/CorpusArithCuccaro.lean`](Corpus/CorpusArithCuccaro.lean),
which is imported by `FormalRV/QParamSpec.lean` — so it is built, not green-and-dead.

| block | theorem | what closes it |
|---|---|---|
| `ccAdder` | `ccAdder_correct` / `ccAdder_meets_its_spec` | `CorpusRail` §12c + `cuccaro_adder_correct_full` |
| `ccPrepareConstRead` | `ccPrep_correct` / `ccPrep_meets_its_spec` | `CorpusRail` §12c + `cuccaro_prepareConstRead_at_read` |
| `gidFinalCxCascade` | `gidFinalCx_correct` / `gidFinalCx_meets_its_spec` | `CorpusRail` §12c + `gidney_final_cx_cascade_applyNat` / `_target_action` / `_preserves_read` |
| `gidAdder` | `gidAdder_correct` / `gidAdder_meets_its_spec` | `CorpusRail` §12c + **`gidney_adder_correct_full`** + `gidney_target_val_testBit` |
| `maModAddConst` | `maModAddConst_correct` / `_meets_its_spec` | `CorpusRail` §12c (`specTriple_of_gate_transplant`) + the FILE-LOCAL **`maRegister_basisOf`** (`:611`) + **`modAddConstGate_state_eq`** |

⚠ That row used to be credited to `CorpusRail` §11b `basisOf_ketConst_of_agrees`. **Checked 2026-08-24: that name does not occur in `CorpusArithModularAdder.lean` at all.** §11b is real and is on the rail; the band→`adder_input_F` bridge this row actually uses is the file-local one, and that is the one a multiplier row should reuse.

(the Gidney row lives in [`Corpus/CorpusArithGidney.lean`](Corpus/CorpusArithGidney.lean),
the modular one in [`Corpus/CorpusArithModularAdder.lean`](Corpus/CorpusArithModularAdder.lean))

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

Bound in [`Corpus/CorpusArithModMult.lean`](Corpus/CorpusArithModMult.lean).
`modmult.prog` opens `use ../Cuccaro/cuccaro.prog` and its steps call `ccCtrlModAddConst`, so the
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
[`Corpus/CorpusArithCuccaro.lean`](Corpus/CorpusArithCuccaro.lean) §M–§M7:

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

## ✨ `ObliviousRunwayAdder/runway.prog` — WHY THIS FOLDER WAS CHEAP, AND WHERE ITS SPEC STOPS

Added 2026-08-24, the first `.prog` in a folder that had none. It cost almost nothing, and the
reason is worth reusing: **`cuccaroAdder.circuit` is `fun n q => cuccaro_n_bit_adder_full n q`**
(`Adder/Cuccaro.lean:147`), and that is exactly what `ccAdder` already transcribes and proves. So
all five defs are `ccAdder` at a shifted base, and the file is one `use` line plus five blocks:

| gadget | Lean def |
|---|---|
| `orwSegAdd` | `segAdd` (`KSegment.lean:40`) — `ccAdder(gSep+1, j*(2*gSep+3))` |
| `orwRunwayAddK` | `runwayAddK` (`:44`) — ⚠ the `ascGate` shape again; §12b‴ applies verbatim |
| `orwLowAdd` / `orwHighAdd` | `lowAdd` / `highAdd` (`TwoSegment.lean:38,41`) |
| `orwRunwayAdd2` | `runwayAdd2` (`:45`) |

★ **THE THREE LEAF BLOCKS CARRY A SPEC; THE TWO COMPOSITES DO NOT, AND THAT IS THE HONEST SPLIT.**
Each leaf's contract IS `ccAdder`'s at a shifted base — a faithful transcription of
`cuccaro_adder_correct_full`, not a conjecture. The composites' headline is an **oblivious-carry
deviation BOUND** (the runway is deposited and deliberately NOT folded), and `specTriple` cannot
express a bound — so they get no `spec`, which is the form this file already uses for a contract
that is not a state equality.

⚠ `requires 0 < gSep` appears on all three leaves. For `orwHighAdd` it is FORCED (`ccAdder` needs
`0 < n` and there `n = gSep`). For the other two `n = gSep+1` is positive anyway, so it is a
MODELLING choice, not a necessity: at `gSep = 0` a segment has no data bits and is nothing but its
runway. Recorded rather than left to look load-bearing.

## ⚠⚠⚠ `Adder/transport.prog` — AND A SIXTH RAIL HOLE, MEASURED: **A CONDITIONAL WIRE MAP IS SINGLE-LEVEL ONLY**

Added 2026-08-24. The folder has **3 PORT rows**; this file ports **one** and refuses two, with the
reason measured by a positive *and* a negative control rather than read off the parser.

### What was ported

| gadget | Lean def | shape |
|---|---|---|
| `adGidneyAt` | `gidneyCircuit` (`Adder/Gidney.lean:541`) | `bits=0 → skip` · `bits=1 → CX` · `bits≥2 → gidAdder @ shift(base)` |

⚠ **THE HANDOFF SAID ALL THREE `Adder/` ROWS ARE `relabelGate <map> (cuccaro_n_bit_adder_full n q)`.
THAT IS FALSE FOR THIS ONE.** `gidneyCircuit` is a three-way `match` on `n` over the **Gidney**
adder with `Gate.shiftBy`, not a Cuccaro relabel — so it needs no conditional map at all: `shiftBy`
**is** `@ shift(b)`, and the `match` is two nested compile-time `if`s.

★ **THE PARSE WAS READ, NOT ASSUMED** (`GadgetEnv.find … |>.body` under `prog_env`):

```
ite (nonzero bits)
    (ite (nonzero (bits - 1)) (call "gidAdder" [bits] (gen (base + #i))) (CX base (base+1)))
    skip
```

`skip` is `Gate.I`, so the `n = 0` arm is exact. Written with `!=` on purpose: `GPred` has no
negation and a `=` test would have been normalised into the **branch ORDER**, silently.

### ⚠⚠⚠ Why the other two rows are REFUSED — and it is a PARSER limit, not a grammar one

* `contiguousAdderCircuit` (`Adder/ContiguousTransport.lean:234`) `= relabelGate (deinterleave n q) …`
* `relocatedAdderCircuit` (`Adder/RelocatedTransport.lean:106`) `= relabelGate (relocate accBase addBase n) …`

`relabelGate` **is** an `@ map` — the handoff is right about that. But `deinterleave`
(`ContiguousTransport.lean:173`) and `relocate` (`RelocatedTransport.lean:38`) are each a
**five-branch** conditional, and:

> **`Parser.lean:737–747` supports exactly ONE level of conditional.** `(drp s 3).splitOn " then "`
> and `rest.splitOn " else "` are plain string splits with **no depth tracking** (unlike
> `splitCommas`, which does track depth), and each demands exactly two parts. A nested `if` puts a
> second `" then "`/`" else "` in the string and the match falls through.

⚠ Additionally `parseMapDef` (`Parser.lean:1356`) splits the whole map line on `"="` and requires
**exactly one**, so a test spelled `(p - q) % 2 = 1` is refused before the conditional is even
reached. `ifLt` only compares with `<`, which is the workable spelling — but it does not lift the
nesting limit.

### ★★ THE CONTROLS — both run through `lake env lean`, neither read off the source

| control | map body | verdict |
|---|---|---|
| **POSITIVE** | `map band(n, a)(i) = if i < n then i else a + i - n` | **PARSES** (2 gadgets) |
| **NEGATIVE** | `map deint(n, q)(i) = if i < q then i else if i < q + 1 then q + 2 * n else i` | **REFUSED** — `malformed conditional (expected 'if x < y then a else b')` |

★★★ **THE POSITIVE CONTROL IS ITSELF A FINDING: A SINGLE-LEVEL CONDITIONAL MAP IS LEGAL AND THE
CORPUS HAS NEVER USED ONE.** Every `map` in every `.prog` in this repo is one of exactly two
shapes — `id()(i) = i` and `shift(b)(i) = b + i`. The multi-band placement
`i ↦ if i < n then i else anc + (i - n)` that `GateLang.lean:275`'s `ifLt` docstring says the
constructor was **added for** has never been written at the surface. So the capability is live,
reachable, and unexercised.

### ★★★ THIS TURNS THE `Nat → Nat` "LANGUAGE WALL" INTO A DECIDABLE CRITERION

The ledger flags **48 rows** as `WALL: non-ℕ formal 'Nat → Nat'` and the handoff files them all
under one open question (H5, `@ map` / `SExpr.idx`). They are not one question. A `Nat → Nat` index
map is expressible as an `@ map` **iff** it is unconditional arithmetic over `+ - * // % ^`, or a
**single** `if x < y then a else b` over those — `max`/`min` may be nested freely (they desugar to
`ifLt` through the depth-aware `asCall`/`splitCommas` path, `Parser.lean:757–763`), but a written
`if` may not. Anything needing two or more genuine band splits — `deinterleave`, `relocate`, and
by inspection `BabbushQROM`'s `addr`/`word`/`anc` — is blocked on this one parser detail.

⚠ **THE FIX IS A PARSER REPAIR, NOT A GRAMMAR EXTENSION, AND IT WAS NOT MADE HERE.** `GExpr.ifLt`
already exists and nested conditionals already denote; `GRAMMAR.md` §1 already documents
`if … then … else` (`define lt(x, c) = if x < c then 1 else 0`). Only the two `splitOn`s need to
become depth-aware, exactly as `splitCommas` already is. That touches every reader, so it is a
separate judgement and is **recorded, not taken** — per the standing rule that a wrong lemma (or a
silently-widened reader) on the rail is worse than a missing one.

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
(`:51`) the **even** one. Throughout `Cuccaro/cuccaro.prog`, `v` names the target and `u` the read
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

### `Cuccaro/cuccaro.prog`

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

### `RippleCarryAdder/gidney.prog`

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
| `mmConstGate` | `modmult_const_gate` (`:50`) — ascending fold; **this is `Shor.prog`'s `modMulConst`**, whose circuit obligation is proved (`CorpusShor` `modMulConst_lower_G`) | ❌ `mmConstGateG_ne_legacy` |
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

## ✅ THE LEDGER'S PIN TEST IS FIXED (2026-08-24) — it used to score a LINE, now it scores a DECLARATION

`build_arith_ledger.py`'s header promised a row is `PINNED` *"only when that occurrence is inside a
`_lower` pin, a `gateCom` bridge or an `abbrev` alias"*. The implementation was a per-LINE regex
over UNSTRIPPED source:

```python
PIN_CTX = re.compile(r'_lower|gateCom|^abbrev|:=\s*$|rfl')   # applied per LINE, comments and all
```

It was wrong in **both** directions, measured on real rows:

1. **PROSE COUNTED AS CODE.** A docstring naming a legacy def beside `gateCom` or `rfl` scored as a
   pin — *including sentences whose content was that no such equality exists*. Three false credits
   in three consecutive rows (`modMultConstGate`, `mult_target_swap_aux`, `modMultInPlace`), every
   one from a comment explaining a proof. Explaining a proof means naming the legacy def and a
   tactic in one breath, so the metric penalised exactly the documentation this repo asks for.
2. **PROOF STYLE DECIDED COVERAGE.** `:=\s*$` matches a term-mode statement line and never a
   tactic-mode one, so two SIBLING theorems — both a literal `corpusGate = legacyDef` — got
   opposite verdicts:

```
maRegSwapG    n offA offB = register_swap         n offA offB := by   ->  DEMOTED
maRevRegSwapG n offA offB = reverse_register_swap n offA offB :=      ->  PINNED
```

### The fix

Strip comments; then score the **declaration** a mention sits in, and only when the mention is in
that declaration's **statement**. A name in a comment is never a pin, a name in a proof body is
never a pin, and where the line breaks fall is irrelevant. A statement pins when it is an `abbrev`
alias, a `_lower`/`gateCom`/`toBaseCom` circuit obligation, or a term equality — and **not** when it
is an `applyNat` ACTION bridge (§6c exhibits gates that agree on `applyNat` and differ as terms) or
a disequality (those are refutations and carry no `=`).

### What moved, and every one checked by hand

| def | was | now | why |
|---|---|---|---|
| `mult_target_swap` | PORT | CARRIED | `maMultTargetSwapG_eq` — a genuine term pin, missed because its proof is tactic-mode |
| `register_swap` | PORT | CARRIED | `maRegSwapG_eq`, same |
| `loadConst` | PORT | CARRIED | `loadConst_eq_prepareConstRead` / `_eq_ascGate` (§16) |
| `prepareMaskedP` | PORT | CARRIED | `prepareMaskedP_eq_prepareMaskedConstRead` / `_eq_ascGate` (§16) |
| `modmult_MCP_gate` | PORT | CARRIED | a real `toGate? … = some (…)` obligation whose line ends `:= by` |
| `modmult_swap_acc_mult` | PORT | CARRIED | a real `= some (modmult_swap_acc_mult bits) := by` obligation |
| `gidney_adder_bit_step_faithful_last` | PORT | CARRIED | `gidLastG (J+1) = …_last (J+1) := by`, a term pin |
| `subConstGate` | CARRIED | PORT | its only mention is `maSubConstG_applyNat`, an ACTION bridge that ended `:=` |
| `gidney_adder_bit_step_faithful_first` | CARRIED | PORT | `gidFirstG_applyNat`, an action bridge ending `:= rfl` |
| `…_first_reverse_patched` | CARRIED | PORT | ditto |

**PORT 164 → 159, ALREADY-CARRIED 31 → 36, DEMOTED 24 → 20.** Seven genuine pins that were
invisible are now counted; three action bridges that were miscounted as pins no longer are.

⚠⚠ **THE FIRST VERSION OF THE FIX HAD THE OLD BUG BACK, AND A NEGATIVE CONTROL CAUGHT IT.** Testing
`'=' in statement` credited every statement ending in `:=` — **because `:=` contains `=`** — which is
proof style deciding coverage all over again, and it credited a REFUTATION:
`mmInPlaceG 2 3 1 1 ≠ modmult_inplace_candidate 2 3 1 1 := by decide` scored the legacy def as
PINNED. `_statement_core` now strips the proof-introducer and every operator that merely *contains*
an `=` (`=>`, `==`, `<=`, `>=`) before testing, and rejects `≠`/`¬` outright.

★ **REGRESSION GUARD, RUN:** zero `ALREADY-CARRIED` rows are now credited by a line that starts a
comment. And two controls that look wrong are right — `modmult_inplace_candidate` and
`modmult_step_gate` stay carried, but on `Audit/Vanilla/Proof.lean`'s genuine `gateCom` obligations,
not on the `≠`.

⚠ **ONE CONSERVATISM IS LEFT DELIBERATELY IN PLACE.** The name match excludes a DOTTED occurrence
(`Namespace.foo` does not match `foo`), so a fully-qualified reference is invisible. That is why §16
of `CorpusArithModularAdder` uses a selective `open` — the pins for `loadConst`/`prepareMaskedP` are
real and should be counted. Relaxing the lookbehind is a separate judgement and was NOT made here.

## ★★★ §12b‴ — THE ASCENDING-FAMILY META-RULE, and ten inductions deleted

*"A legacy `| 0 => I | k+1 => seq (aux k) (cell k)` recursion IS `ascGate cell`"* — proved ONCE on
the rail (`CorpusRail` §12b‴ `ascGate_of_recursion`), **axiom-free**.

⚠⚠ **IT EXISTED TEN TIMES BY HAND BEFORE IT EXISTED ONCE.** `prepareConstRead_eq_ascGate`,
`prepareMaskedConstRead_eq_ascGate`, `sqir_prepareMaskedConstRead_eq_ascGate`,
`gidney_final_cx_eq_ascGate`, and six added 2026-08-24 for the multiplier and the three swap
families — every one the same four lines. **The induction never varied.** Only the cell-level tidy
did, and a cell fact belongs in a hypothesis, not inside a fold.

★ Both hypotheses are `rfl` for every recursion of that shape, because that shape *is* `ascGate`'s.
A family whose cell is spelled differently (`cond`/`bif` vs `if … = true`, `read_idx k` vs `3*k`)
now pays for the difference exactly once, at `hs`. **11 call sites, 4 files.**

★ MEASURED CONSEQUENCE, not just tidiness: three instances became **axiom-free** that were not
(`maRegSwapG_eq`, `maRevRegSwapG_eq`, `gidney_final_cx_eq_ascGate` — the hand inductions were
dragging `propext`/`Quot.sound` in). And the ledger did **not** move: proofs changed, statements did
not, so coverage is identical — which is the check that the collapse was semantics-preserving.

⚠ THE ONE TRAP, HIT THREE TIMES WHILE DOING IT: the meta-rule leaves the LEGACY side FOLDED at
`k+1`. A tidy written for the old peeled goal (`unfold …; by_cases …; rfl`) rewrites only the corpus
cell and fails. Either state the `show` with the legacy side UNFOLDED, or name the bool split and let
`simp` unfold the recursion (`cases hb : … <;> simp [legacyDef, cellDef, hb]`).

⚠ **NOT YET CONSOLIDATED — the sibling shapes.** Six inductions remain in the Arith corpus and are a
DIFFERENT shape: the `applyNat`-level action folds (`ascGate_prop_applyNat`,
`applyNat_ascGate_swapFold`, `maModMultConstG_applyNat_aux`) and the DESCENDING `downGate` family
(`cuccaro_maj_chain_inv_eq_downGate`, `applyNat_downGate_seed`, `downGate_propRev_applyNat`). The
descending one is the obvious next meta-rule — same argument, `downFrom`'s seed instead of `I`.

## ⚠⚠⚠ RETRACTED — "`BaseUCom`-valued, a different IR from the `Circ`→`Gate` path" IS FALSE

I wrote that about `ModExp/` and `Phaseup/` as though their `BaseUCom` type made them unportable.
**It is backwards, and the definitions say so in one line each:**

```
our_modmult_family bits N a ainv multBits i
  = Gate.toUCom dim (modMultInPlaceShor bits N (a^(2^i) % N) (ainv^(2^i) % N) multBits)

splitPhaseLookup dim F w1 w2 base                       -- = `phaseup`
  = UCom.seq (UCom.seq (Gate.toUCom dim (oneHotRead w1 w2 base))
                       (czPhaseLoLookup dim F w1 w2 base))
             (Gate.toUCom dim (oneHotRead w1 w2 base))
```

★★ **`BaseUCom` IS A COMPILATION TARGET REACHED *FROM* `Gate`, NOT A RIVAL SOURCE IR.**
`Gate.toUCom` is the arrow. Every one of these is built out of `Gate`s and then compiled; the
`Gate`-level twins even exist under their own names (`splitPhaseLookupSkeleton`,
`phaseupSkeleton`). So the port is the ordinary one — write the `.prog` for the `Gate`, and the
`BaseUCom` sits one step downstream of it.

⚠ **THE LESSON IS THE ONE THIS FILE KEEPS RE-LEARNING: A DEF'S TYPE IS NOT ITS BLOCKER.** I read
`: BaseUCom` in a signature and inferred a second rail without opening the body — the same mistake
as reading a wrapper theorem and concluding a row was unprovable (`modAddConst_correct`, above).
**There is ONE canonical path and every folder is on it.** No folder is exempt for being
`BaseUCom`-valued, and no `.prog` may be skipped on that ground.

⚠ SEPARATELY, AND STILL TRUE: `ControlledModAdd/Generic.lean:93`'s `impl` is
`fun c => I.gate s.bits s.modulus s.addend c.controlIdx` — a projection out of an `(I : Impl)`
RECORD, i.e. a contract INTERFACE, not a circuit. That is the same class as `Windowed/`'s `*Of`
family (`(A : Adder)`), and it is arguably mis-binned as `PORT` rather than `EXCLUDED-BY-RULE`;
a record projection is no more a circuit than `A.circuit` is.

## ✅ THE `.prog` SWEEP IS COMPLETE — 16 OF 16 SUBFOLDERS (2026-08-24)

**Every subfolder under `FormalRV/Arithmetic/` carries a `.prog`, and all 16 files survive both
readers** (`check_arith_progs` 16/16, through `lake env lean`). ⚠ COMPLETE means *the folder has a
checked transcription of what the language can express*; it does NOT mean every ledger row is
transcribed, still less proved. The refusals are named below, each with a measured cause.

| folder | `.prog` | note |
|---|---|---|
| `Cuccaro/` | ✅ `cuccaro.prog` | 23 gadgets |
| `RippleCarryAdder/` | ✅ `gidney.prog` | 15 |
| `ModularAdder/` | ✅ `gidney_modadd.prog` | 15 own |
| `ModMult/` | ✅ `modmult.prog` | 5 own |
| `ObliviousRunwayAdder/` | ✅ `runway.prog` | 5 own |
| `Adder/` | ✅ `transport.prog` | 1 of 3 rows; 2 refused — nested conditional map |
| `UnaryLookup/` | ✅ `unarylookup.prog` | 10 own — the prefix-AND ladder, the iteration, and `grayWalk` |
| `BabbushQROM/` | ✅ `babbushqrom.prog` | 7 own — `qromTree` + an EXPLICIT reverse (see below) |
| `Windowed/` | ✅ `windowed.prog` | 9 own — built ON `unarylookup.prog`, which is why it had to wait |
| `ModExp/` | ✅ `modexp.prog` | 2 own — `maModMultInPlace` at the squared constants |
| `Phaseup/` | ✅ `phaseup.prog` | 4 own — ★ `oneHotRead` IS `grayWalk`, so no new lookup rail |
| `ControlledModAdd/` | ✅ `ctrlmodadd.prog` | its one row is an INTERFACE; the file names the BACKEND |
| `ModAddReg/` | ✅ `modaddreg.prog` | ⚠ ZERO ledger rows — records and readings only, no circuit |
| `MeasuredAdder/` | ✅ `MeasAdder.prog` | **MOVED** from `QParamSpec/Corpus/MeasAdder/` |
| `MeasuredSqrtUnlookup/` | ✅ `measuredsqrt.prog` | 3 own — the measured word-uncompute, in full |
| `PowerProductLookup/` | ✅ `powerproduct.prog` | 2 own — the rest refused, `T` and `Finset` (below) |

### ⚠⚠ THE MOVE — `MeasAdder.prog`, AND THE TWO HARDCODED LISTS THAT WOULD HAVE BROKEN

`git mv` to `MeasuredAdder/`, then **four** referrers updated, not one: `Corpus/MeasAdder/Proof.lean`
(3 `from "…"` sites) **and two scripts carrying HARDCODED path lists** —
`scripts/lean_checks/CompileAllProgs.lean:41` and `scripts/probes/ProbeRecRegress.lean:27`. That is the
rename-disables-a-script pattern again; a glob would not have needed touching.
✅ `lake build FormalRV.QParamSpec.Corpus.MeasAdder.Proof` → **exit 0 (3707 jobs)**, so the binding
survived, and ★ **THE LEDGER DID NOT MOVE** (the acceptance test for any relocation).

### THE REFUSALS, AND WHAT EACH IS ACTUALLY BLOCKED ON

* `Adder/` `contiguousAdderCircuit`, `relocatedAdderCircuit` — `deinterleave` / `relocate` are
  FIVE-branch maps; the reader takes ONE level (§`Adder/transport.prog` above).
* `PowerProductLookup/` — TWO independent walls. (1) `gidneyAND` (`Core/GidneyAND.lean:50`) contains
  a **positive-sign `T`**, and `Rz(q,j) = diag(1, ω(-1, 2^(j+1)))` has a FIXED sign, so no `Rz`
  denotes it; writing `CCX` would be the logical Toffoli, a DIFFERENT circuit. (2) the 49 cross
  stages are indexed by a Cartesian product of `Finset` monomial supports, and a gadget formal is
  a natural number. The coefficient-word writes ARE faithful and are transcribed.
* `MeasuredSqrtUnlookup/` `babbushQROMRead` stage — needs a SECOND `use` with headers; see below.
* `ModExp/` `modexpOracleFamily` — takes `gate : Nat → Nat → Gate`, a function argument.

### ⚠⚠⚠ THREE READER LIMITS FOUND BY THIS SWEEP, EACH WITH A CONTROL PAIR

1. **`uncompute` CANNOT NAME A SELF-RECURSIVE GADGET — AND THE ERROR MESSAGE IS FALSE.**
   `reverseClosureOk` (`Parser.lean:1851`) walks `callsOf` on a fuel of **32** (`:2618`); a self-call
   burns it and yields `false`, reported as *"contains an `Rz`, whose adjoint no `Rz` denotes"*.
   CONTROL: a flat gadget uncomputes fine; a self-recursive one with **no `Rz` and no `measure`** is
   refused as containing an `Rz`. So `bqLookupAdd` spells an explicit `bqTreeRev` mirror instead —
   `reverse (seq a b) = seq (rev b) (rev a)`, and every gate in the tree is self-inverse.
2. **`arrays` IS MISSING FROM THE SPEC READER'S LOGICAL-LINE KEYWORDS** (`QParamParser.lean:941`
   lists define/params/amps/map/gadget/program/spec/use). An `arrays` line is absorbed into the line
   before it — harmless after `params`, which is why `Lookup` never noticed, but after a `use` it
   corrupts the include and the file is refused with an error **from the included file**
   (`` `if` without `then`: if y `` — that is `cuccaro.prog:13`'s `cmpGE`).
   CONTROL: `use`+`arrays` refused; `use`+`params`+`arrays` passes. **Always put `params` first.**
3. **A FILE MAY CARRY ONLY ONE `use` WHOSE TARGET HAS HEADER LINES.** A second such `use` drops
   `params`/`arrays`/`map` where the reader expects a `gadget`. No file in the repo had ever had two
   `use` lines, so this had never been exercised.
   CONTROL: two `use`s with a header-free second target → passes; headerful → refused; and a
   transitive CHAIN `a → b → c` → **passes**. So `windowed.prog` reaches `ccAdder` by chaining
   through `unarylookup.prog`. ⚠ **That edge is a WORKAROUND, not a dependency** —
   `UnaryLookupDefinitions.lean` does not import Cuccaro — and it is labelled as such in the file.

★ **THE AFFINE-FAMILY DEVICE IS WHAT MADE THE LOOKUP FOLDERS PORTABLE.** A `pos : Nat → Nat`
argument is not a wall when the family is affine: carry it as `posBase + posStride * j` (and, for
BabbushQROM, three of them). That covers every consumer in this repo — `ulookup_word_idx` at
stride 1, `addendIdx` at stride 2, `oneHotRead`'s `base + h` — and it is the same device
`Lookup`'s `posSeg` already used. It does NOT cover a non-affine family; `deinterleave` is the
counterexample, and it is refused above.

★ **THE TWO RULES THIS SWEEP KEEPS HITTING**, both learned the hard way above:
1. **CHECK WHETHER IT IS ALREADY TRANSCRIBED BEFORE WRITING.** `Cuccaro/`, `RippleCarryAdder/` and
   `MeasuredAdder/` all had their `.prog` sitting in another folder. A new file would have been a
   SECOND RAIL, not coverage.
2. **A DEF'S TYPE IS NOT ITS BLOCKER.** `BaseUCom` is `Gate.toUCom` of a `Gate`; `relabelGate` is an
   `@ map`. Open the body before declaring a folder blocked.

## The honest coverage number

`FormalRV/QParamSpec/QParam/ARITH_PORT_LEDGER.tsv` partitions all **237** circuit-valued defs in
this tree.  As of 2026-08-24, after the pin-test fix above: **PORT 159 / RESOURCE-ONLY 16 / EXCLUDED-BY-RULE 26 / ALREADY-CARRIED 36**, with 20 of the PORT rows DEMOTED (mentioned in a `Corpus*.lean` but not pinned).

⚠ The `178` this line used to quote predates both the 2026-08-23 corpus restructure and the pin-test fix; **regenerate rather than quote** — `python scripts/generators/build_arith_ledger.py`, then read the COUNTS.  `--check` exits 1 on drift.

| subfolder | PORT | covered | file |
|---|---:|---:|---|
| `Windowed/` | 46 | 0 | — ⚠ **31 of 48 take the `Adder` record**; monomorphise-or-refuse (PLAN §1). Last, not first. |
| `ModularAdder/` | 28 | ~10 | `ModularAdder/gidney_modadd.prog` |
| `Cuccaro/` (2nd pass) | 10 | 5 more | the SQIR mod-add family, added to `Cuccaro/cuccaro.prog` |
| `RippleCarryAdder/` | 20 | ~14 | via `RippleCarryAdder/gidney.prog` (the *faithful* family) |
| `ModMult/` | 15 | ~5 | `ModMult/modmult.prog` |
| `PowerProductLookup/` | 12 | 0 | — needs `SExpr.idx` (hole H5) |
| `Cuccaro/` | 11 | ~14 | via `Cuccaro/cuccaro.prog` (also covers 14 `ALREADY-CARRIED`) |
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
absent from `RippleCarryAdder/gidney.prog`.

---

## Two things found while writing these, recorded so they are not rediscovered

**1. The descending loop's lower bound must be the literal `0`.** `Parser.lean:1198` matches
`d.endsWith ">= 0"` and has no other descending arm, so `for n > i ≥ 1:` is a **parse error**
although `GRAMMAR.md` §9.2 reads as though any `lo` were allowed. The repo rule is to fix the
spec, never to add syntax, and the fix costs one token — run `j` from `n-2` down to `0` and index
the callee at `j + 1`. `RippleCarryAdder/gidney.prog`'s `gidPropRevPatched` does exactly that.

**2. `assumes none` / `ensures none` are not accepted**, although §7 lists `none` as a value of
both lines: the reader demands a doubly-braced assertion. So a gadget whose contract genuinely
belongs to its parent gets **no `spec` block at all** — which is legal, and is the honest form.
`RippleCarryAdder/gidney.prog`'s four cascades are that case: a cascade's contract is the carry **chain
invariant**, a statement about the whole adder and not about a prefix of it. Writing
`ensures none` for them would have claimed an empty footprint (§8.9) and been false.

---

## What a reviewer should check

* **The layout comment at the top of each file is the contract.** Cuccaro is stride-2 with the
  target on the odd band; Gidney is stride-3. Reading one for the other is the first thing that
  goes wrong, and it is why both are written out.
* **`resource` lines are derived, not measured.** Only `toffoli:`/`t:` are corroborated by a
  shipped Lean theorem. The `clifford:`/`ops:` derivations are written beside each block so they
  can be checked rather than trusted. ⚠ `Shor.prog`'s own resource line is **refuted** upstream
  — treat every count here as a claim under review.
* **`ensures` must constrain every wire the body touches** (§8.9). The carry band in
  `gidAdder`'s `ensures` is not decoration: it is the fourth conjunct of `gidney_adder_correct_full`
  and the whole reason the *patched* family exists.
