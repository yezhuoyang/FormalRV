# NEXT SESSION — FINISH THE RESOURCE COLUMN, THEN THE SEMANTIC ONE

**Your goal: every gadget under `FormalRV/` carries a spec, and every spec is DISCHARGED.**
Resource first, semantics second. Consolidate the unique proof path as you go — that is not a
side quest, it is the thing that makes the campaign finite.

Session of 2026-08-24 took the resource column from **0 proved to 53**; the next took **53 → 62**;
2026-08-25 took **62 → 65** by closing the call-cell rail hole, and found six MORE rows carrying a
wrong number. A second pass the same day took **65 → 87** — `cuccaro.prog` CLOSED (23/23) and
three `unarylookup.prog` rows — by refuting a recorded blocker that had stalled fourteen rows
across two sessions. A third and fourth pass took **87 → 100**, closed the LAST ordinary row, and
**opened the self-recursion blocker that gated seventeen** —  has consumers now.
Each session found most of §3 stale. This is what all five learned.

---

## 0. RUN THESE FIRST — do not trust any number below

```
PYTHONIOENCODING=utf-8 python scripts/census_resource_columns.py  # 20 Arithmetic OPEN
PYTHONIOENCODING=utf-8 python scripts/check_arith_progs.py                      # expect 16/16
python scripts/check_orphan_docstring.py                                        # expect 0
```

### ⚠⚠⚠ THE ARITHMETIC WORK LIST, MEASURED 2026-08-25 (FIFTH PASS) — 5 rows

Regenerate before trusting it: `python scripts/census_resource_columns.py`.

| file | open | shape |
|---|---|---|
| `MeasuredSqrtUnlookup/measuredsqrt.prog` | 3 | ⛔ **A** for all three; **B** for two of them |
| `Windowed/windowed.prog` | 1 | ⛔ **B** — `wdGrayWindowedMul` only |
| `Adder/transport.prog` | 1 | ⛔ **C** — `adGidneyAt`, `@ shift(base)` |

`cuccaro.prog` (23/23), `gidney_modadd.prog`, **`unarylookup.prog` (10/10)**,
**`phaseup.prog` (5/5)**, **`babbushqrom.prog` (7/7)**, `modmult.prog`, `modexp.prog` and
`30_MeasAdder.prog` are COMPLETE. `windowed.prog` is 8/9.

**THERE ARE EXACTLY THREE REMAINING OBSTRUCTIONS, AND THEY ARE NAMED.** Nothing else is left.

#### ⛔ A — a callee's `_cost` lemma pinned to ONE `prog_env`

`phPhaseupSkeleton_cost` is stated at `phG`; `measuredsqrt.prog` elaborates at its own env.
**The fix is NOT to re-prove it** — see `CorpusArithResourceGrayWalk` §1, where `ulGrayWalk` was
generalised to an arbitrary `G` with ONE hypothesis:

```lean
abbrev gwHas (E : GadgetEnv) : Prop :=
  GadgetEnv.find E "ulGrayWalk" = GadgetEnv.find ulG "ulGrayWalk"
theorem phG_has_gw : gwHas phG := rfl          -- the whole crossing, in every using file
```

⚠⚠⚠ **DO NOT REACH FOR `rfl` TRANSPORT — IT DOES NOT WORK AND THE MEMORY THAT SAID IT DOES IS NOW
CORRECTED.** `elabAt` matches FUEL first, so at symbolic fuel both sides are stuck before
`GadgetEnv.find` is consulted and the goal needs `phG ≡ ulG` — false, 37 gadgets against 10.
MEASURED as an `example … := rfl`; it fails.

Cost of the generalisation, measured on `ulGrayWalk` (commit `2bf47506`): every `rfl`/`show` that
CROSSES A CALL becomes `rw [elab_call_idM (hG.trans rfl) _ rfl]` + `rfl`. ~15 lines. Everything
else is unchanged, because `elabAt` needs no lookup for `ite`/`seq`/primitives.
⚠ `E.find` does NOT resolve by dot-notation (`GadgetEnv` is `abbrev … := List GadgetDef`, so Lean
looks for `List.find`) — write `GadgetEnv.find E n`.

Phaseup needs three such names: `phPhaseWalkSkeleton`, `phOneHotRead`, `phPhaseupSkeleton`.

#### ⛔ B — a `for` LOOP whose CELL REACHES A SELF-RECURSION

`cost_call_forRange_sum_env` needs `hga : groundAfter genv fc cell = true` at a NUMERAL `fc`.
**`groundAfter` can never be true here, and that is structural, not a tuning problem:** it bottoms
out at `isGround`, `isGround (.call …) = false` unconditionally (`Elab.lean:470`), and it takes
BOTH branches of an `ite` without evaluating the predicate — so a `d != 0` recursion never
terminates syntactically. VERIFIED by reading the definition, not by trying numbers.

★ **THE ROUTE THAT IS OPEN**: `groundAfter` is used ONLY by `cost_cell_transport`, and ONLY to move
the cell's price from the cell's own `VarEnv` to the caller's. The raw rule
`Grover.cost_call_forRange_sum` needs

```lean
hcell : ∀ k, (elabAt genv aenv f (("j", lo+k) :: eenv) cell).costN? 0 lenv aenv = some (x k)
```

— cost env `lenv` DECOUPLED from elaboration env. Every `_cost` lemma in this tree writes the same
env twice. Decoupling them is mechanical (`Circ.cost? env aenv` → `Circ.cost? lenv aenv`, `lenv` a
fresh variable) and every `rfl` survives, because a primitive's cost does not read the env.
⚠ `CorpusArithResourceWindowed.ccAdder_cost` is ALREADY decoupled — copy its shape.
The gray chain needs it at: `wcCell_cost`, `gw_h0`, `gw_hs`, `ulGrayWalk_cost`, `ulGrayRead_cost`,
`wdGrayLookupAddAt_cost_G`, `wdGrayWindowStep_cost_G`, `wdCopyWindow_cost_G`.

#### ⛔ C — `@ shift(base)` — a PLACED call, and no cost lemma is on that branch

`adGidneyAt`'s `bits ≥ 2` arm is `gidAdder(bits) @ shift(base)`, so the peel is
`elab_call_placed`, not `elab_call_idM`.

★ Two of the three pieces EXIST and were checked this pass:
* `Circ.place` does NOT refuse a `.call` — it COMPOSES the maps (`GateLang.lean:736`), so the
  placement propagates and every primitive is eventually placed. This is NOT the silent-refusal
  case.
* `EmbedIsAMap.place_costN` — **"PLACEMENT IS COST-TRANSPARENT"** — is proved for every `Circ`.

⚠ THE MISSING PIECE IS THE COMMUTATION: `elabAt genv aenv f env (Circ.place m c)` against
`Circ.place m (elabAt genv aenv f env c)`. Without it `place_costN` cannot be applied to the
ELABORATED term. That is a genuine new rail lemma (an induction mirroring `elabAt`), and it is the
only one this campaign still owes.
⚠ The row also needs three arms (`bits = 0`, `bits = 1`, `bits ≥ 2`) — that is what `ge(bits,2)`
and `isOne(bits)` in its `resource` line encode. The arms are `elab_ite_*`, not a difficulty.

### ✅ CLOSED 2026-08-25 (FIFTH PASS) — 15 ROWS, AND THE `rfl`-TRANSPORT MYTH

* **`unarylookup.prog` 10/10** — `ulGrayRead`. ⚠ At the root the walk's leaf index is
  `tOff + 0 + k·2^0` and the block writes `tOff + v`; EQUAL but not definitionally, because
  `k * 2^0` is `k * 1` and `0 + k` is stuck at symbolic `k`. One `Finset.sum_congr`.
* **`phaseup.prog` 5/5** — `phOneHotRead`, `phPhaseupSkeleton`, via **A**'s fix.
  ⚠ `Nat.add_zero` is LOAD-BEARING in the composition: `omega` abstracts atoms SYNTACTICALLY and
  read `Σ f(tOff + 0 + k·2^w2)` and `Σ f(tOff + k·2^w2)` as two unrelated unknowns.
* **`windowed.prog` 8/9** — both composable Gray rows. ★ The anti-vacuity control shows the Gray
  row is **NOT cheaper on every key**: 48 Clifford against the unary twin's 46, 18 Toffoli against
  38. A control asserting "gray ≤ unary" key by key would be FALSE.
* **`babbushqrom.prog` 7/7** — `bqTree`, `bqTreeRev`, `bqRead`, `bqReadRev`, `bqLookupAdd`, all
  five in one pass, with NO new rail: the QROM tree is `ulGrayWalk`'s shape at a different node.
  ⚠⚠ `i` is NOT a free index — the declared Σ is a CONTIGUOUS block only when `i = d − 1`, which is
  the row's own `requires d = i + 1`. The family carries `i = d − 1` in its ARGUMENTS so there is
  no `i` left to get wrong; a family indexed by `d` and `i` independently has a FALSE `hS`.
  ⚠ `bqTree`'s two children land at the SAME fuel (`f−6`, `f−6`) — the node is FIVE statements, not
  seven. `bqTreeRev`, same three primitives reversed, lands its children at `f−3` and `f−4`.
* **`30_MeasAdder.prog` — `measAdder`, the `program` row.** ⚠⚠⚠ TWO recorded claims were checked
  and BOTH are wrong: `prog_def` binds a `program` block's circuit (the row was always statable),
  and the recorded "`measAdder` passes `cb = 0`, so `3*n ≤ cb` is unsatisfiable" is an artefact of
  reading the TEXT: the PARSE carries `3*n` (the classical-slot base is added by the loader).
  ⚠ The circuit still MISSES the declared `clifford` by `2*n`, one per `CZ` — REFUTED, not repaired.

### ★★ RAIL ADDED THIS PASS — spend it, do not rewrite it

* `CorpusArithResourceGrayWalk.gwHas` / `grHas` — the genv-crossing hypothesis, and `scale_gwP`.
* `CorpusArithResourceGrayWalk.v_grSum_gen` — DefEnv-general; `windowed.prog`'s `grayCliff` define
  has `ulGrayRead`'s clifford line as its body CHARACTER FOR CHARACTER, so it is ONE theorem.
* `CorpusArithResourceBabbushQROM.sum_range_split` — `∑_{k<m+n} = ∑_{k<m} + ∑_{k<n} f(m+·)`.
* `CorpusArithResourceUnaryLookupIter.wcCell_cost` — its genv is IMPLICIT now, so it transports.


### ✗→✅ THE REFUTED ROWS — ONE DONE, TWO MEASURED AND READY

**`mmInPlace` IS REPAIRED AND PROVED** (`modmult.prog`; column in `CorpusArithResourceModMultStep`
§5). The defect: `clifford`/`ops` used ONE sum over a COMBINED `nz` with the per-window factor
rounded to the skeleton. ★ The control is STRUCTURAL — `old_clifford_is_blind` proves the old
expression returns `548` at BOTH `(4,5,2,3)` and `(4,7,3,5)` while the circuit costs `712` and
`682`. **A row cannot be fixed by changing a numeral when its expression is constant on a set
where the cost varies.**

**`mxModMultShor` / `mxModMultFamily` — MEASURED, NOT YET EDITED.** ⚠ I deliberately did NOT touch
`modexp.prog`: I could not finish the proof this session, and replacing one unverified line with
another is exactly what §6's standard forbids. Everything needed is here.

`mxModMultShor` = `maRevRegSwap ⨾ maModMultInPlace ⨾ maRevRegSwap`, so its line is
`maModMultInPlace`'s (already proved, `CorpusArithResourceModMultFold.mmip_cost`) plus `6·multBits`
Clifford for the two swaps. THE REPAIRED LINE IS:

    toffoli: 2 * multBits * ((10 * (bits + 1)) + 2)
    t:       2 * multBits * ((70 * (bits + 1)) + 14)
    clifford: (Σ k < multBits . ctrlCliff(bits + 1, N, (a * 2^k) % N))
                + (9 * multBits)
                + (Σ k < multBits . ctrlCliff(bits + 1, N, (((N - ainv) % N) * 2^k) % N))
    ops:      the same with `ctrlOps`

★ `+ (9 * multBits)` was ALREADY RIGHT in the old line (`3·multBits` from `maMultTargetSwap` plus
`6·multBits` from the two swaps); what was wrong is the skeleton `2·multBits·((40·(bits+1))+3)`
replacing the two Σs. ⚠ And `20·multBits·(bits+1)` / `140·multBits·(bits+1)` dropped the `+2`
and `+14` per unit — the two unpriced `CCX`s, `2·multBits` times over.

MEASURED at three points and confirmed at a HELD-OUT FOURTH (`(bits,N,a,ainv,multBits)`):

  | point | old (toff,t,cliff) | measured = repaired |
  |---|---|---|
  | `(2,3,2,2,2)`   | `120, 840, 510`   | `128, 896, 450` |
  | `(4,13,5,8,4)`  | `400, 2800, 1660` | `416, 2912, 1624` |
  | `(3,5,2,3,3)`   | `240, 1680, 1005` | `252, 1764, 937` |
  | `(5,17,3,6,5)` ★held-out | `600, 4200, 2475` | `620, 4340, 2469` |

⚠ The held-out point is only `6` away on `clifford` — a near-miss that a coarser check would have
called agreement. It is still wrong.

⚠⚠ **AND HERE IS THE ONE THING THAT IS NOT MECHANICAL, DIAGNOSED SO NOBODY RE-INVESTIGATES.**
The COST side transports for free — `CorpusArithResourceModMultFold.mmip_cost` is already general
in its argument expressions, and `modexp.prog` opens `use ../ModularAdder/gidney_modadd.prog`, so
`elabAt` over the two gadget envs is defeq. The SPEC side does NOT: `ctrlCliff_fold_eval` (the Σ
bridge, `:260`) is stated at `maGD`, and **`modexp.prog` declares one `define` of its own**
(`revN`, `:12`), so `mxGD ≠ maGD` as a LIST and the `rfl` transport that works everywhere else in
this campaign fails here.
★ THE FIX IS THE PATTERN THIS SESSION USED FOUR TIMES: generalise `ctrlCliff_fold_eval` (and
`ctrlOps_fold_eval`) over the `DefEnv`, taking the `ctrlCliff`/`ctrlOps`/`addCliff`/`popc`/`bit`
lookups as hypotheses, exactly as `v_af`→`v_af_gen` and `popc_value_gen` are done. Then the two
`modexp` rows are `mmip_specCostOK`'s proof with `3*multBits` replaced by `9*multBits`.
⚠ `maRevRegSwap` also has no cost lemma anywhere — it is a constant-cell loop (three `CX` per
trip, `cliff = 3n`), so it is `cost_unrollAsc_const`, ~10 lines, at fuel `F+5` (the cell's own
three statements need their own `_ + 1`).

`mxModMultFamily` is `mxModMultShor` at the SQUARED constants `(a^(2^i)) % N`, `(ainv^(2^i)) % N`,
so its line is the above with those substituted — **and it therefore depends on `i`, which the
declared line does not.** ⚠⚠ MEASURED, and this is the decisive control: at
`(bits,N,a,ainv,multBits) = (4,13,5,8,4)` the cost is `cliff = 1624` at `i = 0` and **`1606` at
`i = 1` and `i = 2`**. No `i`-free expression equals both. ★ Note `i = 1` and `i = 2` agree, so a
sweep that had tried only those two would have concluded the row was fine — **two agreeing points
are one point**, again.

### ✅✅ THE SELF-RECURSION BLOCKER IS OPEN — AND THE REMAINING 15 SPLIT IN TWO

**`CostSelfRec` HAS ITS FIRST CONSUMERS.** `cost_selfrec_binary_fueled` (§2b) makes the FUEL an
index of the family, exactly as the depth already was, and carries an adequacy schedule `thr`
through the induction. `phPhaseWalkSkeleton` and `phPhaseupFullSkeleton` are priced at EVERY depth
and every adequate fuel — see `Corpus/CorpusArithResourcePhaseup.lean`.
⚠ The file's own recorded "way out 2" — carry groundness alongside the cost — was NOT needed.

★★ **THE RECIPE, so the next fifteen are mechanical:**
1. Read the node's right-nested chain and count the two children's fuel drops (`dropL`, `dropR`).
2. Pick `thr d` so BOTH survive: `thr (d+1) ≤ f → thr d ≤ f − dropL ∧ thr d ≤ f − dropR`, `omega`.
3. Decompose the fuel at a numeral **large enough that BOTH children sit at `_ + 1`**.
   ⚠⚠ THIS IS THE ONE REAL TRAP. `elabAt` is STUCK at symbolic fuel — neither
   `elabAt g env (call …)` nor `elabAt g env Circ.skip` reduces — so a child landing at `g` cannot
   have its substituted argument `d + 1 − 1` normalised back to `d`, and the failure READS LIKE A
   WRONG COST. For `phPhaseWalkSkeleton` that means `g + 9`, not `g + 8`.
4. `h0` likewise needs the `else` branch at `_ + 1` (`elab_skip`), hence `thr 0 = 3`, not `2`.
5. Hand the rule the leaf and ONE unfolding. Name the node's cells as `abbrev`s first — a
   seven-statement `show` mis-groups silently otherwise.

⚠ **AND THE SPLIT THAT DECIDES THE REST.** Of the 15 self-recursive rows:
* **CONSTANT-LEAF, reachable with the rule as it stands** — the `msuMeas*` rows and
  `bqTree`/`bqTreeRev`'s `toffoli`/`t` keys.
* ✅ **Σ-LEAF — THE VARIANT IS BUILT.** `CostSelfRec.cost_selfrec_binary_leafsum_fueled` (§2c)
  takes a LEAF-SUM `S : Nat → σ → Cost` and one law, `S (d+1) x = S d (kidL d x) + S d (kidR d x)`,
  so the rule stays free of `Finset` reasoning and the lane owns its own Σ. It ships
  `sum_range_two_mul_split` — the even/odd split every lane's `hS` reduces to.
  ⚠⚠ **AND ALL FIFTEEN SELF-RECURSIVE ROWS GATE ON IT, INCLUDING THE `msu*` ONES.** An earlier
  note in this file called those constant-leaf and reachable without it; reading the call chain
  refutes that — `msuMeasBitUncompute → phPhaseupSkeleton → phOneHotRead → ulGrayWalk`.

### ★★ `ulGrayWalk` IS THE KEYSTONE, AND ITS HARD HALF IS DONE

`Corpus/CorpusArithResourceGrayWalk.lean` carries the family, the site, the leaf total (the
`.prog`'s own `Σ k < 2^d . popc(W, T[tOff + vPrefix + k·2^i])`) and **`gw_hS` PROVED** — the index
split, which is the part that is not obvious and which TYPE-CHECKS IF YOU GET IT BACKWARDS. A
subtree's `2^(d+1)` leaves are its children's `2^d` each enumerated EVEN/ODD IN THE LOW BIT,
because the walk adds `2^i` at level `i`.

⚠ Its §3 names the TWO remaining obligations as STATEMENTS, with shapes and fuels:
`gw_h0` (the leaf — `ulWordCnots`'s column verbatim, at `f = g+5`) and `gw_hs` (the same
seven-statement chain as `phPhaseWalkSkeleton`'s, at `f = g+9` **not** `g+8`). Neither is a
missing rule. **With those two, `ulGrayWalk` closes and so do eleven more.**
⚠ A row is FIVE keys, so a gadget whose `toffoli` is constant-leaf and whose `clifford` is Σ-leaf
counts as CLOSED only when both go through. Do not report half a row.

⚠⚠ **THE CENSUS IS THE DENOMINATOR; A `specCostOK` COUNT IS NOT.** The census's *discharged* number
is a heuristic that **over-counts** — `maMultTargetSwap` was credited because
`CorpusArithModularAdder.lean` binds the gadget and states a `Gate`-level term pin, while **no
`specCostOK` for it existed anywhere in the tree**. The OPEN list is the trustworthy half.

⚠⚠⚠ **AND THEN RE-TEST EVERY REFUSAL YOU ARE ABOUT TO INHERIT.** A sweep of all ten deferred
clusters found that **six of ten labels were wrong** — three blockers had already been fixed, three
rows filed as DEFERRED ("number right, shape wrong") were never measured and the number is simply
WRONG, and three `.prog` files recorded as *"NO FILE EXISTS"* exist and parse. The single highest-
value habit on this task is: **`grep` for the missing lemma's STATEMENT, and re-price the row,
before quoting a refusal.**

⚠ **`FormalRV.QParamSpec` IS RED AT HEAD AND IT IS NOT YOURS.**
`ParserCheck.lean:613` — *clause-(1b) control (read a slot the CALLEE wrote): expected accepted,
got slotReadBeforeWrite*. It fails standalone. Looks like fallout from the `recWrites` `.call`-arm
change. **Until it is fixed the aggregator gate is unavailable to everyone**, so "my module builds"
is a weaker signal than usual — build your module by name.

---

## 1. THE STATE OF THE OBLIGATION — read this before planning anything

| column | definition | proved rows |
|---|---|---|
| `specCostOK` (resource) | `QParamMeaning.lean:728` — an **equality** against `Circ.cost?` | **115** Arithmetic / **127** tree-wide (2026-08-25, fifth pass — `grep -c "^theorem .*specCostOK"`) |
| `specTriple` (state) | `QParamMeaning.lean:~690` | 6 |
| `specSat` (state ∧ cost) | `QParamMeaning.lean:746` | **0 — zero uses repo-wide** |
| `outcomes` | not inside `specSat` at all | 0 |

⚠⚠ **`specCostOK` CONSTRAINS FIVE KEYS** — `toffoli`, `t`, `clifford`, `rot`, `meas`. `ops`,
`qubits`, `depth`, `toffdepth`, `width` dispatch to `True`. Every `trivial` in those columns is a
key that is **decoration, not a claim**. "The resource column is closed" means five keys. Closing
the rest is a change to `QParamSpec` itself and it is a real, scoped piece of work.

---

## 2. THE RESOURCE COLUMN — SIX PIECES PER ROW, AND FIVE OF THEM CAN BE FAKED

```lean
g_resource_is_the_parse    -- `gR.resource = [...] := rfl`      anti-drift pin
g_resource_is_not_empty    -- ⚠⚠ `specCostOK` is `∀ (k,v) ∈ resource, …`; an EMPTY list
                           --    holds of EVERY cost. Without this the column is green and dead.
g_cost                     -- `Circ.cost? env [] (elabAt …) = some {...}`   the priced parse
g_specCostOK               -- the column
g_refutes_a_wrong_clifford -- ⚠⚠ at an ARBITRARY `Cost`. Everything else shows the block is
                           --    SATISFIED; only this shows it can REJECT.
#print axioms              -- exactly [propext, Classical.choice, Quot.sound]
```

★ **The resource column is INDEPENDENT of the state column.** `Circ.cost?` walks the elaborated
`Circ` directly — no `toBaseCom`, no `Gate`, no basis action. That is why 65 rows were reachable
while only 6 state rows exist.  (97 now.)

### The rules — USE THEM, NEVER WRITE A LOOP INDUCTION

⚠⚠ **THE #1 FAILURE ON THIS TASK.** I wrote `cost_unrollAsc_bitmask`, proved it, confirmed it
axiom-clean — and then found `cost_unrollAsc_sum` fifteen lines above `cost_unrollAsc_const`, on a
rail that had just been consolidated from two inductions to one. **A clean `#print axioms` tells
you a proof is sound; it tells you nothing about whether the lemma should exist.** Deleted.

* `Grover.cost_unrollAsc_sum` — loop, VARYING cell (the general rule)
* `Grover.cost_unrollAsc_const` — loop, constant cell (an instance of the above)
* `Grover.sum_bitmask` / `popcN` — ★ added this session: turns a bitmask cell's componentwise sum
  into `popcN C m * w`, i.e. the `.prog`'s `popc(n,x)`. For every `if (C >> k) % 2 = 1` loop.
* `Core.Ledger.unrollAsc_head_rest` — loop whose FIRST cell differs (`if i ≠ 0 then … else …`)
* `MeasAdder.cost_unrollAsc_head_rest` — the `Cost`-carrier instance of it
* `ExE.unrollDown_eq_unrollAsc_rev` — DESCENDING loops, via reflection. No fourth rule needed.
* `cost_seq` (`QParam/ExC_MeasCif.lean:793`) — sequencing
* `evalF_*_any` (`QParamEval.lean` §1) — ⚠ the PRIMED forms are pinned at literal fuel 64; prefer
  `_any`. `toI_of_natCast_eq` (`:199`) closes each arm.

### Traps already paid for — do not re-pay

* **FUEL MUST BE A NUMERAL.** `elabAt … (F+4) …` does not reduce; the `rfl` then fails with a
  metavariable mismatch that **reads like a wrong cost**.
* **`elabAt` IS `Circ.instantiate` and `simp` WILL NOT UNFOLD IT.** Use `elab_call_idM`, or state
  the row so the term closes.
* **`rw [evalF_lit_any]` CLOSES its goal by `rfl`** — a trailing `simp` is then "No goals to be
  solved". Use the lemma as a TERM: `toI_of_natCast_eq (m := 7) (evalF_lit_any _ _ _ 7)`.
* **`specCostOK`'s body is a `match` on the key.** `have := h _ _ hmem` leaves it STUCK; a TYPE
  ASCRIPTION on the `have` reduces it.
* **`SExpr.sub` is TRUE subtraction over ℂ** while `Cost.cliff` is ℕ. Writing the row at `n = m+1`
  / `m+2` (which is the row's own `requires 0 < n` / `2 ≤ n`) DISSOLVES the cast — no
  `Nat.cast_sub` side condition needed. This is the trick that unlocked the parametric cascades.
* **NEVER `lake build` to check a `.prog`-dependent fact** — a `.prog` edit does not invalidate an
  olean; lake replays a stale green. Use `lake env lean ./_scratch_x.lean`.
* **NEVER read `$?` off a pipeline.** A piped `lake build` reported exit 0 while lake exited 1 and
  I nearly reported a failed build as green. Use `${PIPESTATUS[0]}`.
* Scratch files at the REPO ROOT with a leading `_`; DELETE them. **Never** create files or
  directories under `FormalRV/Arithmetic/` — the gates `os.walk` that tree.

---

## 3. ⚠⚠⚠ WHAT IS STILL OPEN — REFUTED vs DEFERRED, AND THE DISTINCTION IS THE POINT

Each of the six `CorpusArithResource*.lean` files carries its own refusals section. **REFUTED**
means the declared number is WRONG. **DEFERRED** means the number is right and the statement shape
is wrong. Collapsing them loses exactly what you need.

### ✅ CLOSED 2026-08-25 (THIRD PASS) — 28 ROWS, AND TWO FILES BOUND FOR THE FIRST TIME

* **`windowed.prog` (42 gadgets) and `babbushqrom.prog` (30) HAD NO `prog_env` ANYWHERE.** Both
  had been recorded once as *"NO FILE EXISTS"* and once as *"every row surveyed AGREES"*; both
  readings were wrong, because **a survey is not a pricing** and nothing had ever gone through
  `Circ.cost?`. Both are bound now. All six non-Gray Windowed rows and both BabbushQROM leaf rows
  are closed.
* **`ulMultiIteration`** — the Σ row, and it unblocked five Windowed rows.
* **`mmStep`** — `ccCtrlModAddConst` at `modmult.prog`'s fixed layout.
* ⚠⚠⚠ **`if not cst = 0` DOES NOT PARSE TO `GPred.nonzero`.** It emits `GPred.isZero` with the
  BRANCHES SWAPPED (`ite (isZero cst) skip <body>`), exactly like `ulAddrFlips`'s `% 2 = 0`.
  `CorpusArithResourceCuccaroChain.ccCtrlModAddConst_cost` names `nonzero` in its `show` and is
  still SOUND — both whnf to the same branch at a literal argument — but the intermediate it names
  is not the parse. ★ **A `show` that whnfs BOTH sides will silently accept a term that is merely
  defeq to the parse.** It bites the moment `rfl` must prove a SYNTACTIC `substE` equality.

### ✅ CLOSED 2026-08-25 (SECOND PASS) — ALL OF `cuccaro.prog`, AND THREE `unarylookup.prog` ROWS

* ⚠⚠⚠ **THE "FOURTEEN CUCCARO ROWS BLOCKED ON `unrollHead`" REFUSAL WAS FALSE IN EVERY CLAUSE, AND
  TWO OF THE FOURTEEN WERE ALREADY PROVED WHEN IT WAS WRITTEN.** `CorpusArithResourceCuccaro` §8
  said the head-first cost rule existed only inside the red `ExI_Adder`. It does not:
  **`CorpusArithResourceSmall.cost_unrollHead_const` (`:631`)** is derived locally from
  `ledger_unrollHead_const` (`:596`) and imports nothing red; and **`ccMajChain_cost` (`:713`)** and
  **`ccAdder_cost` (`:736`)** are finished lemmas at abstract `n`/base/fuel, written for the five
  `runway.prog` rows. They are stated over `orwG`, and `runway.prog` line 1 is
  `use ../Cuccaro/cuccaro.prog` — `use` splices textually, so both **transport to `cucG` by `rfl`**
  at symbolic width, base and fuel. Three lines. Everything above them is `cost_seq`.
  ★ The habit that found it, in under an hour: **grep for the missing lemma's STATEMENT.**
  §8 is now corrected in place and kept as the record of how a wrong refusal survives two sessions.

* **`cuccaro.prog` IS CLOSED — 23 gadgets, 23 discharged columns.** The fifteen remaining rows are
  in `Corpus/CorpusArithResourceCuccaroChain.lean`, six pieces each, 34 axiom prints.
  ★ Also proved there: `ccModAddCleanGate` and `ccCtrlModAddConst` cost **nothing** at `cst = 0`,
  so restricting those two rows to `cst = CC+1` is a statement about the circuit — a symbolic-`cst`
  row would be FALSE, not merely unprovable.

* **THREE `unarylookup.prog` ROWS** — `Corpus/CorpusArithResourceUnaryLookupIter.lean`.
  `ulAddrFlips`, `ulWordCnots`, `ulIteration`.

### ★★ NEW RAIL AVAILABLE — spend it, do not rewrite it

* **`sum_bitmask_zeros`** (`CorpusArithResourceUnaryLookupIter` §1) — `Grover.sum_bitmask` counts
  SET bits; this counts CLEAR ones (`Σzeros + popc = m`). **No induction**: it pairs each summand
  with `sum_bitmask`'s and collapses the pair to `1` via `Finset.sum_add_distrib`.
* **`popcN_le`** — `popc(m, C) ≤ m`, which nothing in the tree had. ⚠ It is the side condition that
  makes any `w − popc(w, v)` row TRUE: `SExpr.sub` is ℂ-subtraction, `Cost.cliff` is ℕ-monus.
* **`refutes_clifford_of_value`** (`CorpusArithResourceCuccaroChain` §3) — ONE negative-control
  driver over an ARBITRARY `SpecBlock`. Fifteen refutations become fifteen one-liners.
* **The four `unarylookup` ladder lemmas are now general in `aenv`** (they were pinned at `[]`,
  which no table-reading caller could cite). The ladder never reads an array, so `[]` was an
  unneeded specialisation; proofs unchanged.
* **`Finset.sum_range_reflect`** handles a REVERSED loop index (`bit (w−1)−k`) — no descending
  rule is needed, exactly as `ExE.unrollDown_eq_unrollAsc_rev` handles a descending loop.
* **`v_af_gen`/`v_wc_gen`/`v_it_gen`/`v_mi_gen`** (UnaryLookup lane) are general in the `DefEnv`.
  ★ `v_mi_gen` IS `windowed.prog`'s `readCliff` define, character for character, so the Windowed
  lane CITES it rather than re-deriving a Σ.
* **`ccMajChain_cost`/`ccUmaChainRev_cost`/`ccAdder_cost`** and the four `unarylookup` ladder
  lemmas are general in `aenv`. They were pinned at `[]`, which no TABLE-READING caller can cite;
  none of them reads an array, so `[]` was an unneeded specialisation. **Both generalisations
  removed a specialisation rather than adding a rail** — that is the shape to prefer.
* **`ccCtrlModAddConst_cost_G`** — the five-call composite at an arbitrary constant EXPRESSION,
  with the guard discharged from a hypothesis instead of by reduction.

### ⚠ FOUR MORE TRAPS PAID FOR IN THE THIRD PASS

* ⚠⚠ **`Circ.substE` SUBSTITUTES, IT DOES NOT EVALUATE.** `wdWindowedMulCircuit`'s body passes
  `1 + 2*w` for `qStart`, so after substitution the inner call carries
  `add (lit 1) (mul (lit 2) (lit W))` — an EXPRESSION, not `lit (1+2*W)`. Every downstream lemma
  had to be general in those positions. **Guessing the literal form fails with a `rfl` mismatch
  that prints the whole gadget body.**
* **`ring`, NOT `omega`, once `2^W` appears.** The `t`/`toff` keys carry `2^W * (14*W)` on one side
  and `28*W*2^W` on the other; omega cannot multiply two variables and returns a SPURIOUS
  COUNTEREXAMPLE rather than failing on the shape.
* **A LEFT-NESTED `A + 3 + B + C` IS FIVE `add`s IN A CHAIN, not two balanced halves.** I grouped
  `mmStep`'s `clifford` by eye; the `_resource_is_the_parse` `rfl` caught it. Read the parse.
* **An opaque argument defeats the `show`-through-`Circ.cost?` idiom** — peel the call with
  `elab_call_idM` (a rewrite, no defeq search) and name the body at `Circ` level.

### ⚠ THREE TRAPS PAID FOR IN THE SECOND PASS

* **`omega` CANNOT CLOSE THE TRAILING `True` CONJUNCTS.** After
  `simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq]`, `rot`/`meas` collapse to `True`
  (the default simprocs reduce `0 + 0 = 0`), and `omega` fails there with *"No usable constraints"*
  — which reads like a wrong cost. Use `and_intros <;> first | trivial | omega`. This cost 20 of
  34 first-build errors.
* ⚠⚠ **AN INTERMEDIATE STEP THAT LANDS ON ANOTHER `Circ.call` TIMES OUT.** Proving
  `ccSubConst` by unfolding ONE level to `ccAddConst` and citing its lemma hits *"deterministic
  timeout at `isDefEq`"*: an `elabAt … (call …)` on the right of the defeq is itself reducible, so
  the elaborator whnfs it and walks the whole `ccAddConst → ccAdder → ccMajChain` expansion.
  **Unfold TWO levels so both sides have a `Circ.seq` head** and the match is constructor-wise.
* **`GExpr.idx` IS NOT DEFEQ TO `GExpr.lit`.** A row whose bitmask is an array read (`T[tOff+v]`)
  cannot be rewritten to a literal mask — only the VALUES agree. Parameterise the cell by the mask
  `GExpr` and pass the value as a hypothesis. ⚠ Quantify that hypothesis over the `VarEnv`: the
  loop binder extends it every trip. (It is free — the mask's indices are already literalised, so
  its value never reads a `VarEnv` and the caller hands over the same proof.)

### ✅ CLOSED 2026-08-25 — THE CALL-CELL RAIL HOLE, AND THE `CZ` FAMILY

* ⚠⚠⚠ **THE GROUNDNESS REFUSAL WAS WRONG, AND THE MACHINE THAT OVERTURNS IT PREDATES THE PROBLEM.**
  The note inherited by this session said that spending `costN?_env_congr` needs *"a groundness
  chain mirroring the cost chain, `isGround_unrollAsc` as the loop step — mechanical, not free"*,
  because `ground_of_elab` demands `hasCall = false` and a call-celled loop is exactly what fails
  it. **`Elab.lean` §7b′ already ships `groundAfter`** — a DECIDABLE certificate whose `.call` arm
  looks the callee up and recurses into its body — plus `isGround_of_groundAfter` (soundness) and
  `elab_ge_of_groundAfter` (saturation). It closes by **`rfl` through the call at symbolic
  `bits`/`N`/`a`/`multBits`**, because it never evaluates an index, a bound or a predicate.
  Measured: `groundAfter maG 28 (call "maCtrlModAddConst" …) = true := rfl`. The whole transport is
  **four lines** (`CostCallLoop.cost_cell_transport`). ⚠ The ONE real constraint: `groundAfter`
  recurses on FUEL, so its fuel must be a **numeral** — certify at `fc`, saturate up to `F + fc`.

* ★★★★★★ **`FormalRV/QParamSpec/CostCallLoop.lean` IS THE RAIL.**
  `cost_call_forRange_sum_env` / `cost_call_forRange_const_env` re-state the two loop rules with
  `hcell` at the cell's **own** environment — the shape every `<g>_cost` lemma in this tree has. A
  lane now writes `… hfind args rfl rfl hbody (by omega) rfl x (fun k => <callee>_cost …)`. It
  ships `transport_needs_groundness` (an `Rz` at a variable angle prices differently at two envs)
  so `hga` cannot be read as bureaucracy and deleted.

* **`maModMultConst`, `maModMultInPlace`, `maMultTargetSwap`** — `Corpus/CorpusArithResourceModMultFold.lean`.
  The two Σ rows are closed by the rail above; ★ **ONE Σ bridge serves all three folds**
  (`ctrlCliff_fold_eval` takes the multiplier as an arbitrary `SExpr`), so
  `maModMultInPlace`'s `(N − ainv) % N` fold is the same lemma at a different argument.

* ⚠⚠⚠ **`20_Grover.prog` COUNTED ITS `CZ` AS ONE GATE AND SIX ROWS CARRIED IT** —
  `Corpus/CorpusResGroverCZ.lean`. `mcz` `1 → 3`; `groverDiffusion` `4n+1 → 4n+3`; `groverOracle`
  `+1 → +3`; `groverStep`/`groverIterate`/`groverProgram` `+2 → +6` (TWO `mcz`s — **a `+2 → +4`
  repair is wrong at every measured point too**, and that is stated as a theorem). Forced three
  ways: measured at four points per row; `Grover.mcz_cost` (`Grover.lean:2181`) is a **shipped
  parametric proof of `cliff := 3`** that the `.prog` had been contradicting; and
  `Exercise/programs/Grover.spec` lines 39–41 **record these exact corrections and already prove
  them** — the corpus file never got the edit. ⚠ What the row still owes: `Grover.mcz_cost` is over
  the HAND-BUILT `groverGenv` and was MEASURED not to transport to the parse `grGadgets` by `rfl`,
  so the circuit link is pinned at four widths, not parametrically.

* ⚠⚠⚠ **`groverGenv` IS HAND-BUILT AND HAS ONLY EIGHT GADGETS** —
  `swapW, andChain, mcz, djOracle, groverOracle, nparH, qftInv, measurePhase`. It does **not**
  contain `groverDiffusion`, `groverStep`, `groverIterate` or `andChainRev`, so pricing them
  against it returns `REFUSED`, not a wrong number — and pricing anything against it is pricing a
  **fiction**, not the corpus. Use the `prog_env` (`grGadgets`). I hit this and nearly recorded the
  hand-built env's numbers as the corpus's.

### ✅ CLOSED EARLIER — was REFUTED, now repaired AND proved

* **`cmaGidneyBackend`** (`ControlledModAdd/ctrlmodadd.prog`) and **`mrGidneyBackend`**
  (`ModAddReg/modaddreg.prog`). ⚠⚠ **THIS WAS NOT A "TWO-NUMBER FIX" — IT WAS A FOUR-KEY FIX**, and
  the earlier entry here said otherwise. `toffoli`/`t` were short by the callee's two `CCX`s, yes;
  but `clifford`/`ops` **were not functions of `bits` at all** — at `bits = 6` the one declared
  expression had to equal BOTH `293` (`N=63, cst=31`) and `275` (`N=32, cst=1`), because five
  `maCondAdd`s each cost `addCliff(n,c) = (8n-6) + 2·popc(n,c)`. No numeral edit could have fixed
  that. Both aliases now carry the callee's own cell `ctrlCliff(bits+1, N, cst)`, which is what
  their margins always mandated (*"the alias carries the callee's contract VERBATIM"*), and both
  columns are proved in `Corpus/CorpusArithResourceModAddChain.lean` §9 with regression guards that
  re-refuse the old `283` at BOTH points — an undercount at one and an overcount at the other.

* **The nine `gidney_modadd.prog` rows.** Seven are closed (`maAddConst`, `maSubConst`,
  `maCondAdd`, `maModAddDirty`, `maFlagUncompute`, `maModAddConst`, `maCtrlModAddConst`).
  ⚠⚠ **THE BLOCKER NEVER EXISTED.** `CorpusArithResourceModAdd` §7 asked for *"a shape bridge
  `unrollDown g n = unrollAsc (fun k => g (n-1-k)) n`"*; that is
  `ExE.unrollDown_eq_unrollAsc_rev` (`ExE_Loops.lean:163`) in those characters, and
  `CorpusArithResourceB.gadder_cost` (`:581`) had already used it to price the whole adder at all
  `n ≥ 2`. The rows fell out as `cost_seq` compositions, exactly as §7 predicted they would.
  ★ **The consolidation that made it finite**: `gadder_cost` is stated over `gidney.prog`'s env and
  the rows live in `gidney_modadd.prog`'s. Re-proving the adder there would have been ~400
  duplicated lines. It is unnecessary — `use` splices textually, so `elabAt` on the `gidAdder`
  subtree is DEFEQ across the envs and `gadder_cost` transports by `rfl`, at symbolic width AND
  symbolic fuel. Same trick reaches both alias files.

### REFUTED — still open, numbers established

* **`mxModMultShor` / `mxModMultFamily`** (`ModExp/modexp.prog`) — ⚠ FILED AS DEFERRED, ACTUALLY
  REFUTED: they agree at **zero** points. The file carries `20 * multBits * (bits + 1)`, i.e.
  `2*multBits ×` the pre-correction `10*(bits+1)`, so it inherited the two unpriced `CCX`s
  `2*multBits` times over. `(2,3,2,2,2)` → measured `128/896/450` vs declared `120/840/510`.
  ⚠⚠ AND `mxModMultFamily`'s `clifford` moves with `i` — the §4a defect one level out.

* **`mmInPlace`** (`ModMult/modmult.prog`) — ⚠ ALSO FILED AS DEFERRED, ACTUALLY REFUTED.
  `toffoli`/`t` match; `clifford` is short by `90/134/232/330` at `bits = 3/4/5/6`. Gap localised:
  `cliff = cliff(mmConstGate(bits,N,a)) + cliff(mmConstGate(bits,N,(N-ainv)%N)) + 3*bits`, and the
  two halves use different constants, so one shared popcount term cannot serve both.
  ★ `mmStep` and `mmConstGate` agree at four points each and are provable today.

* **`gidneyMeasReverse`** (`30_MeasAdder.prog`) — declares `clifford: 8*n − 3`, priced `10*n − 3`.
  Short by exactly `2n`. A **parametric** refutation proof is already written in
  `CorpusArithResourceMeas.lean`. **`gidneyAddMeasured`** inherits it (`12*n−6` vs `14*n−6`);
  **`measAdder`** carries it and is currently unstatable.

* ~~`mcz`~~ — ✅ **CLOSED 2026-08-25, AND IT WAS NOT ONE ROW BUT SIX.** See the CLOSED section
  above. The lesson worth keeping: the row was recorded as *"nothing blocks this but the wrong
  numeral"* and that undersold it — the numeral was wrong in **five callers too**, and two
  independent artifacts in the tree (a shipped parametric theorem, and a sibling corpus with the
  correction written in its own margin) already disagreed with the `.prog`. **When a row is refuted,
  grep its CALLERS for the same constant before calling the repair local.**

★ **THE CAUSE OF THE `CZ` FAMILY, ALREADY DIAGNOSED.** Blocks counted `CZ` as ONE gate; the
canonical pricer charges THREE (`crzCost 0`, `QParam/GateLang.lean:1726`). Four rows were fixed
and re-proved (`c9448205`, `f802e3e2`). ⚠ **The pricer ITSELF has a filed defect** —
`crzCost-undercounts-by-one-rotation` (2026-08-20, NOT FIXED): the emission is 3 S-class rotations
+ 2 CNOT, so the honest charge is **5**, not 3. Repairing it moves every `Circ.CZ`, `cphase` and
QFT ladder in GE2021/Gidney/Shor. **When it is repaired the four fixed rows move again to
11 / 10 / 12 / 9.** Decide deliberately whether to repair the model before or after finishing the
column; doing it after means touching every `CZ`-bearing row twice.

### DEFERRED — re-measured, blocker confirmed REAL

* `phPhaseWalkSkeleton`, `phPhaseupFullSkeleton`, `phOneHotRead`, `phPhaseupSkeleton`, and all
  three `msuMeas*` rows — numbers confirmed at 6–18 points each. The blocker is exactly one thing:
  **these gadgets call THEMSELVES** and there is no loop constructor anywhere in them, so no rule
  on the `unrollAsc`/`unrollDown` rail applies. Writing a self-recursion cost rule (a gadget whose
  body is `if d ≠ 0 then … rec(d−1) … rec(d−1)` prices as `(2^d − 1)·cell`) belongs next to
  `Ledger.unrollAsc`. ⚠ **The second, "independent" blocker is DEAD** — the `SExpr.sub` /
  `Nat.cast_sub` need is discharged by `CorpusRail.valN_sub`, and `phPhaseWalkSkeleton`'s spec
  column is provable parametrically in `d` today. ★ Concrete-depth rows for both files close by
  plain `rfl` right now.

* ~~`maModMultConst`, `maModMultInPlace`~~ — ✅ **CLOSED 2026-08-25.** ⚠⚠ This entry said the cost
  side *"needs `cost_unrollAsc_sum` at a cell that is itself a `maCtrlModAddConst` call — one step,
  not a rail hole."* **It WAS a rail hole** (the two-environment `hcell`), and the groundness note
  written when that was discovered was ALSO wrong (see the CLOSED section). Two successive
  hand-authored blockers on the same row, both refuted by measurement. That is the base rate.

* `adGidneyAt` (`Adder/transport.prog`) — declared forms match at seven widths, and BOTH recorded
  blockers are dead. ⚠ **The real blocker was never named**: the body is `gidAdder(bits) @ shift(base)`,
  whose `MapExpr.isId` is `false`, so `elabAt` takes `elab_call_placed` (`Elab.lean:296`) — and
  every cost lemma in this tree is stated on the `idM` branch. That is an honest rail gap.

### ⚠⚠⚠ RE-MEASURED 2026-08-25 — the files exist, but TEN OF THE 26 ARE BLOCKED

* `UnaryLookup/unarylookup.prog`, `Windowed/windowed.prog`, `BabbushQROM/babbushqrom.prog`.
  An older entry read *"NO FILE EXISTS"*; the next read *"every row surveyed AGREES with its
  declared block — ordinary work, not a hole."* **Both are wrong in different directions.**

  ⚠⚠ **A SURVEY IS NOT A PRICING.** None of the three had a `prog_env` anywhere in the tree, so
  **nothing had ever priced a row of any of them through `Circ.cost?`.** `unarylookup.prog` is
  bound now (`Corpus/CorpusArithResourceUnaryLookup.lean`); the other two are still unbound.

  ★ The eight reachable UnaryLookup rows DO agree — measured, not surveyed. ⚠ While measuring,
  two `ulWordCnots` points both returned `cliff = 3`; the row was only trusted after re-measuring
  at popcounts 0, 1, 3, 4. **Two agreeing points are one point.**

  ⚠⚠⚠ **AND THE CLUSTER IS NOT CHEAP BREADTH — 10 of the 26 are behind the SELF-RECURSION
  blocker**, which was filed against `Phaseup` (4) and `MeasuredSqrtUnlookup` (3) only:

  | file | reachable | behind self-recursion |
  |---|---|---|
  | UnaryLookup (10) | 8 — **4 closed** | `ulGrayWalk` (calls itself), `ulGrayRead` |
  | Windowed (9) | 6 | the 3 Gray rows, via `ulGrayRead` |
  | BabbushQROM (7) | 2 (`bqLeafCopy`, `bqLeafCopyRev`) | `bqTree`/`bqTreeRev` call themselves; `bqRead`/`bqReadRev`/`bqLookupAdd` wrap them |

  **SEVENTEEN rows sit behind ONE rule.** That makes the self-recursion cost rule **the
  highest-leverage item left on this campaign**, ahead of any breadth.

  ✅ **`QParamSpec/CostSelfRec.lean` EXISTS NOW** — `T 0 = l`, `T (d+1) = p + (T d + T d)` ⟹
  `T d = (2^d − 1)·p + 2^d·l`, one induction, axiom-clean, with a satisfiability witness on a real
  circuit family. ⚠ **IT IS NOT YET INSTANTIABLE AND THE OBSTRUCTION IS MEASURED, NOT GUESSED.**
  Unfolding `phPhaseWalkSkeleton` one level against the real `prog_env` gives
  `X ⨾ (CCX ⨾ (X ⨾ (REC₁ ⨾ (CX ⨾ (REC₂ ⨾ CCX)))))`, and since `elab_seq` spends one fuel per
  nesting level of a right-nested chain the two recursive calls land at **`f − 6` and `f − 8`** —
  two apart. The rule asks for both children at one depth index, hence one fuel. **The next step is
  the fuel-indexed statement** (`∀ f, 6·d + 2 ≤ f → …`, induct), or a JOINT groundness+cost
  induction closed with `elab_ge_of_ground`. ⚠ Note the irony worth remembering: that joint chain
  is exactly the shape the `CostCallLoop` refusal wrongly demanded — `groundAfter` made it
  unnecessary THERE, and cannot help HERE (it is substitution-blind, so it cannot see `d` decrease
  and returns `false` at every numeral fuel). ★ Concrete-depth instances price fine today
  (`ulGrayWalk(1,0,1,0)` measures `toff=2, cliff=3`; `bqTree`'s declared `toffoli: 2^d − 1` is
  exactly the closed form), so the gap is precisely the parametric step.
  ⚠ `groundAfter` CANNOT help here and it is worth knowing why: it is substitution-blind, so it
  cannot see `d` decrease, and it returns `false` for a self-recursive gadget at every numeral fuel.

  **STILL REACHABLE AND UNWRITTEN — 9 rows, all ordinary work.** ✅ `ulAddrFlips`, `ulWordCnots`
  and `ulIteration` are CLOSED (2026-08-25 second pass); the complemented `sum_bitmask` that
  `ulAddrFlips` needed exists now and took no induction. What is left:

  * **`ulMultiIteration`** — a call-cell loop REINDEXED `k ↦ 2^w−1−k`. Cost side is
    `CostCallLoop.cost_call_forRange_sum_env` (the Σ form — the cell VARIES with `k`) then
    `Finset.sum_range_reflect`; both rails are already spent in the sibling file.
    ★ MEASURED at `(w,W) = (2,4)` over the table `[5,3,9,14]`: `(t,toff,cliff) = (112,16,17)`, and
    the `.prog`'s `Σ v < 2^w . (2(w−popc(w,v)) + popc(W, T[tOff+v]))` evaluates to `[6,4,4,3]`
    summing to **17** — it AGREES. ⚠ What is left is the SPEC side: an `SExpr.sum`, so
    `QParamEval.evalF_sum_nat` at a summand carrying BOTH a `SExpr.sub` (needing `popcN_le` under
    the binder) and a `SExpr.idx`. Assembly, not a missing rule. ⚠ `hfc` forces the fuel:
    `groundAfter` must be certified at a NUMERAL above the cell's call depth, so the row has to be
    stated at `F + 14`, not `F + 11`.
  * **the six non-Gray Windowed rows** and **BabbushQROM's two leaf rows** (`bqLeafCopy`,
    `bqLeafCopyRev`). ⚠⚠ BOTH FILES STILL HAVE NO `prog_env` — binding them is step one, and until
    that exists **no row of either has ever been priced through `Circ.cost?`**.

⚠⚠ **A RECORDED REFUSAL IS A HYPOTHESIS.** Three were overturned on 2026-08-24 and six more on the
day after. I filed `gidLast`/`gidLastRev` as needing `elab_ite_true` by hand. They do not: at
`GExpr.lit (m+1)` the elaborator's `GPred.eval` sees `Nat.beq (Nat.succ m) 0`, which reduces to
`false` **structurally**, so the branch is taken during elaboration and the cost is plain `rfl`.
And the guard IS load-bearing: the same gadget at `i = 0` prices at `clifford 0`, not the declared
`1` — a symbolic-`i` row would be FALSE.

## 4. THEN THE SEMANTIC COLUMN — AND IT IS WEAKER THAN IT READS

⚠⚠⚠ **FOUR VACUITY MODES, EACH WITH A COMPILED CONTROL** (a threat-model sweep produced Lean files
that exit 0 while proving nothing). Fix these BEFORE adding state rows; otherwise you are adding
rows to a corpus whose anti-vacuity discipline is broken.

1. **`specTriple` NEVER READS `requires`.** Only `specSat` applies `SpecBlock.pre`, and `specSat`
   has zero uses. At `bits = 0` the bands are empty, `padBand = 1`, and `ensures` becomes
   `1·ρ·1ᴴ = ρ` — true of every channel. Compiled control proves `specTriple` for an ARBITRARY `C`.
2. **THE REPO'S OWN `_row_is_satisfiable` GUARDS ARE VACUOUS.** `∃ C, specTriple …` never mentions
   the program, and `pad_u` is `0` for `q ≥ dim`, so the zero channel discharges it.
3. **Binder bounds read `0` for absent names** (`Ctx.lookupVar … .getD 0`), so `∀ x < N` at a `Ctx`
   without `N` means `∀ x < 0`. **38 of 116** blocks bind on a bare parameter name.
4. **Fuel below threshold makes `hC` uninhabited**, so the row proves anything. Shipped rows are
   safe (`maModAddConst` 26 vs threshold 20; `ccAdder` 8 vs 5) but nothing pins fuel to the body.
   **`#eval (elabAt …).comReady` is computable, instant, and closes this.**

★ **THE VERIFIER** the owner asked for is designed but NOT built (its agents died on session
limits). The core principle worth keeping: **the typechecker is the verifier** — generate the
obligation from the `.prog` in a file the Verifier controls, then elaborate
`example : <generated obligation> := UserProof.thm …`. No regex on statements; Lean decides.
Then `#print axioms` the composed term, and have the Verifier **discharge satisfiability itself**
rather than trust a companion theorem (see hole 2).

---

## 5. ⚠⚠ THE WORKING TREE IS SHARED AND HOSTILE — THIS COST MORE THAN THE PROOFS DID

* **Another session commits every few minutes and reverts files under you.** Two finished,
  green-building generations of proofs were **deleted from the working tree before staging** — the
  second despite chaining generate→build→add→commit as one step. A 10-minute Lean build sits
  inside the revert window, so **atomicity on your side cannot win.**
* **`git add <explicit path>` does NOT protect you** — it commits the *file*, and both sessions
  edit the same files. I swept another lane's work into my commits **three times** and had to
  amend messages to name both authorships.
* **What actually works: a filename no other lane is touching.** That is the only reason
  `CorpusArithResourceMeas.lean` survived. Prefer a NEW file with its own `prog_env` /
  `qparmspec_def` (a re-read of the same text is not a second source) over editing a lane's
  corpus file. **Consider `EnterWorktree` — it would have prevented all of it.**
* Oleans are invalidated mid-run; `git` blocks on `index.lock`. Expect both.
* **Delegation is currently unreliable**: three workflows died on session limits (~2.6M subagent
  tokens, zero rows). The fourth succeeded and produced 5 files / 36 rows — so it CAN work, but
  budget for the failure and always re-verify agent output (build it, `#print axioms` it, re-price
  at held-out points, and check for smuggled-in loop inductions).

---

## 6. THE STANDARD

* **A spec is a CLAIM; a discharged column is a PROOF.** Editing a `resource` number to match
  `Circ.cost?` is just a different guess until `specCostOK` closes on it.
* **A CHECK WITH NO NEGATIVE CONTROL IS NOT A CHECK.** Every column here ships one, and the best of
  them (`_refutes_the_old_number`) re-runs the predicate against the number it rejected, so a fix
  cannot silently regress.
* **READ THE PARSE, NEVER THE SOURCE TEXT.** `#eval repr <g>R.resource` before pinning.
* **FIT AT ≥3 POINTS, CONFIRM AT A HELD-OUT FOURTH.** A form fitted at one point is a guess — and
  a coincidence at a symmetric point hid a real defect in `maModMultInPlace` today.
* **NEVER EDIT THE `.prog` TO MAKE A PROOF CLOSE.** A disagreement is a FINDING. Settle which side
  is wrong by pricing, with a control, and say so in the commit.
