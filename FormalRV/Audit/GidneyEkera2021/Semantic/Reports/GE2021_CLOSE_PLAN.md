# GE2021 — THE CLOSE PLAN

**Written 2026-08-25.**  Every number below is a reading from a probe committed alongside this
file, not a quotation.  Owner of `ResourceProof.lean` and `GE2021.prog`: this document does not
touch either; it is input.

> ## ⚠⚠ READ THIS BOX FIRST — THREE COLUMNS LANDED WHILE THIS WAS BEING WRITTEN
>
> I measured all nine open columns, then commit `095e9fbf` ("§16/§17 — the NARROW-LOOP family
> prices, and the RETRACTED coset-prep column comes back") arrived, and `§18` for `gIdealIQFT`
> followed.  **C6 (`gIdealIQFT`), C7 (`mulFromLowConst`) and C8 (`cosetPrepFromZero`) are DONE.**
> Their sections below are kept because the measurements in them are what the sections were built
> on and two of them are now corroboration, not instruction — see the ✅ banners.
>
> **CURRENT STATE: 13 of 19 proved, SIX open** — `ge2021Unlookup`, `gLaRunwayAt`, `gLaRwAtLoaded`,
> `gMultiplyAddRwLoaded`, `gModExpIdealLoaded`, `ge2021Ideal`.  That is now **one linear chain with
> a single root**: `ge2021Unlookup` (C1) is the only remaining unproved leaf, and the other five are
> composition over it.
>
> ★ **CORROBORATION WORTH HAVING:** §18 states `gIdealIQFT` at fuel `0 + 8` — **exactly the floor
> `8` this document's fuel ladder measured independently**, and its two anti-vacuity points are the
> two widths measured in §2 below.  The `crz_t_sum` / `crz_rot_sum` / `crz_cliff_sum` split is the
> `Finset.sum_range_succ` peel §4/C6 predicted.
>
> ✅ **AND THE THREE NEW COLUMNS ARE AXIOM-VERIFIED.**  `mulFromLowConst_R_count_parsed_holds`,
> `cosetPrepFromZero_R_count_parsed_holds`, `gIdealIQFT_R_count_parsed_holds`,
> `gIdealIQFT_column_is_satisfiable` and `gIdealIQFT_refutes_eleven_rotations` each depend on
> `[propext, Classical.choice, Quot.sound]` — read from the BUILT olean after `lake build
> FormalRV.Audit.GidneyEkera2021.ResourceProof` returned **exit 0**.
>
> ⚠ **IT TOOK THREE ATTEMPTS, AND THE FIRST TWO FAILURES WERE NOT GE2021's.**
> `FormalRV/QParamSpec/QParamCompose.lean:958–959` was red with two `Type mismatch` errors while
> uncommitted — another agent mid-write on a shared module `ResourceProof.lean` imports.  Per the
> standing rule I re-measured on a loop rather than "fixed" it, and it went green on its own.
> **A red tree here is a question about who is mid-write, not a defect report.**

Probes (all standalone — they re-parse `GE2021.prog` and import nothing from
`Audit/GidneyEkera2021/`, so they never contend for your olean):

| probe | what it settles |
|---|---|
| `scripts/probes/GE2021ColumnCensus.lean` | all nine open columns, five keys each, **inside the `requires`** |
| `scripts/probes/GE2021CellCensus.lean` | the four cell costs §10 asserts in prose |
| `scripts/probes/GE2021FuelLadder.lean` | the fuel floor of every column, at two widths each |
| `scripts/ge_probe_8c.lean` | §8c fires on the real parsed `czMasked` |
| `scripts/probes/QROMFuelBoundary.lean` | under-fuel is a wrong `some`, not a `none` |

---

## 0. ⚠⚠ THE HANDOFF LIST WAS STALE IN BOTH DIRECTIONS, AND THE COUNT HID IT

The brief I was given names **eight** open columns and puts `unaryQROMSegCoh` among them.  Measured
against the current file:

* **`unaryQROMSegCoh` IS CLOSED** — §15a/b/c, commit `56b15204`.  `lake build
  FormalRV.Audit.GidneyEkera2021.ResourceProof` → **exit 0**, and from the BUILT olean
  `unaryQROMSegCoh_R_count_parsed_holds`, `_R_count_parsed`, `_column_is_satisfiable`,
  `_circuit_costs_three_toffoli` and `_refutes_a_table_blind_cost` each depend on
  `[propext, Classical.choice, Quot.sound]` — no `sorryAx`.
* **`cosetPrepFromZero` IS RE-OPENED** — §14j, because `50b5e466` replaced `mulInPlaceConst` by
  `mulFromLowConst` inside it.
* **`mulFromLowConst` IS A NEW, NINETEENTH SPEC BLOCK** and has no column at all.

So the true state is **10 of 19 proved, NINE open** — not "10 of 18, eight open".  ★ Note how this
hid: the brief's count and the old count are both "eight", because one column came off the list at
the same time another went on.  *A defect can leave the line count exactly equal.*

**THE NINE OPEN AS MEASURED:** `ge2021Unlookup`, `gLaRunwayAt`, `gLaRwAtLoaded`,
`gMultiplyAddRwLoaded`, `gModExpIdealLoaded`, `gIdealIQFT`, `ge2021Ideal`, `cosetPrepFromZero`,
`mulFromLowConst`.  (Three of these closed hours later — see the box at the top.  **The
measurements in §2 are of all nine and remain the evidence for all nine**, including the three that
are now proved, where they are independent corroboration of a Lean proof.)

---

## 1. THE TWO INFRASTRUCTURE RESULTS — VERIFIED

### 1a. §8c, the array-Σ bridge (`Corpus/Rail.lean:1214`, `dbbff7f0`) — **HOLDS**

`lake build FormalRV.QParamSpec.Corpus.Rail` → **exit 0**.  From the built olean, all seven
declarations are `[propext, Classical.choice, Quot.sound]`: `valN_sum_bit_idx`,
`valN_sum_sum_bit_idx`, `arrRowPop_at_three_widths`, `arrRowPop_is_not_table_blind`,
`diagonal_is_no_row_of_nqProbe`, `valN_sum_bit_idx_refuses_a_moving_index`,
`valN_sum_bit_idx_is_satisfiable`.

The negative controls fail **for the stated reason**, checked individually:

* `arrRowPop_is_not_table_blind` — `0` vs `3`, the `ctxOf`-alone reading made numeric.
* `diagonal_is_no_row_of_nqProbe` — re-derived by hand: `nqProbe` is `row 0 ↦ 7 = 111₂`, all other
  rows `0`; the diagonal `Σ_{k<3} bit(A[k],k) = 1 + 0 + 0 = 1`, and the three row popcounts in the
  window are `3, 0, 0`.  `1 ∉ {3,0,0}`, so the non-symmetry claim is real and the control cannot
  pass by coincidence.
* `valN_sum_bit_idx_refuses_a_moving_index` — the statement **is** `hie` instantiated at `ie = .var v`
  and refuted.  This is the clause under test, not a syntactic mismatch.

`scripts/ge_probe_8c.lean` runs clean (**exit 0**, 53 s) and its three theorems are axiom-clean.
Its two `rfl` pins (`ge_bit_lookup`, `ge_czMasked_lookup`) close against the **current** parse, so
they are live anti-drift and not retyped source.

**Verdict: usable as written.**  `ge_czMasked_call_value` is the `hbo` cell `czUnlookup` needs;
the fuel really is `F+2` (`.sum` is fuel-transparent, `.app` is the only consuming arm — read off
`QParamExpr.lean:441`).

### 1b. The recursion verdict (`scripts/probes/QROMFuelBoundary.lean`, `d2037825`) — **HOLDS, with two corrections**

Re-ran: **exit 0**, 23 s.  Every number reproduces exactly, including the two anomaly tables
(`d=1: 7→12, 8→11, 9→12, ≥10→11`; `d=2: 13→31, 14→28, 15→29, ≥16→28`), `SELF-calls in body = 2`
measured off the parse, and the `j:=2 → cliff=9` perturbation at `d=1` fuel 9.

Two corrections to the write-up:

1. **"zero warnings/errors in the file" is false at file scope.**  `ResourceProof.lean` emits 31
   warnings: 22 `This simp argument is unused`, 8 `this tactic is never executed`, 1 unused
   variable, at lines 236–298, 1409–1410, 1653, 2866–2877, 3519.  ✅ **None is inside §15**
   (3586–4217), so the claim is true *of §15* and should be scoped that way.  ⚠ `this tactic is
   never executed` is the warning class this campaign's own trap list says to read.
2. **"`some` first appears at `6d+1`, and it is WRONG" is false at `d=0`** — there `6·0+1 = 1` and
   `cliff = 2`, which is correct.  The claim holds for `d ≥ 1`.  ⚠ And at `d=0` the wrong `some`
   is at fuel **3**, so the trap exists at every depth; it just is not always the *first* `some`.

**And the trap is worse than the write-up says** — see §3.

---

## 2. THE PER-COLUMN MEASUREMENT — NINE OF NINE AGREE

`scripts/probes/GE2021ColumnCensus.lean`.  Circuit side is `Circ.cost?` of the elaborated call; spec side
is the block's own `resource` entries evaluated by `evalZ`, a ℤ shadow of `SExpr.evalF`.

⚠⚠ **The instrument is calibrated before it is believed.**  `evalF` is ℂ-valued and
`noncomputable`, so nothing can `#eval` it.  §A runs `evalZ` on the **five columns Lean has already
proved**, where spec and circuit are equal *by theorem*:

| calibration column | circuit | verdict |
|---|---|---|
| `gRunwayAdd(4,2,2,0)` §11 | `toff=8 t=56 cliff=16` | all 5 keys ✓ |
| `powerProduct(3,0,8)` §12 | `toff=4 t=28 cliff=4` | all 5 keys ✓ |
| `maskedPhaseFlips(2,2,0,4,0)` §13 | `cliff=12` | all 5 keys ✓ |
| `mulInPlaceConst(4,3,11,0,4,8)` §14 | `toff=64 t=448 cliff=166` | all 5 keys ✓ |
| `unaryQROMSegCoh` d=2 §15 | `toff=3 t=21 cliff=28 meas=3` | all 5 keys ✓ — **reproduces §15c's own pin** |

⚠ `evalZ` is **ℤ, not ℕ**: `evalF`'s `.sub` is ℂ subtraction and only `toN` clamps, so a ℕ shadow
would monus a negative to `0` — the exact trap that already produced one false finding here.

⚠⚠ **§A′ negative controls, so the ✓s are readings and not the reporter's default:**

* table-blind ctx (`arrs := []`) → `maskedPhaseFlips` `clifford` reads **0** against circuit 12 → `✗`;
* `powerProduct` spec at `k=4` against the `k=3` circuit → `✗` on three keys.

### The table

All five `specCostOK`-constrained keys, each measured **inside the block's own `requires`**
(the probe evaluates `SProp'.holds` and prints the verdict; every row below printed `true`).

| # | column | point | circuit | five keys |
|---|---|---|---|---|
| 1 | `ge2021Unlookup` | `W=3 w=2 tOff=0` | `cliff=35 meas=3` | **AGREE** |
| 1′ | `ge2021Unlookup` | `W=5 w=4 tOff=1` | `toff=2 t=14 cliff=92 meas=7` | **AGREE** |
| 2 | `gLaRunwayAt` | `w=2 W=3 bits=4 gSep=2 pieceLen=2` | `toff=11 t=77 cliff=76 meas=6` | **AGREE** |
| 3 | `gLaRwAtLoaded` | `wExp=1 wMul=1 W=3 k=0 m=0` | `toff=11 t=77 cliff=80 meas=6` | **AGREE** |
| 4 | `gMultiplyAddRwLoaded` | `numWinMul=4 pass=0 m=0` | `toff=44 t=308 cliff=320 meas=24` | **AGREE** |
| 5 | `gModExpIdealLoaded` | `numMults=2 numWinMul=4` | `toff=176 t=1232 cliff=1280 meas=96` | **AGREE** |
| 6 | `gIdealIQFT` | `(wExp,expWire,numMults,nA)=(2,0,3,4)` | `t=8 cliff=20 rot=6` | **AGREE** |
| 6′ | `gIdealIQFT` | `(4,0,2,4)` | `t=12 cliff=32 rot=12` | **AGREE** |
| 7 | `cosetPrepFromZero` | `bits=4 cm=2 N=3 Ninv=11 k=1` | `toff=56 t=392 cliff=148` | **AGREE** |
| 8 | `mulFromLowConst` | `bits=4 low=2 cst=3 cstInv=11` | `toff=48 t=336 cliff=128` | **AGREE** |
| 9 | **`ge2021Ideal`** | `N=9=3·3, ehD=6, numMults=5, numWinMul=4` | `toff=552 t=3870 cliff=3535 rot=6 meas=255` | **AGREE** |

Row 9 is the whole program, at a point satisfying the **full** `requires` including both
Ekerå–Håstad root equations (`ehFactorHigh(6,9) = ehFactorLow(6,9) = 3`, `9 + 9 = 6·3`) and the
complete `ge2021Layout`.

### ⚠ One quoted point was outside its own `requires`

§10 measures `gIdealIQFT` at `(wExp,expWire,numMults,nA) = (2,0,3,2)`.  There
`numMults·wExp − nA ≤ nA` reads `4 ≤ 2` — **FALSE**.  The numbers agree anyway, and re-measured at
`(2,0,3,4)` and `(4,0,2,4)` — both inside — they still agree.  The conclusion survives; the
evidence for it had to be replaced.  Please fix the two numbers quoted in §10 item 5.

### The four "prose" cell costs (`GE2021CellCensus.lean`) — all four hold

* `ctrl u: Rz(t,d)` → `{t:=2, cliff:=2}` at `d=1`; `{rot:=2, cliff:=2}` at `d ∈ {2,3,4,8}`.
* `gIdealIQFTRead` whole = `tIdealRead`/`rotIdealRead`/`cliffIdealRead` at five `(wExp,m,nA)`
  points, **including `m=0` and `m=2` where `ladderLen` degenerates to `0`** and the
  `max(len−1,0)` monus arm is live.
* `powerProductRelease` = `cliffPPRelease(k) = 5·toffPP(k)+k+1`, `measPPRelease(k) = toffPP(k)`,
  at `k = 1,2,3,4`.
* `ge2021UnlookPhaseup` = `2·W + 3·czUnlookup`, `meas = W`, at three `(W,kL,kH)` points.

**Conclusion: there is no divergence anywhere in GE2021, and now that is measured at every column
rather than at three of them.  The remainder is EFFORT.**

---

## 3. ⚠⚠⚠ THE FUEL FINDING YOU MUST HAVE BEFORE YOU STATE ANY OF THESE

`scripts/probes/GE2021FuelLadder.lean`.  "Trustworthy" = priced **and** ground **and** invariant under
perturbing every loop-variable binding in the env (`i j k m p S mL mH`), because `cost?` reads a
free variable as `0`.

**THE SET OF TRUSTWORTHY FUELS IS NOT UPWARD CLOSED.**  This is stronger than `d2037825`'s finding
and it invalidates the obvious calibration heuristic:

```
gIdealIQFT (2,0,3,4):   fuel 3 RIGHT · 4,5,6,7 WRONG · 8+ RIGHT      (identical window at (4,0,2,4))
ge2021Unlookup w=2:     fuel 11 RIGHT · 12,13 WRONG · 14+ RIGHT
gLaRunwayAt w=3:        fuel 22 RIGHT · 23 WRONG · 24+ RIGHT
unaryQROMSegCoh d=2:    fuel 14 RIGHT · 15 WRONG · 16+ RIGHT
```

So *"the first fuel that prices"*, *"the first fuel that gives the right answer"*, and *"raise the
fuel until it stops changing"* are all unsafe — a one-step confirmation lands inside a bad window
in four of the nine columns.  The only sound floor is **last-bad + 1**.

**THE FLOORS** (each fitted to two widths or more — not one point and a plausible story):

| column | safe floor | fitted at |
|---|---|---|
| `unaryQROMSegCoh` | `6·d + 4` | d=1,2,3 |
| `ge2021Unlookup` | `14` (constant) | w=2 and w=4 |
| `gLaRunwayAt` | `6·w + 6` | w=2,3,4 → 18,24,30 |
| `gLaRwAtLoaded` | `6·w + 10` | w=2,3 → 22,28 |
| `gMultiplyAddRwLoaded` | `6·w + 12` | w=2,3 → 24,30 |
| `gModExpIdealLoaded` | `6·w + 16` | w=2,3 → 28,34 |
| `gIdealIQFT` | `8` (constant) | both widths |
| `cosetPrepFromZero` | `17` | — |

★ **The increments are a rule, not a fit:** `+2` per `forRange`-of-a-call level (exactly
`cost_call_forRange_sum`'s own `f+2`) and `+1` per plain call level.  `6w+6 → +4` (`gLaRwAtLoaded`'s
four `copyWindowTo` plus its own call) `→ +2` (a `for` over a call) `→ +4` (a `for` over a two-call
seq).  §15's `6d+14` clears the QROM floor by 10, so **every composite below has real margin**.

**Recommended convention, and it is the one the tree already uses:** state each column at
`F + 6·w + 14 + k` with `F` generalised, discharge the QROM sub-term with
`unaryQROMSegCoh_R_count_parsed_holds` (whose `off` parameter *is* the composition slack), and never
write a numeral.

---

## 4. THE CLOSE PLAN, COLUMN BY COLUMN

Everything named below **exists and is reachable from `ResourceProof.lean`'s current imports** —
checked by `#check` through the six it already has (`Corpus.Rail`, `QParamFromProg`, `FromProg`,
`QParamBinding`, `QParamEval`, `QParamCompose`).  ⚠ Two names in the standing rail list are
approximate: the real ones are `FormalRV.QParamSpec.Grover.cost_call_forRange_sum` /
`_const` (reachable) — **not** `cost_call_forRange_sum_bdd`, which lives inside
`Audit/Gidney2025/ResourceProof.lean` and would drag another paper's proof file in.  **No new
import is needed for any column below.**

---

### C1 — `ge2021Unlookup` — state at `F + 14` (**measured floor 14, constant in `w`**)

**The only unproved leaf of the whole remaining spine.**

Body is a five-way `.seq` of calls, not a loop.

**Circuit half** — `Grover.cost_seq` (×4) over:

| sub-call | source |
|---|---|
| `powerProduct(halfLo(w), …)` | ✅ §12 `powerProduct_elab_cost` |
| `powerProduct(halfHi(w), …)` | ✅ §12, second instance |
| `ge2021UnlookPhaseup(…)` | `Grover.cost_call_forRange_sum`, cell measured `{cliff := 2 + 3·czMasked(…, tOff·(W·2^kL)+i·2^kL), meas := 1}` |
| `powerProductRelease(halfLo(w), …)` | `cost_call_forRange_sum` twice (nested `for`), cell `{cliff := 5, meas := 1}` over `Σ_{i<k}(2^{k−1−i} − 1) = 2^k − k − 1` trips, plus `k+1` |
| `powerProductRelease(halfHi(w), …)` | same |

⚠ `ge2021UnlookPhaseup` and `powerProductRelease` have **no `spec` block** — they are internal, so
price them directly on the circuit; do not look for a column that does not exist.

**Spec half** — four of the five keys are array-free and bottom out in `toffPP(k) = 2^k − k − 1`
(`toffPhaseup`, `measUnlookup`, `t`, `rot: 0`).  Only `clifford` reads the table, through one term:

```
cliffUnlookup(W,w,tOff) = 2·W + cliffPP(halfLo) + cliffPP(halfHi)
                        + cliffPPRelease(halfLo) + cliffPPRelease(halfHi)
                        + 3·czUnlookup(W,w,tOff)
czUnlookup(W,w,tOff)    = Σ i < W . czMasked(halfLo(w), halfHi(w), tOff·(W·2^halfLo(w)) + i·2^halfLo(w))
```

Route, exactly as the array-Σ agent set out and I have now verified fires on the real parse:

1. `QParamCompose.evalF_app_sum_nat` on `czUnlookup`, with
   `g i = Σ_{mL ∈ range (2^halfLo w)} arrRowPop tb (tOff·(W·2^halfLo w) + i·2^halfLo w + mL) (2^halfHi w)`;
2. discharge its `hbo` with **`ge_czMasked_call_value`** (lift it from `scripts/ge_probe_8c.lean`) —
   §13's `czMasked_value` is pinned to `geCtxT` and **cannot** be spent under the binder;
3. `valN_mul` / `valN_add` for the `2·W + … + 3·(…)` envelope.

⚠ `harr` must come from a context carrying `arrs`; a `ctxOf`-alone `geCtx` silently asserts a
smaller, false number (`arrRowPop_is_not_table_blind` is that defect made numeric).

**Status: ORDINARY WORK.  No missing rule.**

---

### C2 — `gLaRunwayAt` — state at `F + 6·w + 14` (**measured floor `6·w + 6`; margin 8**)

Body is a three-way `.seq` of calls, and after C1 **all three sub-columns are proved**:
`unaryQROMSegCoh` ✅ §15, `gRunwayAdd` ✅ §11, `ge2021Unlookup` (C1).

`Grover.cost_seq` ×2; spec half is `toffLookupAdd` / `measLookupAdd` / `cliffLookupAdd`, each an
`.add` of three already-valued `.app`s — `valN_add` and the three sub-column value lemmas, no new
shape.  ⚠ The QROM sub-term must be taken at `off + 6·w + 14` with `off` generalised, which is what
`unaryQROMSegCoh_R_count_parsed_holds` is stated for.

**Status: PURE COMPOSITION once C1 lands.**

---

### C3 — `gLaRwAtLoaded` — state at `F + 6·w + 14`, `w = wExp + wMul` (**measured floor `6·w + 10`; margin 4**)

Five-way `.seq`: `copyWindowTo` ✅ ×2, `gLaRunwayAt` (C2), `copyWindowTo` ✅ ×2.  The `2·wExp + 2·wMul`
in the `clifford` line is exactly the four `copyWindowTo` (`wExp + wMul + wMul + wExp`) — confirmed
by the census (`cliff = 80` against `gLaRunwayAt`'s `76`, difference `4 = 2·1 + 2·1`).

`Grover.cost_seq` ×4 + C2.  **Status: PURE COMPOSITION.**

---

### C4 — `gMultiplyAddRwLoaded` — state at `F + 6·w + 14` (**measured floor `6·w + 12`; margin 2**)

Body is `for 0 ≤ k < numWinMul: gLaRwAtLoaded(…)` — a call whose body is a `forRange` whose cell is
a call with `k`-varying arguments.

* `toffoli` / `t` / `meas` — constant cell ⇒ `Grover.cost_call_forRange_const`.
* `clifford` — varying cell ⇒ `Grover.cost_call_forRange_sum`; the spec entry is literally a
  `.sum`, so `Rail.valN_sum` folds it with the cell supplied by C3 at a moving `tOff`
  (`((2m+pass)·numWinMul + k)·tSize`).  **Same shape as C1's `czUnlookup`** — a `Ctx`-general value
  lemma spent under a binder.
* ⚠ `costN?_env_congr` is the standing hazard here (the loop's cell is a CALL, so the elaboration
  env and the pricing env differ).  It lives in
  `Arithmetic/Corpus/CorpusArithResourceModAddChain.lean:1440` — **check reachability before you
  rely on it**; if it is not reachable, it is one `have` to restate locally, not a new rule.

**Status: ORDINARY WORK.**

---

### C5 — `gModExpIdealLoaded` — state at `F + 6·w + 18` (**measured floor `6·w + 16`; margin 2**)

⚠ This is the ONE place where `6·w + 14` does **not** clear the floor — the floor is `6·w + 16`.  Do not carry `+14` all the way up out of habit.

`for 0 ≤ m < numMults: gMultiplicationRwLoaded(…)`, and `gMultiplicationRwLoaded` is a two-call
`.seq` of `gMultiplyAddRwLoaded` at `pass = 0, 1`.  So: `cost_call_forRange_sum` over
(`Grover.cost_seq` of two C4 instances).

Spec side `cliffLaChain` is a **three-level** `Σ m < numMults . Σ p < 2 . Σ k < numWinMul . (…)`;
the outer two fold with `Rail.valN_sum`, the inner is C4's.  `toffLaChain` / `measLaChain` are
`2·numMults·numWinMul·(…)` — `valN_mul` over a constant cell.

**Status: ORDINARY WORK.**

---

### C6 — `gIdealIQFT` — ✅ **CLOSED at §18 (2026-08-25), after this was written**

★ Kept as corroboration: §18 states the column at fuel `0 + 8` — **the exact floor measured
independently by `GE2021FuelLadder.lean`** — and its `crz_t_sum` / `crz_rot_sum` / `crz_cliff_sum`
are the last-trip peel predicted below.  §18a shipped the two ℕ bridges (`evalF_min_one`,
`evalF_max_sub_one`) that the `min`/`max`-over-a-ℂ-subtraction needed; those were the one genuinely
missing pieces and this document under-called them as "ordinary".  The analysis below is otherwise
what happened.

<details><summary>the analysis, as written before §18 landed</summary>

**(fuel `F + 9`; the one INDEPENDENT remainder)**

⚠⚠ **§10 calls this "blocked on SHAPE".  It is not.**  The shape is two nested `forRange`s where
the inner one's lower bound `(m·wExp//nA)·nA` is non-zero and depends on the outer binder — and
`Grover.cost_call_forRange_sum` already takes `lo` as an arbitrary `GExpr` and binds `lo + k`.  §10
correctly says "`cost_call_forRange_sum` applies at each level"; what it calls the remaining work
is *the arithmetic reconciliation*, and **that reconciliation is one line**:

The inner range is `u ∈ [lo, hi)` with `hi = m·wExp + i`, so `len = ladderLen(wExp,nA,m,i)` and the
rotation depth is `d = hi − u`, which runs over `1, 2, …, len`.  Therefore **exactly one trip has
`d = 1`** (when `len > 0`) and `len − 1` trips have `d ≥ 2`.  With the measured cell costs
(`d=1 ↦ {t:=2, cliff:=2}`, `d≥2 ↦ {rot:=2, cliff:=2}`):

```
t     per (m,i) = 2·min(len,1)      = tIdealRead's summand
rot   per (m,i) = 2·max(len−1,0)    = rotIdealRead's summand
cliff per (m,i) = 2·len + 1  (the H) → wExp + 2·Σ_i len = cliffIdealRead
```

So the proof is `Finset.sum_range_succ` peeling the last trip of the inner range, plus the
`len = 0` case — **and I have measured the identity to hold at five `(wExp,m,nA)` points including
both degenerate ones.**

Chain: `cost_call_forRange_sum` (outer, over `m`) → `cost_call_forRange_sum` (over `i`) →
`Grover.cost_unrollAsc_sum` or `cost_forRange_sum` for the innermost `u`-loop → the split above →
`Rail.valN_sum` ×1 on the spec side (`Σ m < numMults . tIdealRead(wExp,nA,m)` etc.), with
`evalF_fdiv_nat` for the `//` inside `ladderLen`.

**Status: ORDINARY WORK.  The blocker as previously stated is retracted.**

</details>

---

### C7 — `mulFromLowConst` — ✅ **CLOSED at §16 (2026-08-25), after this was written**

<details><summary>the analysis, as written before §16 landed — it named the right pieces</summary>

**(fuel `F + 14`, from `cosetPrepFromZero`'s floor of 17)**

§14j already names this correctly and I confirm it: what is missing is
`mulAccConstLow_elab_cost` (§14's `mulAccConst_elab_cost` at a `low`-bounded loop),
`mulFromLowConst_elab_cost`, and the two `define` values `toffMulFromLow` / `cliffMulFromLow`
(which need `cliffMulAccConstLow`, i.e. §14's `cliffMulAccConst_value` with the range changed from
`bits` to `low`).  `accYSwapG_elab_cost` ✅ and `popCount_value` ✅ are reused unchanged.

**Status: A TRANSPLANT OF §14 WITH ONE BOUND CHANGED.**

</details>

---

### C8 — `cosetPrepFromZero` — ✅ **CLOSED at §17 (2026-08-25), after this was written**

<details><summary>the analysis, as written before §17 landed</summary>

**(fuel `F + 17`)**

Three-way `.seq`: `hadamards` ✅, `mulFromLowConst` (C7), `addConstInto` ✅.  `Grover.cost_seq` ×2.
The retracted §14j block can come back essentially verbatim with `mulInPlaceConst` → C7 and
`toffCosetPrep` now taking `(bits, cm)`.

⚠ Re-pin `geGadgets_count` at **35** and re-run the five `*_defines` / `*_lookup` /
`*_is_the_parse` pins §14j lists — they are what caught the drift and they must be what confirms
the repair.

**Status: PURE COMPOSITION once C7 lands.**

</details>

---

### C9 — `ge2021Ideal` — state at `F + 6·w + 20` (**NEW SHAPE — read this before starting**)

⚠⚠ **This is the tree's first PROGRAM-LEVEL resource column.**  All ten proved GE2021 columns and
all of Gidney2025's are about `elabAt … (Circ.call name args idM)`.  `ge2021Ideal` is a `program`
block: its subject is `prog_def`'s `Circ` elaborated with a **`VarEnv`** carrying every parameter,
with no `elab_call_idM` peel at the top.  (DJ's whole-program column is *semantic* — `toBaseCom` —
not a `SpecCost`, so it is not a template for this.)

`SpecCost` takes a plain `Circ`, so nothing blocks it, and §C of `GE2021ColumnCensus.lean` is the
evidence that the shape prices: `elabAt geG aenv 200 topEnv geTop` is ground and costs
`{toff := 552, t := 3870, cliff := 3535, rot := 6, meas := 255}`, matching the `resource` line on
all five keys.

Body is a seven-way `.seq`: `cosetPrepFromZero` ×2 (C8), `hadamards` ✅, `X(ctrl)`,
`gModExpIdealLoaded` (C5), `gIdealIQFT` (C6), `gExpAllMeasure` ✅, `readout` ✅.  `Grover.cost_seq` ×6.
The `+ numMults·wExp + 1` in the `clifford` line is the `hadamards` block plus the single `X`.

⚠ `outcomes` (`Pr[ ehGoodPair(…) ] ≥ 1/8`) is **not** a `specCostOK` key and is not touched by any
of this — see the standing note that the `outcomes` checker exists but is not folded into
`specTriple`.

**Status: PURE COMPOSITION once C5, C6, C8 land — but budget for the new subject shape.**

---

## 5. THE HONEST COUNT

**Ordinary work: 6 of 6.  Genuinely blocked: 0.**

As measured when this was written (nine open), and as it stands now that §16/§17/§18 have landed:

| | when measured | **now** | which (now) |
|---|---|---|---|
| proved | 10 | **13** | the ten, plus `mulFromLowConst` §16, `cosetPrepFromZero` §17, `gIdealIQFT` §18 |
| needs a real proof, no missing rule | 4 | **2** | `ge2021Unlookup` (C1), `gMultiplyAddRwLoaded` (C4) |
| pure composition over the above | 5 | **4** | `gLaRunwayAt`, `gLaRwAtLoaded`, `gModExpIdealLoaded`, `ge2021Ideal` |
| **blocked on a missing rule** | **0** | **0** | — |

**The remainder is now ONE LINEAR CHAIN WITH A SINGLE ROOT.**  Everything left is downstream of
`ge2021Unlookup`:

```
C1 ge2021Unlookup ─▶ C2 gLaRunwayAt ─▶ C3 gLaRwAtLoaded ─▶ C4 gMultiplyAddRwLoaded ─▶ C5 gModExpIdealLoaded ─▶ C9 ge2021Ideal
   (real proof)        (compose)         (compose)           (real proof: Σ-fold)        (compose)              (compose, NEW SHAPE)
```

★ **So `ge2021Unlookup` is the whole remaining lever**, and its only non-trivial key is `clifford`
via `czUnlookup` — for which `ge_czMasked_call_value` is verified, paste-ready, and stated at
exactly the generality (`Ctx`-general, arguments as `SExpr`s) that lets it be spent under the outer
`Σ`'s binder.  The two `real proof` boxes are the same shape as each other and as C1: **a
`Ctx`-general value lemma folded through `evalF_app_sum_nat` / `valN_sum`.**  There is one
technique left to apply, three times.

⚠ C9's *new subject shape* (a program body, not a `Circ.call`) is the only thing in the remaining
six that no existing GE2021 or Gidney2025 column has done before.  Budget for it; do not be
surprised by it.

## 6. ⚠ WHAT THIS DOES **NOT** SAY

A green column proves the artifact is **internally consistent** — its `resource` line is exactly
what its circuit costs.  It says nothing about whether that circuit is the **paper's**.  §10 item 7
records three implementation defects (the `+1 per piece` adder Toffoli, the coset-prep control loop,
the `1.244 %` exclusion) and **none of them is touched by anything above**.  A green column and a
faithfulness gap are orthogonal.

Nothing here proves `depth` / `width` / `ops` / `qubits`: `specCostOK` reads them as `True`.
