> **EXECUTED 2026-07-25.** All nine steps below were carried out (step 9 = hardening, tracked
> separately). `GateLangX.lean` is deleted; `FormalRV/Shor/Program/GateLang.lean` is the one
> language. Deviations from the plan as written, and why, are listed at the end of the file
> under "Executed — deviations".

# MERGE_PLAN — one language: `GateLangX` folded into `GateLang`

*Executable plan. No `.lean` file was created, edited or deleted to produce it.*
*Every claim below was re-derived first-hand from the current file contents (2026-07-25), not
inherited from `LANGUAGE_RECONCILIATION.md`. Where I disagree with that document I say so.*

**Decision, one line:** merge X's features INTO `GateLang` as a strict superset — 18 `Circ`
constructors, `GPred` kept and widened by one constructor, `prim` KEPT, `Circ.mz` and `Circ.shift`
deleted. `Equiv.lean`'s 47 theorems and 12 `decide` anchors are untouched **in statement**; exactly
two of its declarations gain one match arm each.

---

## 0. Baseline (measured now — the next agent must reproduce these before touching anything)

| Check | Result |
|---|---|
| `lake build FormalRV.Shor.Program.DenoteU` (the A chain) | **PASS**, 2715 jobs, exit 0 |
| `lake build …GE2021Composed …Gidney2025Composed …GE2021Circuit …Gidney2025Circuit` (the X chain) | **PASS**, 8914 jobs, exit 0 |
| `#print axioms` on the 15 Equiv + 3 SpecTransplant + 6 Denote + 12 DenoteU gates | all `[propext, Classical.choice, Quot.sound]` (one is `[propext]` alone) |
| `sorry` / `native_decide` / bare `axiom` in `Shor/Program/` | none |

### Facts that change the prior analysis

1. **`GateLangX` has moved on.** It now has **15** constructors, not 14 — `inv` was promoted to a
   constructor (GateLangX.lean:147) with the comment that `reverse` must run *after* `call`
   inlining. `Circ.reverse` is a function (:210) that `inv` is interpreted through.
2. **The X side is now much bigger than "GidneyPrograms + GidneyWeld".** Seven more untracked
   modules ride on `GateLangX`: `GateLangLower.lean`, `GE2021Circuit.lean`, `GE2021Composed.lean`,
   `GE2021StageWeld.lean`, `Gidney2025Circuit.lean`, `Gidney2025Composed.lean`,
   `SemiClassicalWeld.lean`. Together the X side now carries **18 theorems, 86 `#guard`s, 6
   `#eval`s** — the `#eval`→`#guard` conversion the reconciliation asked for has already happened
   (`chk!`/`cmp!` at GidneyPrograms.lean:33 and GidneyWeld.lean:141 fail the build on mismatch).
3. **★ `prim` is now load-bearing and MUST NOT be deleted.** The reconciliation's item 9 ("delete
   `prim`; it has 0 mentions in Equiv and 0 in SpecTransplant; only ShorFull(3) + AuditManifest(3)")
   is **stale and wrong today**. Current counts: ShorFull **6**, AuditManifest **3**, Denote **32**,
   DenoteU **19** = **60 occurrences**, and `Denote.matchShorProgram` (Denote.lean:132),
   `DenoteU.splitMeasure` (:88) and `DenoteU.denoteU` (:134) *structurally pattern-match* on
   `prim "npar_H"` / `prim "QFTinv"` / `prim "measure_phase"`. Deleting `prim` destroys two
   capstones (`Denote.shorProgram_succeeds`, `DenoteU.shorProgram_succeedsU`), the frozen digest, and
   ~20 program-sensitivity theorems. **REJECTED.**
4. **The A-side `Circ.mz` constructor is dead** — zero uses in `Gadgets`, `ShorFull`, `Equiv`,
   `SpecTransplant`, `Denote`, `DenoteU`, `AuditManifest`, `scripts/` (grep). Every `Circ.mz` in the
   tree is X's two-argument derived form. So taking X's `mz` costs nothing.
5. **`Circ.shift` (GateLang.lean:225) is dead** — 1 grep hit repo-wide, its own definition.
6. **The A chain IS in the default build target** (`FormalRV.lean:50,51,57,62`); the X chain is not.

---

## 1. Construct-by-construct diff, with a verdict for every difference

Verdict key: **KEEP-A** / **TAKE-X** / **UNIFY** (how) / **DELETE**.

### 1.1 `GExpr`

| # | Difference | Verdict | Reason (one line) |
|---|---|---|---|
| E1 | X adds `idx (name) (i)` — array-valued parameter | **TAKE-X** | GE2021's `w[j]`/`off[r]` and Gidney-2025's `Pf[i]` have no closed form; 8 live sites (`GidneyPrograms` 6, `Gidney2025Circuit` 1, `Gidney2025Composed` 1). Nothing else expresses them. |
| E2 | `eval` arity: A `(env) : GExpr → Nat`; X `(aenv) : GExpr → VarEnv → Nat` | **UNIFY** → `GExpr.eval (env : VarEnv) (aenv : ArrEnv := []) : GExpr → Nat` | A's order and A's *dot-notation shape* win because A has **94** call sites (Equiv 75, DenoteU 12, Denote 7) against X's **26** (GidneyWeld 14, GateLangLower 12). A's sites need **zero** edits; X's are a 26-site argument swap. |
| E3 | `VarEnv`/`ArrEnv` abbrevs | **TAKE-X** | Naming only; makes every signature readable. |
| E4 | X's `GExpr.testBit c b = (c/2^b) mod 2` (a function returning `GExpr`) | **DELETE** | Superseded by `GPred.testBit`, which unfolds to `Nat.testBit` — literally the repo's target term (`cond (c.testBit k) …`, Equiv.lean:210/228). Its only client is `GidneyPrograms.bitOf`, which is retyped in §3 step 6. Keeping both spellings of "bit b of c" is exactly the drift the merge exists to kill. |
| E5 | X's `freeVars` / `arrSyms` | **TAKE-X** | New capability (C10 scoping); zero conflict. Must gain a `GPred` counterpart (§1.2). |
| E6 | `subst`, `prettyP`, `pretty` | **UNIFY** — A's text + the `.idx` arm from X | Byte-identical apart from `.idx`. |

**Known weakness carried forward, flagged not fixed:** `.idx n i` evaluates to `0` when the array is
unsupplied (GateLangX.lean:90). `wellScoped` catches it; the evaluator does not. See §5 R6.

### 1.2 Predicates

| # | Difference | Verdict | Reason |
|---|---|---|---|
| P1 | A has `GPred` (`testBit`, `isZero`); X deleted it and branches `ite` on "`GExpr` nonzero" | **KEEP-A** | `GPred.testBit` ⟶ `Nat.testBit`, the exact form of the repo's constant-read gadgets. Migrating to `(c/2^b) mod 2` needs a `Nat.testBit` bridge in **every** constant-read proof and touches 12 `GPred` sites in Equiv including `toGate_ite`, `prepConst_toGate`, `prepMasked_toGate`, `prepConstG_toGate`, `prepMaskedG_toGate`, `cAddModNG_toGate`. Cost/benefit is decisively against. |
| P2 | X's extra expressiveness (branch on any nonzero expression) | **UNIFY** — add `GPred.nonzero (e : GExpr)` | Carries all 7 of X's non-`bitOf` `ite` sites verbatim; `eval (.nonzero e) env aenv := e.eval env aenv != 0`. |
| P3 | X's `lt a b` as `sub b a ≠ 0` | **DO NOT ADD** a `GPred.lt` | X has no `lt` either; adding unused surface violates "nothing defined twice". `GPred.nonzero (.sub b a)` is the idiom. |
| P4 | `GPred.freeVars` / `GPred.arrSyms` | **ADD** (new) | Required so `Circ.freeVars`/`arrSyms` are total on the merged `ite`. |

### 1.3 `Circ` constructors — the merged set is **18**

| Ctor | A | X | Verdict | Reason |
|---|---|---|---|---|
| `skip` `X` `CX` `CCX` `seq` `ctrl` `embed` `call` | ✅ | ✅ | identical | no decision |
| `forRange` | ✅ | ✅ | identical | both fold LEFT into the accumulate tree |
| **`forRangeH`** | ✅ | ❌ | **KEEP-A — reject X's deletion** | `cuccaro_maj_chain` recurses head-first and `Gate` equality is **term** equality, so re-association is not provable by any lemma. 10 Equiv theorems + the capstone chain rest on it (see §2). |
| **`forRangeDown`** | ✅ | ❌ | **KEEP-A — reject X's deletion** | D9. Keeps the body `hi`-independent; the `hi-1-k` encoding needs a *membership-aware* fold congruence (`k < hi`, because `Nat` subtraction is wrong at `k ≥ hi`). 5 Equiv theorems rest on it. X itself re-introduced the mirrored index inside `reverse`. |
| **`mz`** | ✅ ctor `(q)` | ❌ (derived `(q c)`) | **TAKE-X**; delete A's constructor | A's constructor has **zero** uses anywhere (§0 fact 4). X's `mz q c = measure q c ⨾ cif c (X q)` is what Gidney's measured uncompute physically is; the reset becomes a consequence. |
| **`prim`** | ✅ | ❌ | **KEEP-A — reject X's deletion and reject reconciliation item 9** | §0 fact 3: 60 sites, three structural matchers, two capstones. Mitigate the "silent zero" instead: `basisDefined (prim …) = false`, `reverseOk (prim …) = false`, `cost? (prim …) = none` (§1.5). |
| `ite` | on `GPred` | on `GExpr`-nonzero | **UNIFY** → A's `ite (cond : GPred)` | See P1/P2. Porting cost on the X side is **7 edits** plus one retyped helper, not 15 (10 of X's 17 `ite` sites go through `bitOf`, which becomes `GPred.testBit` in one line). |
| **`H`** | ❌ | ✅ | **TAKE-X** | Needed by GE2021's semi-classical QFT and `hadamards`. |
| **`Rz q k`** (phase `−π/2^k`) | ❌ | ✅ | **TAKE-X** | C4/D5; matches the repo's own `ladderAngleAt`. |
| **`measure q c`** | ❌ | ✅ | **TAKE-X** | D4 — the single biggest win; without it no Gidney measured program exists. |
| **`cif c body`** | ❌ | ✅ | **TAKE-X** | D4's other half (classical feed-forward). |
| **`inv body`** | ❌ | ✅ | **TAKE-X** | Must be a *constructor*: `reverse` cannot descend into an un-inlined `call`, so reversal has to be deferred until `instantiate` (GateLangX.lean:142-146). Validated by the `unloop3` weld (GidneyWeld.lean:640). |
| **count** | 14 | 15 | **18** | skip X CX CCX H Rz measure cif prim call ctrl embed ite seq forRange forRangeH forRangeDown inv |

Derived (defs, not constructors) — **TAKE-X** wholesale: `Z`, `CZ`, `cphase`, `cphaseC`, `mz`.

### 1.4 Semantics and lowering

| # | Item | Verdict | Reason |
|---|---|---|---|
| S1 | `Circ.applyNat env : Circ → (Nat→Bool) → (Nat→Bool)` | **KEEP-A, verbatim signature**, extended with 5 identity arms (`H`, `Rz`, `measure`, `cif`, `inv`) | `Represents`, `represents_skip/X/CX/CCX/seq`, `majChain_represents`, `setBit_eq_update` (8 Equiv declarations) are stated on it and must not move. |
| S2 | `Circ.denote aenv env : Circ → (Nat→Bool)×(Nat→Bool) → …` (pair state) | **TAKE-X, ADDED alongside `applyNat`** | Needed for `measure`/`cif`. **Do NOT define `applyNat` as `(denote …).1`**: `represents_seq`'s proof `show Circ.applyNat env c₂ (Circ.applyNat env c₁ f) = …` needs `applyNat (seq a b) f ≡ applyNat b (applyNat a f)` *definitionally*, and the projection does not give that (the classical component after `a` is not `∅`). Two denotations on **one syntax** is not two languages. |
| S3 | executable `St` + `runAt` + `runOn` (+ `rd`/`growTo`/`wr`) | **TAKE-X** | C9: `denote` costs `2^n` when `#eval`ed (unshared closures). This is what makes the 86 `#guard`s possible at all. |
| S4 | `runOn?` guarded by `basisDefined` | **TAKE-X** | |
| S5 | `denote?` guarded by `basisDefined` | **ADD (new)** | Closes reconciliation reservation #2: the *proof-facing* denotation currently has no guarded entry, which is where the D5 trap can do damage. One line. |
| S6 | `Circ.toGate` — total, `ctrl` erased | **KEEP-A unchanged** (`env` first, `aenv := []`), new ctors ↦ `.I` | 152 mentions in Equiv. Changing it is pure churn: `toGate?` is the sound path and `Equiv`'s terms are all `ctrl`-free. Add `#guard (Circ.expand shorGadgets 16 (.call "modMulMCP" [.lit 3,.lit 5,.lit 2,.lit 3])).ctrlFree` so the *latent* D6/C0 hole is pinned closed where it matters. |
| S7 | `Circ.toGate?` (Option) + `Gate.ctrlBy` + `toGate!` | **TAKE-X, ADDED alongside**; reorder to `(env) (aenv := [])` | `Gate.ctrlBy` fails on `CCX` instead of dropping the control — the actual D6/C0 fix. Reordering costs 12 X-side sites and buys one consistent calling convention. New arms: `prim ↦ none`; `forRangeH` folds **right**, `forRangeDown` folds **left over the reversed range** (mirroring `toGate` exactly). |
| S8 | bridge `toGate?_eq_some_toGate` | **ADD in step 8 (optional)** | `c.ctrlFree → c.noCall → c.basisDefined → Circ.toGate? env aenv c = some (Circ.toGate env aenv c)`, one induction. Not on the critical path; do not block the merge on it. |
| S9 | `Cost` + `Circ.cost` | **TAKE-X + ADD `cost?`/`costDefined`** | X's `cost` silently returns `{}` on `call`; with `prim` kept it would also read a QFT as free — the exact C4 complaint. `cost?` returns `none` on `prim`/`call`/`inv`; `cost := (cost? …).getD {}` stays for the 3 display sites, each paired with a `#guard c.costDefined`. |
| S10 | `Circ.reverse` + `reverseOk` | **TAKE-X + 3 new arms** | `prim n args ↦ prim n args` (with `reverseOk (prim _ _) = false` — the inverse of a named unitary is a *different* named unitary); `forRangeH v lo hi b ↦ forRange v lo hi (b.reverse.substE mirror)` (action-correct; nothing reverses a `forRangeH` today); **`forRangeDown v hi b ↦ forRange v (.lit 0) hi b.reverse` — no index mirroring at all**, which is precisely the payoff of keeping D9's descending form. |
| S11 | `Circ.shift` (A) | **DELETE** | Dead (1 grep hit = its own definition); `embed` subsumes it (D1 closed). |
| S12 | `gateShift` | **UNIFY** — one copy | The two definitions are byte-identical. |
| S13 | `Circ.toBaseCom` (GateLangLower) | **KEEP** (it is X-side but has no A counterpart) | Only needs the new arms; see step 5. |

### 1.5 Gadget layer, expansion, guards

| # | Item | Verdict | Reason |
|---|---|---|---|
| G1 | `GadgetDef` / `GadgetEnv` / `GadgetEnv.find` / `GadgetEnv.pretty` | **UNIFY** — one copy (they are already identical) | |
| G2 | `Circ.substE` | **UNIFY** — one function, all 18 arms | |
| G3 | `Circ.expand1` / `expand` (A, fuel-based) | **KEEP-A** + `cif` and `inv` recursive arms | The 12 `by decide` anchors in Equiv and `AuditManifest`'s `#guard (Circ.expand shorGadgets 16 shorProgram).noCall` are stated on it. Document it as *parametric-level, hygiene-by-naming-convention; not for nested loops* (X's C11 finding). |
| G4 | `Circ.instantiate` (X: inline + resolve `ite` + unroll loops + **resolve call args to literals before substituting**) | **TAKE-X, ADDED alongside `expand`** | The literal-resolution *is* the capture fix (C11 = a second occurrence of D3). New arms: `prim` (args ↦ literals), `ite` on `GPred`, `forRangeH` (foldr, right-nested, `.skip` seed), `forRangeDown` (foldl over the reversed range, `.skip` seed). |
| G5 | `Circ.noCall` | **UNIFY** — `false` on `call` **and** `inv`, recurse through `cif`, `true` on `prim` | `prim` is a named unitary, not a call; `AuditManifest`'s guard still passes because `shorProgram` has no `inv`. |
| G6 | `basisDefined` | **TAKE-X + `prim ↦ false`** | Adding `prim` closes half of D5 for free; no existing `#guard` asserts `basisDefined` of a `prim`-containing program. |
| G7 | `reverseOk` | **TAKE-X + `prim ↦ false`** | |
| G8 | `ctrlFree` | **TAKE-X** unchanged | |
| G9 | `freeVars` / `arrSyms` / `wellScoped` | **TAKE-X** + arms for `prim`, `forRangeH`, `forRangeDown`, and the `GPred`-valued `ite` | Directly serves the frozen-digest goal (a hashed typo is worse than no hash). |
| G10 | `render` / `pretty` / `renderG` / `prettyG` | **UNIFY** — one of each, all 18 arms: A's `ite` lines (via `GPred.pretty`) + X's `H`/`Rz`/`measure`/`cif`/`inv` lines | Already near-identical. |

---

## 2. BLAST RADIUS

### 2.1 `Equiv.lean` under the RECOMMENDED plan — **0 of 47 theorem statements break**

Read, not guessed. The 47 theorems are at lines 45, 49, 51, 53, 56, 59, 74, 110, 140, 158, 207, 225,
242, 251, 253, 255, 258, 261, 264, 268, 289, 325, 350, 384, 392, 400, 414, 438, 440, 444, 466, 505,
514, 538, 568, 578, 586, 596, 609, 625, 643, 666, 701, 738, 751, 770, 791.

| What changes in Equiv.lean | Sites | Nature |
|---|---|---|
| `noVar` (:278) gains `\| .idx _ i => noVar v i` | 1 def | one match arm |
| `eval_cons_of_noVar` (:289) gains an `\| idx n i ih` induction case, `simp [GExpr.eval, ih h]`; optionally gains a trailing `(aenv : ArrEnv := [])` so X-side proofs can reuse it | 1 proof | one case; **all 8 call sites unchanged** (default arg) |
| everything else | 0 | — |

The other 45 theorems, all 12 `by decide` anchors, and every `#print axioms` line are **untouched**,
because: `toGate` keeps its name, arity (via the defaulted `aenv`) and every existing arm;
`applyNat` keeps its exact signature; `GPred` survives; `forRangeH`/`forRangeDown` survive;
`Circ.expand` survives; and the 90 `GExpr.eval`/`GPred.eval` mentions in Equiv (75 `.eval` + 15
inside `simp` argument lists) all still elaborate.

**Residual risk on those 45** (not a break, a *check*): 8 sites do `simp only [GExpr.eval]` /
`simp [GPred.eval]` (lines 151, 212, 230, 452, 479, 521, 549, 713). A defaulted extra parameter
changes the shape of the generated equation lemmas. This is the single thing that must be verified
empirically at step 1, with a named fallback (§4 STOP-1).

### 2.2 `Equiv.lean` under option (a) — X supersedes — for contrast

**44 of the 47 break.** Only three survive verbatim, because they are the only three that mention
neither `Circ`, `GExpr`, `GPred`, `toGate` nor `applyNat`: `foldl_range_stride2` (:74),
`foldr_range_stride2_desc` (:325), `gateShift_eq_shift` (:770).

| Cause | Theorems |
|---|---|
| `forRangeH`/`forRangeDown` deleted | `toGate_forRangeH`, `majChain_toGate`, `toGate_forRangeDown`, `majChain_toGate_env`, `umaChainRev_toGate`, `majChainInv_toGate`, `adder_toGate`, `compareConstG_toGate`, `ctrlCompareG_toGate`, `cAddModNG_toGate`, `modMulConstG_toGate`, `modMulConst_toGate`, `modMulInPlaceG_toGate`, `modMulMCP_toGate` (14) |
| `GPred` deleted | `prepConst_toGate`, `prepMasked_toGate`, `toGate_ite`, `cPrepConst_eq_G`, `cPrepMasked_eq_G`, `prepConstG_toGate`, `prepMaskedG_toGate`, `addConstG_toGate`, `condAddG_toGate`, `condSubG_toGate` (10 more) |
| `applyNat` → pair-state `denote` | `setBit_eq_update`, `represents_skip/X/CX/CCX/seq`, `majChain_represents` (7 more) |
| `toGate` → Option-valued `toGate?` | `toGate_skip/X/CX/CCX/seq/embed`, `toGate_forRange`, `qubitSwap_toGate`, `swapAccMult_toGate`, `revRegSwapG_toGate`, `encodeAdapter_toGate` (11 more) |
| `GExpr` arity + `.idx` | `eval_cons_of_noVar`, `noVar_gComplement` (2 more) |
| `expand` deleted | the 12 `by decide` anchors (not counted in the 47) |

And `majChain_toGate` is **not recoverable** (head-first vs left-assoc `Gate` *terms*), so the
capstone would permanently downgrade to the semantic `Represents` route — which in turn breaks
`SpecTransplant.astModMulFamily_eq`'s two-line `rw`+`rfl`, requiring a
`MultiplyCircuitProperty`/`ModMulImpl` transport along `uc_equiv` that **does not exist in this
repo** (grep: 0 hits). That would propagate to `astShorProgram_correct`,
`Denote.shorProgram_succeeds` and `DenoteU.shorProgram_succeedsU`. Option (a) is out.

### 2.3 Files that must be touched, with counts

| File | Tracked? | Edits under the recommended plan |
|---|---|---|
| `GateLang.lean` | tracked | the merge itself (~+450 lines): `GExpr.idx`, `GPred.nonzero`, 5 new `Circ` ctors, `mz`+`shift` deleted, X's whole function surface ported in, 7 existing A functions gain arms |
| `Equiv.lean` | tracked | **2** (one `noVar` arm, one induction case) |
| `Gadgets.lean` | tracked | **0** (its 3 `GPred` sites survive) |
| `ShorFull.lean` | tracked | **0** |
| `AuditManifest.lean` | tracked | **0** |
| `SpecTransplant.lean` | tracked | **0** |
| `Denote.lean` | untracked | **0** |
| `DenoteU.lean` | untracked | **0** |
| `scripts/emitters/EmitShorProgram.lean` | untracked | **0** |
| `GateLangLower.lean` | untracked | namespace+import rename; `comReady` +1 arm (`prim ↦ false`); `toBaseCom` +3 arms (`prim`/`forRangeH`/`forRangeDown`); 12 `.eval aenv env`→`.eval env aenv`; 1 `toGate? aenv env`→`toGate? env aenv`; 1 `ite` predicate |
| `GidneyPrograms.lean` | untracked | open rename; `bitOf` retyped (1 line, covers 10 `ite` sites); `nz` added; **7** `ite` sites wrapped |
| `GidneyWeld.lean` | untracked | open rename; `flatC` +3 arms (`prim`/`forRangeH`/`forRangeDown`); 14 `.eval` swaps; 1 `ite`; 1 `toGate?` |
| `GE2021Circuit.lean` | untracked | open rename; 3 `toGate?` |
| `Gidney2025Circuit.lean` | untracked | open rename; 2 `toGate?` |
| `SemiClassicalWeld.lean` | untracked | open rename |
| `GE2021StageWeld.lean` | untracked | open rename; 2 `toGate?` |
| `GE2021Composed.lean` | untracked | open rename |
| `Gidney2025Composed.lean` | untracked | open rename |
| `GateLangX.lean` | untracked | **DELETED** last |
| `THE_TWO_PROGRAMS.md`, `GIDNEY_PROGRAMS.md`, `LANGUAGE_RECONCILIATION.md` | untracked | prose: "fourteen constructors, no `prim`" → the merged description |

Nothing outside `FormalRV/Shor/Program/` refers to either language except
`scripts/emitters/EmitShorProgram.lean`, which opens `…Program.GateLang` and needs no change.

---

## 3. ORDER — nine steps, each individually green

Build command per step is given; **do not proceed to the next step until the stated gate passes.**
`lake build FormalRV` (~9670 jobs) only at step 8.

> **Before step 1:** back up the whole directory, because 15 of the files are UNTRACKED and
> `git checkout` cannot restore them:
> `cp -r FormalRV/Shor/Program "$SCRATCH/PROGRAM_BASELINE"`
> and save the baseline axiom lines: `lake build FormalRV.Shor.Program.DenoteU > "$SCRATCH/base_A.log" 2>&1`.

### Step 1 — `GExpr` (THE risk step)
Edit `GateLang.lean`: add `VarEnv`/`ArrEnv` abbrevs; add `GExpr.idx`; change
`GExpr.eval (env : VarEnv) (aenv : ArrEnv := [])`; add the `.idx` arm to `eval`, `subst`, `prettyP`;
add `GExpr.freeVars` / `GExpr.arrSyms`.
Edit `Equiv.lean`: `noVar` gains `| .idx _ i => noVar v i`; `eval_cons_of_noVar` gains the `idx`
induction case (and a trailing `(aenv : ArrEnv := [])`).
**Build:** `lake build FormalRV.Shor.Program.DenoteU`
**Gate:** exit 0; all 47 Equiv theorems and 12 `decide` anchors elaborate; the 36 `#print axioms`
lines are byte-identical to `base_A.log`.

### Step 2 — `GPred`
Add `GPred.nonzero`; thread the defaulted `aenv` through `GPred.eval`; add `nonzero` arms to `eval`,
`pretty`, `subst`; add `GPred.freeVars` / `GPred.arrSyms`.
**Build:** `lake build FormalRV.Shor.Program.DenoteU` — same gate. (Watch the two
`simp [GPred.eval]` sites, Equiv.lean:674/677.)

### Step 3 — the five new `Circ` constructors, and two deletions
Add `H`, `Rz`, `measure`, `cif`, `inv`. **Delete** the `mz` constructor and `Circ.shift`. Retype
`Circ.ite` — no change, it was already `GPred`. Extend the 7 surviving A-side `Circ`-matching
functions: `applyNat` (:134), `toGate` (:171), `render` (:194), `substE` (:270), `expand1` (:305),
`renderG` (:326), `noCall` (:361).
New `applyNat` arms — all identity, all documented as *restrictions*, guarded by `basisDefined`:
```lean
  | .H _,         f => f   -- NOT diagonal: no bit-value meaning; `basisDefined` rejects it
  | .Rz _ _,      f => f   -- diagonal: genuinely identity on bit values
  | .measure _ _, f => f   -- classical bits are not in this state space; use `denote`
  | .cif _ _,     f => f   -- ditto
  | .inv _,       f => f   -- no meaning until `instantiate`
```
New `toGate` arms: `| .H _ | .Rz _ _ | .measure _ _ | .cif _ _ | .inv _ => .I` (lossy by
construction — the docstring must say "use `toGate?`").
**Build:** `lake build FormalRV.Shor.Program.DenoteU`
**Gate:** same as step 1, **plus** `AuditManifest`'s `#guard shorProgram = …` still passes (the
frozen term is unchanged — only `Circ`'s constructor set grew).

### Step 4 — X's whole function surface, ported into `GateLang.lean` (purely additive)
`Circ.Z/CZ/cphase/cphaseC/mz`; `St`/`rd`/`growTo`/`wr`/`runAt`/`runOn`/`runOn?`; `denote` + new
`denote?`; `Gate.ctrlBy`/`toGate?`/`toGate!`; `Cost`/`Cost.add`/`instAdd`/`cost`/`cost?`/
`costDefined`; `reverse`; `instantiate`; `basisDefined`/`reverseOk`/`ctrlFree`/`freeVars`/
`arrSyms`/`wellScoped`.
The non-obvious new arms (write them exactly):
```lean
-- toGate?
  | .prim _ _ => none
  | .forRangeH v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldr
        (fun k acc => match b.toGate? ((v, lo.eval env aenv + k) :: env) aenv, acc with
                      | some g, some h => some (Gate.seq g h) | _, _ => none) (some .I)
  | .forRangeDown v hi b =>
      ((List.range (hi.eval env aenv)).reverse).foldl
        (fun acc k => match acc, b.toGate? ((v, k) :: env) aenv with
                      | some g, some h => some (Gate.seq g h) | _, _ => none) (some .I)

-- reverse
  | .prim n args         => .prim n args      -- reverseOk (prim _ _) = false
  | .forRangeH v lo hi b =>
      .forRange v lo hi (b.reverse.substE [(v, .sub (.sub (.add lo hi) (.lit 1)) (.var v))])
  | .forRangeDown v hi b => .forRange v (.lit 0) hi b.reverse   -- NO mirroring: D9's payoff

-- instantiate
    | .prim n args => .prim n (args.map (fun e => GExpr.lit (e.eval env aenv)))
    | .ite p a b   => if p.eval env aenv then Circ.instantiate genv aenv fuel env a
                                          else Circ.instantiate genv aenv fuel env b
    | .forRangeH v lo hi b =>
        let l := lo.eval env aenv; let h := hi.eval env aenv
        (List.range (h - l)).foldr
          (fun k acc => .seq (Circ.instantiate genv aenv fuel ((v, l + k) :: env) b) acc) .skip
    | .forRangeDown v hi b =>
        ((List.range (hi.eval env aenv)).reverse).foldl
          (fun acc k => .seq acc (Circ.instantiate genv aenv fuel ((v, k) :: env) b)) .skip
```
Guard polarity: `noCall` false on `call`,`inv`; `basisDefined` false on `H`,`call`,`inv`,`prim`;
`reverseOk` false on `measure`,`Rz`,`call`,`prim`; `cost?` none on `prim`,`call`,`inv`.
**Build:** `lake build FormalRV.Shor.Program.DenoteU` — no consumer sees these yet, so the gate is
just "still green".
*(`GateLangX.lean` is still on disk and still compiles: different namespace, no conflict.)*

### Step 5 — migrate `GateLangLower.lean`
`import`/`namespace` `GateLangX` → `GateLang`; `comReady` gains `| .prim _ _ => false` **before**
its `| _ => true` catch-all; `toBaseCom` gains `prim ↦ none`, `forRangeH`, `forRangeDown`; 12
`.eval aenv env` → `.eval env aenv`; `p.eval aenv env != 0` → `p.eval env aenv`; `toGate? aenv env`
→ `toGate? env aenv`.
**Build:** `lake build FormalRV.Shor.Program.GateLangLower`

### Step 6 — migrate `GidneyPrograms.lean`
`open …GateLangX` → `open …GateLang`. Then exactly two helper edits and seven call sites:
```lean
private def bitOf (c b : GExpr) : GPred := GPred.testBit c b   -- was `: GExpr := GExpr.testBit c b`
private def nz   (e : GExpr)   : GPred := GPred.nonzero e      -- NEW
```
Wrap in `nz` at lines **96, 136, 189, 209, 300, 308, 418** (`ite (v "i")` → `ite (nz (v "i"))`,
`ite (v "d")` → `ite (nz (v "d"))`, `ite (v "k")` → `ite (nz (v "k"))`,
`ite (sub (sub (v "n") n1) (v "k"))` → `ite (nz (sub (sub (v "n") n1) (v "k")))`).
The ten `bitOf` sites (157, 230, 324, 329, 387, 391, 435, 442, 646, 652) need **no** edit.
**Build:** `lake build FormalRV.Shor.Program.GidneyPrograms`
**Gate:** its 17 `#guard`s pass and the 6 `#eval` reports print `PASS`.

### Step 7 — migrate the six remaining X-side consumers, one build each
Order (dependency order, cheapest first):
`GidneyWeld.lean` → `GE2021Circuit.lean` → `Gidney2025Circuit.lean` → `SemiClassicalWeld.lean` →
`GE2021StageWeld.lean` → `GE2021Composed.lean` → `Gidney2025Composed.lean`.
`GidneyWeld.flatC` has **no** catch-all, so it must gain `| .prim _ _ => []`, and `forRangeH` /
`forRangeDown` arms (same body as `forRange`, with `forRangeDown` folding over
`(List.range …).reverse` and binding `(v, k)` with no `lo +`).
**Build each module separately.**
**Gate:** all **86** `#guard`s pass and the **18** theorems keep
`[propext, Classical.choice, Quot.sound]`. In particular the `unloop2`/`unloop3` welds
(GidneyWeld.lean:533, 640) still pass — they are the regression test for step 4's `reverse` arms.

### Step 8 — delete `GateLangX.lean`, then full build
`rm FormalRV/Shor/Program/GateLangX.lean`; `grep -rn "GateLangX" --include=*.lean .` must return 0
hits; update the three `.md`s. Then `lake build FormalRV` and the two chain builds from §0.
**Gate:** 9670-job build green; A-chain and X-chain axiom lines identical to `base_A.log`.

### Step 9 — hardening (SEPARATE commit; not part of the merge)
1. `toGate?_eq_some_toGate` and `applyNat_eq_denote_fst` bridge lemmas (S8, S2).
2. `#guard (Circ.expand shorGadgets 16 (.call "modMulMCP" [.lit 3,.lit 5,.lit 2,.lit 3])).ctrlFree`
   (pins D6/C0 shut where it matters) and
   `#guard shorProgram.wellScoped ["m","bits","N","a","ainv"] []`.
3. Put `GidneyWeld`/`GE2021Composed`/`Gidney2025Composed` into a **separate CI level** —
   `GidneyWeld` alone costs ~3700 jobs; do not put it in the fast target.
4. Decide the array-manifest question (§5 R6) before Phase 1A freezes anything.

**Commit hygiene:** one commit per step, each building on its own, staging only the paths that step
touched, by explicit path. Never `git add -A` — other agents are editing this tree.

---

## 4. NAME COLLISIONS — exact resolution

Merged namespace: **`FormalRV.Shor.Program.GateLang`**, merged file **`GateLang.lean`**.
`GateLangX.lean` and the namespace `…Program.GateLangX` cease to exist at step 8.

| Name | in A | in X | Merged resolution |
|---|---|---|---|
| `Circ` | 14 ctors | 15 ctors | ONE inductive, **18** ctors |
| `GExpr` | 8 ctors | 9 ctors | ONE, **9** ctors (A's 8 + `.idx`) |
| `GExpr.eval` | `(env)` | `(aenv) … (env)` | **`(env : VarEnv) (aenv : ArrEnv := [])`** — A's order; X's 26 sites swap |
| `GExpr.subst` / `prettyP` / `pretty` | ✓ | ✓ (+`idx`) | ONE each = A's text + the `.idx` arm |
| `GExpr.testBit` | — | function | **deleted** (E4) |
| `GExpr.freeVars` / `arrSyms` | — | ✓ | X's, verbatim |
| `GPred` | ✓ | *deleted by X* | A's, **+ `nonzero`**; `GPred.eval` gains the defaulted `aenv` |
| `Circ.mz` | ctor `(q)` | def `(q c)` | **X's def wins**; A's constructor deleted (0 uses) |
| `Circ.prim` | ctor | *deleted by X* | **A's, kept** |
| `Circ.ite` | `GPred` | `GExpr` | **A's (`GPred`)**; X's 7 nonzero sites wrap in `.nonzero` |
| `Circ.forRangeH` / `forRangeDown` | ctors | *deleted by X* | **A's, kept** |
| `Circ.H` / `Rz` / `measure` / `cif` / `inv` | — | ctors | X's, added |
| `Circ.seq` and `⨾` | `infixr:25` | `infixr:25` | **ONE** notation declaration (X's `@[inherit_doc Circ.seq]` form; add the missing doc string that currently warns at GateLangX.lean:150) |
| `Circ.applyNat` | ✓ | — | A's, kept, 5 identity arms added |
| `Circ.denote` | — | ✓ | X's, **added as a second denotation** (NOT as `applyNat`'s definition) |
| `Circ.toGate` | total | — | A's, kept; `(env) (aenv := [])` |
| `Circ.toGate?` / `toGate!` / `Gate.ctrlBy` | — | ✓ | X's, added; reordered to `(env) (aenv := [])` |
| `gateShift` | ✓ | ✓ (identical) | ONE copy |
| `Circ.substE` | ✓ | ✓ | ONE, 18 arms |
| `Circ.render` / `pretty` / `renderG` / `prettyG` | ✓ | ✓ | ONE each, 18 arms; A's `ite` lines + X's `H`/`Rz`/`measure`/`cif`/`inv` lines |
| `Circ.noCall` | ✓ | ✓ | ONE: `false` on `call` **and** `inv` |
| `GadgetDef` / `GadgetEnv` / `GadgetEnv.find` / `GadgetEnv.pretty` | ✓ | ✓ (identical) | ONE each |
| `Circ.expand1` / `expand` | ✓ | — | A's, kept (+ `cif`, `inv` arms) |
| `Circ.instantiate` | — | ✓ | X's, added (+ `prim`, `forRangeH`, `forRangeDown`, `GPred`-`ite` arms) |
| `Circ.shift` | ✓ (dead) | — | **deleted** |
| `Circ.reverse` | — | ✓ | X's + 3 arms (S10) |
| `Cost` / `Cost.add` / `Circ.cost` | — | ✓ | X's + `cost?` / `costDefined` |
| `basisDefined` / `reverseOk` / `ctrlFree` / `wellScoped` | — | ✓ | X's + `prim` arms |
| `VarEnv` / `ArrEnv` / `St` / `rd` / `growTo` / `wr` / `runAt` / `runOn` / `runOn?` | — | ✓ | X's, verbatim |
| `Circ.toBaseCom` / `toBaseCom!` / `comReady` | — | ✓ (GateLangLower) | stay in `GateLangLower.lean`, namespace renamed to `GateLang` |

Non-collisions worth noting so nobody "fixes" them: `GidneyWeld.Instr.mz` and
`FormalRV.Shor.MeasUncompute.EGate.mz` are different types in different namespaces and must be left
alone.

---

## 5. RISKS, STOP CONDITIONS, ROLLBACK

**Rollback mechanics.** `GateLang.lean`, `Equiv.lean`, `Gadgets.lean`, `ShorFull.lean` are TRACKED
and currently unmodified ⇒ `git checkout -- <explicit path>`. **Everything else in
`Shor/Program/` is UNTRACKED** (`GateLangX.lean`, `Denote.lean`, `GidneyPrograms.lean`,
`GidneyWeld.lean`, `GateLangLower.lean`, the four `GE2021*`/`Gidney2025*` files,
`SemiClassicalWeld.lean`, the `.md`s) ⇒ `git checkout` **cannot** restore them; rollback is a copy
back from `$SCRATCH/PROGRAM_BASELINE`. Make that backup before step 1 or do not start.

| # | Risk | Trip wire | Action |
|---|---|---|---|
| **STOP-1** | The defaulted `aenv` on `GExpr.eval` changes the generated equation lemmas and breaks the 8 `simp only [GExpr.eval]` / `simp [GPred.eval]` sites in `Equiv.lean` | any of the 47 theorems fails to elaborate at step 1 or 2 | **Revert step 1** (`git checkout -- GateLang.lean Equiv.lean`) and use the FALLBACK: leave `GExpr.eval (env)` **byte-identical**, give `.idx` the arm `=> 0` there, and add a separate `GExpr.evalA (env : VarEnv) (aenv : ArrEnv) : GExpr → Nat` that every array-aware function calls, plus `evalA env [] = eval env` by induction. Costs one extra function; costs Equiv nothing. |
| **STOP-2** | `by decide` on the 12 Equiv anchors slows down or hits `maxRecDepth` with the larger `Circ`/`GExpr` `DecidableEq` | any anchor fails or the file's build time doubles | Raise `set_option maxRecDepth` **locally around the anchors only**. **Never** `native_decide` (forbidden) and **never** delete or weaken an anchor. If that is not enough, STOP and report. |
| **STOP-3** | The frozen program's term changes | `AuditManifest`'s `#guard shorProgram = …` fails, or `Denote.matchShorProgram_shorProgram` stops being `rfl` | **Hard stop.** The digest is the anti-cheat; a merge is not allowed to move it. Revert the step. |
| **STOP-4** | Step 4's `reverse` arms for `forRangeH`/`forRangeDown` are wrong | GidneyWeld's `unloop2` (:533) or `inv(rowLoop3Rev)` (:640) `#guard` fails at step 7 | Fall back to X's uniform mirrored-index `forRange` rule for **all three** loop forms (action-correct, term-suboptimal), re-run step 7. Do not "fix" the weld. |
| **STOP-5** | A use of A's one-argument `Circ.mz` that the grep missed | step 3 fails to compile in a consumer | Re-add it under a **distinct** name `Circ.mzReset (q)`; never restore the two-different-arities collision. |
| **STOP-6** | A step "would work" if an existing theorem were restated | any temptation to change `modMulMCP_toGate`'s statement, to replace `majChain_toGate` by `majChain_represents`, or to relax an existing `#guard` | **Hard stop and report.** Downgrading the syntactic capstone to a semantic one is the exact failure mode this plan exists to avoid. |
| **STOP-7** | Another agent edits `Shor/Program/` mid-merge | `git status --porcelain FormalRV/Shor/Program/` differs from the step's expectation | Re-read the changed file before editing it; re-run that step's build; stage only your own paths. |
| **R8** | `flatC` (GidneyWeld) and `comReady` (GateLangLower) have no `_` catch-all for `prim` | build error at steps 5/7 | Expected, not a risk — the arms are listed in the step. Add `#guard` that no welded program contains `prim` if you want the stronger statement. |
| **R9** | `Circ.cost` reading a `prim` as free | resource claims silently under-count | Mitigated by `cost?`; enforce it by making every `#guard`-checked resource claim go through `cost?`, and pairing each of the 3 `cost` display sites (`GidneyPrograms.costOf`, `GE2021Circuit:78`, `Gidney2025Circuit:75`) with `#guard c.costDefined`. |

### R6 — the one design question this plan deliberately does NOT settle

Taking `GExpr.idx` moves qubit-layout data (GE2021's `prefixW`/`w[j]`, Gidney-2025's `Pf[i]`) out of
the frozen term and into an `ArrEnv`, which is an arbitrary Lean `Nat → Nat` that **no digest can
capture**. For the `AlgorithmManifest` goal that is a genuine weakening: the manifest would pin the
circuit *given an unhashed table*. `idx` is nevertheless required — those quantities have no closed
form and the X programs cannot exist without it. **Recommended follow-on (step 9.4, before Phase 1A
freezes anything):** require every frozen program to ship (a) `#guard p.wellScoped params arrNames`
and (b) a `#guard` pinning the first *N* values of each array symbol's defining Lean function.
Alternative, if the manifest must be self-contained: reinstate a `sumRange` expression form so the
prefix sums live inside the term. Decide explicitly; do not let it default.

---

## 6. What this buys

One `Circ`, one gadget layer, one substitution, one expansion story, one set of guards — and both
welds in the same object: `Equiv.lean`'s 47 syntactic `Gate`-term identities up to
`modMulMCP_toGate`, and `GidneyWeld`'s 58 gate-for-gate `#guard`s against the repo's real GE2021 and
Gidney-2025 objects, on the same syntax. `astShorProgram_correct` → `shorProgram_succeeds` →
`shorProgram_succeedsU` are untouched at every step, and the frozen digest never moves.


---

## Executed — deviations from the plan as written

1. **`GExpr.eval` argument order.** The plan's `(env : VarEnv) (aenv : ArrEnv := [])` was adopted
   and empirically verified: Lean's dot notation fills a mid-position `optParam` correctly, so
   `e.eval env` still elaborates and `simp only [GExpr.eval]` still fires. (A DIRECT, non-dot
   application `GExpr.eval env e` does NOT elaborate — there are none in the tree.) STOP-1's
   fallback was therefore not needed.
2. **`Circ.toGate` keeps its exact A-side signature** `(env : List (String × Nat))`, i.e. no
   `aenv`. Every Equiv call site is a DIRECT application `Circ.toGate env c`, which a
   mid-position `optParam` would break. `toGate` is documented as the total/lossy convenience
   path for array-free programs (`c.arrSyms = []`); `toGate?` is the sound, array-aware one.
   Same for `applyNat`, `expand`, `render`, `renderG`.
3. **`Circ.instantiate` keeps X's `(genv) (aenv) : Nat → VarEnv → Circ → Circ` order**, because
   its `env` grows during the recursion and must trail `fuel`. The convention is stated in the
   file: static configuration leads; where both environments are fixed parameters they are
   adjacent and ordered `(env) (aenv)`.
4. **`GidneyWeld.flatC` and `GateLangLower.toBaseCom` keep their `(aenv) …` order** — they are
   module-local lowerings whose `env` is a match argument, not part of the language surface.
5. **Two new guards beyond the plan**, closing the hole the plan left open at S1: `classicalFree`
   and `applyNatDefined` (= `basisDefined && classicalFree && arrSyms.isEmpty`) state
   `applyNat`'s actual domain, which is strictly smaller than `basisDefined` because `applyNat`
   has no classical register and no array environment.
6. **`GateLangLower.comReady` also refuses `prim`** (the plan said so) and gained explicit
   `forRangeH`/`forRangeDown` arms — its `| _ => true` catch-all would otherwise have passed a
   loop body without checking it.
7. **`Circ.cost` is `(cost? …).getD {}`** as planned; `costDefined` is provided. Step 9.2's
   `#guard`s on `ctrlFree` / `wellScoped` / `costDefined` were NOT added (hardening, separate
   commit, as the plan directs).
