> **RESOLVED 2026-07-25 — option (b) was executed.** `GateLangX.lean` no longer exists; its
> content is merged into `FormalRV/Shor/Program/GateLang.lean` as a strict superset (18 `Circ`
> constructors). `GPred`, `prim`, `forRangeH` and `forRangeDown` were KEPT, exactly as this
> document recommends. All 47 `Equiv` theorem statements are unchanged and their axiom lines are
> byte-identical to the pre-merge baseline. This file is kept as the analysis of record; the
> executed plan is `MERGE_PLAN.md`.

# Reconciling `GateLang` and `GateLangX` — analysis and recommendation

*Analysis only. No `.lean` file was created, edited or deleted for this report.*

**Recommendation up front: option (b) — merge X's improvements INTO `GateLang`, as a strict superset,
keeping `forRangeH`/`forRangeDown`/`GPred`/`toGate`.** X is a better *language design* and a much
better *engineering artifact*, but it deleted exactly the two constructors the only proven chain in
this layer rests on, and it deleted them for a reason (`seq`-tree matching) that the D1–D9 findings
had already identified as load-bearing syntax, not decoration. Merging costs ~3–4 days of mechanical
work with zero risk to `astShorProgram_correct`; superseding costs re-establishing 47 theorems plus a
`uc_equiv` transport that does not exist in the repo, and would likely downgrade the syntactic
capstone to a semantic one.

---

## 0. Facts established empirically (§4 of the task, reported first because everything depends on it)

| Check | Result |
|---|---|
| `lake build FormalRV.Shor.Program.GateLangX` | **PASS**, exit 0, 3 jobs. One warning (`Circ.seq does not have a doc string`, GateLangX.lean:144). |
| `lake build FormalRV.Shor.Program.GidneyPrograms` | **PASS**, exit 0, 4 jobs. 14 `#eval` checks all print `PASS`. |
| `lake build FormalRV.Shor.Program.GidneyWeld` | **PASS**, exit 0, **3687 jobs** (it imports 18 audit modules). **51 syntactic weld checks + 4 fuzz checks all print `PASS`.** |
| `lake build FormalRV.Shor.Program.SpecTransplant` (the incumbent chain) | **PASS**, 2712 jobs. `astModMulFamily_eq`, `astShorProgram_correct`, `astShorProgram_correct_wt` all `[propext, Classical.choice, Quot.sound]`. |
| `sorry` / `native_decide` / bare `axiom` / `admit` in GateLangX, GidneyPrograms, GidneyWeld | **none** (grep, 0 hits). |
| Are the Gidney programs real or stubs? | **Real.** `ge2021Program` (GidneyPrograms.lean:631) and `gidney2025Program` (:677) are full ASTs over a 29-gadget library (`gidneyGadgets`, :51–624, ~570 lines). Both are `wellScoped` and both `instantiate` to call-free concrete circuits. The rendered output (build log, :856–857) shows the real 6-row / 8-row structure, not placeholders. |

### Three caveats on those PASSes that matter for how much weight to put on them

1. **The weld checks are `#eval`, not `#guard`.** `cmp` (GidneyWeld.lean:125) returns a `String`;
   a failure prints `****FAIL****` but **the build still succeeds**. Zero `#guard` in either file
   (grep). Today all 55 print PASS, so the evidence is real — but it is *not* enforced, and a
   regression would be green in CI. Converting `cmp`-style checks to `#guard` is a one-line-each fix
   and should be a condition of merging.
2. **`GidneyPrograms.lean` contains zero theorems** (the one grep hit at :574 is a comment). It is
   defs + `#eval`. Nothing there is proved; everything there is *computed*.
3. **The whole `Shor/Program/` layer is not in the default build target or CI.** `FormalRV.lean`
   does not import `FormalRV.Shor.Program.*`, and neither does `FormalRV/Shor.lean` (grep, 0 hits);
   `lakefile.toml` has `defaultTargets = ["FormalRV"]`, and `.github/workflows/lean_action_ci.yml`
   runs `lean-action`'s default `lake build`. So `astShorProgram_correct` is **not** CI-protected
   today. Independent of this reconciliation, that is worth fixing.

Positive counterweight: **`GidneyWeld` is by a distance the strongest evidence produced in this
whole effort.** 51 gate-for-gate identities against the repo's real objects — including
`windowedExpInPlaceQ` at 3704 gates (GE2021's complete modexp), `rowLoop1Contig`/`rowLoop2Contig`/
`rowLoop4Contig` (Gidney-2025's whole rows), `unloop2Contig` (which tests `Circ.reverse` against the
repo's own `Gate.reverse`), and `gidneyAdderMeasured`/`unaryQROMAt` (the shared core of both papers).
That is a genuinely different and stronger kind of evidence than the incumbent side has, and it is
the main reason the answer is "merge X in", not "ignore X".

---

## 1. Construct-by-construct diff

### 1.1 `GExpr`

| | GateLang | GateLangX |
|---|---|---|
| constructors | `var lit add sub mul div pow mod` (:28–37) | same **+ `idx (name) (i)`** (:73) — array-valued parameter `P[k]` |
| `eval` signature | `eval (env : List (String × Nat)) : GExpr → Nat` (:40) | `eval (aenv : ArrEnv) : GExpr → VarEnv → Nat` (:78) — **arity + argument order changed** |
| environments | one, `List (String × Nat)` | two: `VarEnv = List (String × Nat)` (:54), `ArrEnv = List (String × (Nat → Nat))` (:59) |
| `testBit` | *not here* — it is a `GPred` constructor | `GExpr.testBit c b := (c / 2^b) mod 2` (:93), a **function returning a `GExpr`** |
| `subst` | :250 | :345, plus an `idx` case |
| `freeVars`/`arrSyms` | absent | :503 / :511 — **new** |

**Semantic change to watch:** X's `.idx n i` evaluates to `0` when the array is unsupplied (:90).
That is the same silent-default class X elsewhere eliminates; it is mitigated by `wellScoped`
(:544) but not by the evaluator.

### 1.2 Predicates

`GateLang` has a `GPred` type (`testBit`, `isZero`, :68–73) with `eval` (:76), `pretty` (:81),
`subst` (:263). **X deletes the type entirely**: `Circ.ite (cond : GExpr)` branches on "nonzero"
(:136, :243). `isZero e` becomes `ite e skip body`; `testBit` becomes arithmetic; `lt a b` becomes
`sub b a` nonzero. Expressively this is a clean generalization.

### 1.3 `Circ` constructors

| Constructor | GateLang | GateLangX | Note |
|---|---|---|---|
| `skip` `X` `CX` `CCX` `seq` `ctrl` `embed` `call` | ✅ | ✅ | identical |
| `forRange` | ✅ (:115) | ✅ (:139) | identical; both `toGate`/`toGate?` fold **left** into the accumulate tree |
| **`forRangeH`** | ✅ (:118) — head-first `seq` tree | ❌ **deleted** | X's header (:46–47) admits the cost: "some repo terms can only be matched up to `seq` re-association" |
| **`forRangeDown`** | ✅ (:122) — descending, `n`-independent body | ❌ **deleted** | this is D9's fix, removed |
| **`mz`** | ✅ primitive (:96) | ❌ — **derived**: `mz q c := measure q c ⨾ cif c (X q)` (:157) | strictly more faithful |
| **`prim`** | ✅ (:99) | ❌ **deleted** ("no escape hatch", header :10–12) | |
| `ite` | on `GPred` (:110) | on `GExpr`-nonzero (:136) | see §1.2 |
| **`H`** | ❌ | ✅ (:124) | new |
| **`Rz q k`** | ❌ | ✅ (:126), phase `−π/2^k` | new |
| **`measure q c`** | ❌ | ✅ (:128) — measure **into a classical bit** | new; this is D4 |
| **`cif c body`** | ❌ | ✅ (:130) — classical feedback | new; this is D4 |
| count | 14 | 14 | coincidence, not correspondence |

Derived-gate layer, new in X: `Z` (:149), `CZ` (:151), `cphase` (:153), `cphaseC` (:155), `mz` (:157).

### 1.4 Semantics

| | GateLang | GateLangX |
|---|---|---|
| proof-facing | `Circ.applyNat env : Circ → (Nat→Bool) → (Nat→Bool)` (:134) | `Circ.denote aenv env : Circ → (Nat→Bool)×(Nat→Bool) → …` (:223) — **state is now a pair** (qubits, classical bits) |
| executable | ❌ — none | `St` (:175) + `Circ.runAt` over `Array Bool` (:191) + `runOn` (:217) — **O(gates)**; this is C9 |
| guarded entry | ❌ | `runOn?` (:478) returns `none` unless `basisDefined` |
| lowering to `Gate` | `Circ.toGate` (:171) — **total**; `mz`/`prim`/`call` ⟶ `.I`; **`ctrl` erased** | `Circ.toGate?` (:274) — **`Option`**; `none` on `H`/`Rz`/`measure`/`cif`/`call`; `ctrl` lifted by new `Gate.ctrlBy` (:262), which returns `none` on `CCX` rather than dropping the control. Plus `toGate!` (:302) |
| cost | ❌ | `Cost` (:308) + `Circ.cost` (:323) — t/cliff/rot/meas |
| reverse | ❌ | `Circ.reverse` (:439) with loop-index mirroring, guarded by `reverseOk` (:483) |
| shift | `Circ.shift` (:225) — **unused anywhere in the repo** (grep: 1 hit, its own definition) | ❌ deleted (correct: `embed` subsumes it) |

### 1.5 Gadget layer

| | GateLang | GateLangX |
|---|---|---|
| `GadgetDef` / `GadgetEnv` / `find` | :290 / :298 / :301 | :376 / :383 / :386 — identical |
| `substE` | :270 | :358 — identical modulo the constructor set |
| inlining | `expand1` (:305) + fuel-based `expand` (:320) | **`instantiate`** (:395): inlines calls, **evaluates `ite`**, **unrolls loops at concrete bounds**, and **resolves call arguments to literals before substituting** (:409) — the capture fix. **`expand` no longer exists in X.** |
| guards | `noCall` (:361) | `noCall` (:461), `basisDefined` (:469), `reverseOk` (:483), `ctrlFree` (:493), `wellScoped` (:544) |
| rendering | `render`/`pretty`/`renderG`/`prettyG`/`GadgetEnv.pretty` | same five, ported verbatim (X :551–605) |

**X is a fork of the GateLang file**, not an independent design: `prettyP`, `substE`, `gateShift`,
`GadgetDef`, `renderG`, `GadgetEnv.pretty` are byte-comparable. That is why merging is realistic.

---

## 2. X's defect list mapped onto D1–D9

**First, a correction to the framing.** GateLangX.lean's current header does **not** claim "six
defects" — it was rewritten and now reads "THE minimal parametric quantum-circuit language"
(GateLangX.lean:2). The defect list lives in `GIDNEY_PROGRAMS.md` Part C and has **twelve** items,
in two waves: C0–C6 found by *reading* (the original "six", plus C0), and C7–C11 found by *building*
(Part C, "Three further defects, found only by BUILDING it", :420 ff. — which actually contains five).

| X item | Where | Maps to | Verdict |
|---|---|---|---|
| **C0** `toGate` erases `ctrl` while `applyNat` honours it | GIDNEY_PROGRAMS.md:305 | **= D6** (LANGUAGE_FINDINGS.md:80–86, which names `ctrl` explicitly) | **SAME defect, renamed.** X's write-up is fairer than the D6 text (it quotes Equiv.lean:130–131's own disclaimer). Fix in X: `toGate?` + `Gate.ctrlBy`. **Genuine improvement.** |
| **C1** uninterpreted table symbols | :341 | **NEW** — D1–D9 has nothing on array/table parameters | **Genuinely new**, and correct: `Pf`/`Cf`/`Tfam` have no closed form. |
| **C2** bounded sums (`prefixW`) | :352 | **NEW** | Genuinely new. **But X does not implement C2** — it deletes `sumRange` and pushes the prefix sum into `ArrEnv` (header :43–45). See §5 for why that is a real trade-off. |
| **C3** comparison predicates (`lt`) | :361 | **overlaps D4** (parameter-only `ite`), but the *comparison* part is new | Mostly new; resolved in X by `ite`-on-nonzero + truncated `sub`. Note X has no `lt` operator either — it is `sub b a ≠ 0`. |
| **C4** phase gates; `prim` reads as zero cost | :372 | **= D5** (LANGUAGE_FINDINGS.md:69–78: "`prim` as identity is worse: a program whose QFT is the whole point denotes the identity") | **SAME defect**; X adds the *resource-manifest* corollary (a `prim` contributes exactly 0 to any count), which D5 did not state. Fix in X: delete `prim`, add `H`/`Rz`, add `Cost`. **Genuine improvement.** |
| **C5** measurement outcomes + feedforward | :389 | **= D4** (LANGUAGE_FINDINGS.md:61–67, verbatim: "classical bits, `mz : qubit → cbit`, and a value-level conditional") | **SAME defect.** Notable: C5's own recommendation was to **defer** it ("Do **not** do (b)"); the FINAL DESIGN section reverses that ("deferring classical feedback … was the wrong call") and implements it. X is right and C5-as-written was wrong. |
| **C6** structural `inverse` | :408 | **NEW** | Genuinely new, and validated by the `unloop2Contig` weld (`reverse (rowLoop2)` == the repo's own `Gate.reverse`, 320 and 784 gates). |
| **C7** `ite`-pruning during expansion | :422 | **sharpens D7** (fuel-based expand unverified) | Same area, **new failure mode**: recursive gadgets double per level. |
| **C8** symbolic depth ⇒ `instantiate`, not `expand` | :428 | **NEW** (deepens D7) | Genuinely new and architecturally important: it names the parametric/concrete boundary. |
| **C9** `applyNat` is `2^n` when evaluated | :436 | **NEW** | Genuinely new, and it is a defect **in `GateLang.lean` too** (identical `seq` shape at GateLang.lean:147). The doc says so honestly. Highest practical value. |
| **C10** silent defaults (unbound var → qubit 0; missing table → 0; `H` = identity; `reverse` no-op on `call`) | :444 | the *"silent wrongness"* frame **generalizes D5/D6**; the **scoping** item is NEW | The unbound-variable-reads-qubit-0 finding is new and sharp, given the plan's frozen-digest goal. |
| **C11** variable capture (`rowLoop1` binds `j`, callee also binds `j`) | :640 (weld section) | **= D3** (LANGUAGE_FINDINGS.md:52–57: "A **real capture bug already occurred** (the multiplier loop rebound `"j"` …)") | **SAME defect, second occurrence.** X's fix (resolve args to literals in `instantiate`, :409) is *different* from D3's recommended fix (de Bruijn). See §2.1. |
| minor: `⨾` right-assoc vs repo left-assoc | :464 | **= D2** (LANGUAGE_FINDINGS.md:31–44, "the loop's `seq`-association is part of the syntax") | **SAME defect** — and X's response (delete `forRangeH`) is the **opposite** of D2's. |

### 2.1 Which of D1–D9 does X still NOT address?

| | Finding | Status in X |
|---|---|---|
| D1 | `Circ.shift` vs `off` params | **Inherited-resolved.** D1 was already closed in GateLang by `embed`; X keeps `embed` and drops the (dead) `Circ.shift`. Fine. |
| **D2** | two loop `seq`-shapes are part of the syntax | **REGRESSED.** X deleted `forRangeH`. Its own header concedes the consequence. |
| **D3** | string-keyed binders cost every loop proof | **NOT addressed.** X still uses `List (String × Nat)` (:54). The capture fix is patched at `instantiate` only — `substE` (:358) is still naive, and X has no `expand`, so *parametric*-level substitution remains capture-unsafe (the doc says so: ":407, `expand`/`expandE` … remain hygiene-by-naming-convention"). D3's other half — that every loop lemma pays for `GExpr.eval ((v,val)::env) (var "…")` — is entirely untouched. |
| D4 | classical bits + feedforward | **ADDRESSED** (`measure`/`cif`). The single biggest win. |
| D5 | `prim`/`call` denote identity | **Mostly addressed**, two residual holes: `Circ.denote` (:248) is still silently identity on `call`, and (:233) on `H`, with **no guarded proof-facing entry point** — only the *executable* path has `runOn?`. And `Circ.cost` (:336) silently returns `{}` for an un-inlined `call`. |
| D6 | `toGate` drops constructs | **ADDRESSED** (`toGate?` + `Gate.ctrlBy`). |
| D7 | fuel-based expansion unverified | **NOT addressed.** `instantiate` still takes fuel and silently returns the unexpanded term at 0 (:397). `GidneyPrograms.fuel := 400` with no theorem; `noCall` is still an `#eval`-time per-program check. |
| D8 | no well-typedness / disjointness / footprints | **NOT addressed.** X adds `wellScoped` (variable *scope*), which is a different property. There is still no `dim`, no `CCX`-index-distinctness, no per-gadget footprint. (grep: no `wellTyped` in GateLangX.) |
| **D9** | descending chains need a descending loop form | **REGRESSED.** `forRangeDown` deleted. X reintroduces the exact `lo+hi-1-v` mirrored index D9 warns about — inside `Circ.reverse` (:455–456). It *executes* correctly (the `unloop2` weld passes); the cost is in *proofs*, which is precisely what D9 measured. |

Net: **X closes D4, D5, D6 and adds six genuinely new findings (C1, C2, C6, C8, C9, C10-scoping) — a
real advance. It leaves D3, D7, D8 open and actively regresses D2 and D9.**

---

## 3. The decision

### Why not (a) — X supersedes GateLang

The proven chain is:

```
Equiv.lean  (47 theorems, 12 `by decide` anchors, 878 lines)
   └── modMulMCP_toGate : Circ.toGate [] (cModMulMCP …) = BQAlgo.modmult_MCP_gate …   (Equiv.lean:791)
        └── SpecTransplant.astModMulFamily_eq   (SpecTransplant.lean:43)  -- `rw` + `rfl`
             └── astShorProgram_correct         (SpecTransplant.lean:57)  -- the Shor success bound
```

**It rests on both deleted constructors, directly.** `cAdder` (Equiv.lean:410–411) is literally

```lean
def cAdder (n q : Nat) : Circ :=
  .forRangeH "k" (.lit 0) (.lit n) (cMajBody q) ⨾ .forRangeDown "k" (.lit n) (cUmaBody q)
```

and `cAdder` is under `cAddModN` → `cModMulConst` → `cModMulInPlace` → `cModMulMCP`. Concretely,
adopting X unmodified requires:

1. **Re-establish 47 theorems in `Equiv.lean`.** Of these:
   - `toGate_forRange` (:140) survives — X's `toGate?` folds `forRange` into the same left-assoc
     accumulate tree, so it is `toGate_forRange` plus `Option` plumbing.
   - **`toGate_forRangeH` (:158) has no home.** `cuccaro_maj_chain` recurses head-first
     (`seq (cell q) (rec n (q+2))`); X's only loop builds the left-assoc tree. `Gate` equality is
     *term* equality, so re-association is **not provable** — `majChain_toGate` (:242) cannot be
     restated. It must degrade to the semantic `Represents` route (`majChain_represents`, :110),
     which Equiv already keeps only as a fallback and explicitly flags as the open difference
     (Equiv.lean:855–860).
   - **`toGate_forRangeDown` (:350) must be rebuilt** as an ascending loop with body index
     `n-1-k` — the D9 encoding, which needs a membership-aware fold congruence (`k < n`, because
     natural subtraction is wrong at `k ≥ n`). LANGUAGE_FINDINGS.md:126–130 already costed this.
     Downstream: `umaChainRev_toGate` (:392), `majChainInv_toGate` (:400), `adder_toGate` (:414).
2. **Re-do the 12 `by decide` faithfulness anchors** (Equiv.lean:811–845) — mechanical but they must
   move from `expand` to `instantiate`, which changes the RHS terms (loops get unrolled).
3. **Build a semantic transport that does not exist.** Once `modMulMCP_toGate` is no longer a `Gate`
   term equality, `astModMulFamily_eq` (SpecTransplant.lean:43–47 — a two-line `rw`+`rfl`) fails,
   because `f_modmult_circuit_verified_bits` is `Gate.toUCom (…term…)`. You would need
   `MultiplyCircuitProperty`/`ModMulImpl` transported along `uc_equiv`. That is *plausible* —
   `MultiplyCircuitProperty` is stated over `uc_eval c (basis_vector …)`
   (ShorStatesAndHeadlineStatements.lean:26–28), so associativity of `uc_eval ∘ useq` should carry
   it — but **no such transport lemma exists in the repo** (grep for `uc_equiv` + `MultiplyCircuit`/
   `ModMulImpl`: 0 hits; the only `uc_equiv` congruences found are in `Core/DensitySem.lean` and
   `Core/NDSem.lean` for density/ND semantics). That is net-new proof work on the critical path to
   the headline bound.
4. **Re-type the 5 semantic theorems** (`Represents` :41, `represents_skip/X/CX/CCX/seq` :49–63,
   `foldl_range_stride2` :74, `majChain_represents` :110) for `denote`'s pair-state.
5. And then **re-add `forRangeH` and `forRangeDown` anyway**, or permanently accept D2/D9.

That is weeks, on the one artifact in this layer that is currently kernel-clean and welded to the
Shor bound, to obtain a language you can get by merging instead.

### Why not (c) — keep both

- The two files are ~90% the same code (X is a fork; `prettyP`, `substE`, `gateShift`, `GadgetDef`,
  `renderG`, `GadgetEnv.pretty` are near-identical). Two copies of one design is pure drift risk.
- Every gadget written twice; every future defect fixed twice (C11 is already an instance of D3
  recurring — a *second* capture bug, found by a *second* team, in a *second* language).
- The stated goal (docs/reference/ARCHITECTURE.md §3 / the plan's Phase 1A `AlgorithmManifest`) is **one** frozen
  program family. Two languages ⇒ two manifests ⇒ the vanilla-Shor weld and the Gidney weld can
  never be composed into one audit object. That is the deliverable, so this option fails the goal by
  construction.
- There is no property that requires two languages. Every X feature is orthogonal-additive to
  `Circ`; nothing in X *conflicts* with `forRangeH`/`forRangeDown`/`GPred` — X simply chose
  minimality over them.

### (b) — merge X into GateLang. **RECOMMENDED.**

Take `Circ` (GateLang) as the proof substrate, and add X's features as a **strict superset**.
Result: 18 constructors instead of 14. X's "fourteen constructors, no escape hatch" aesthetic is
worth something, but not the 47 theorems.

---

## 4. The merge plan, item by item, with blast radius

Ordered by value-per-risk. Items 1–5 are pure additions with **zero** effect on existing proofs.

| # | Change | Source | Blast radius on existing proofs | Est. |
|---|---|---|---|---|
| **1** | **`St` + `runAt`/`runOn` executable semantics** | X :175–221 | **ZERO** (new defs). Nothing in the repo can execute a circuit at scale today — GidneyWeld's fuzzing is the only numerical exercise these objects have ever had. | 0.5 d |
| **2** | **`wellScoped` + `freeVars`/`arrSyms`** | X :503–546 | **ZERO**. Add `#guard shorProgram.wellScoped [...] []` in ShorFull. Directly serves the Phase-1A digest (a hashed typo is worse than no hash). | 0.25 d |
| **3** | **`Cost` + `Circ.cost`** | X :308–339 | **ZERO**. Add a `noCall` guard on `cost` (X's :336 silently returns `{}` on a call). | 0.25 d |
| **4** | **`Circ.reverse` + `reverseOk`** | X :439–456, :483 | **ZERO**, but must gain `forRangeH`/`forRangeDown` cases (`forRangeDown` reverses to `forRange` — cleaner in the merged language than in X). Validated by the `unloop2Contig` weld. | 0.5 d |
| **5** | **`instantiate` (kept alongside `expand`)** | X :395–431 | **ZERO** if added, not substituted. Carries the C11 capture fix, the C7 `ite`-pruning and the C8 symbolic-depth boundary. Keep `expand` only for the 12 proven ctrl-free anchors and mark it "not for nested loops". Optionally re-do those 12 `decide`s against `instantiate` (mechanical). | 0.5 d |
| **6** | **`H`, `Rz`, `measure`, `cif` constructors; `mz` becomes derived** | X :124–130, :157 | **8 functions gain 4 match arms** (`applyNat`, `toGate`, `render`, `shift`, `substE`, `expand1`, `renderG`, `noCall`). **No `Equiv` proof matches exhaustively on `Circ`**, so the 47 theorems are untouched; the 12 `decide`s still elaborate. `applyNat` must take the pair state — do it as `Circ.denote` on `(Nat→Bool)×(Nat→Bool)` plus `Circ.applyNat c f := (denote (f, fun _ => false)).1` so the 5 existing semantic statements survive verbatim on `cif`-free programs. Keeping `mz` as a *derived* def preserves the existing `.mz` uses. | 1 d |
| **7** | **`GExpr.idx` + `ArrEnv`** | X :73, :59 | **Small and precise.** `GExpr.eval` gains an `aenv` argument. In `Equiv.lean` there are 20 `GExpr.eval` mentions, but **15 are inside `simp`/`simp only` argument lists** (unaffected by arity) — only **5 are explicit applications**: Equiv.lean **:452, :479, :521, :549, :713** (all of the form `(GExpr.var "b").eval (("b", 0+k) :: env)`). Plus `noVar` (:278) needs an `idx` case and `noVar_gComplement` (:578) re-checking. Mitigation if even that is unwanted: default `aenv := []`. | 0.5 d |
| **8** | **`toGate?` + `Gate.ctrlBy`, added alongside `toGate`** | X :262–303 | **ZERO if added, not substituted.** Substituting breaks all 186 `toGate` mentions in Equiv. Instead prove once: `c.ctrlFree → c.noCall → c.basisDefined → Circ.toGate? aenv env c = some (Circ.toGate env c)` (one induction), then state all *new* theorems on `toGate?`. **Also add `#guard cModMulMCP … |>.ctrlFree` and deprecate `toGate` for anything containing `ctrl`** — this closes C0/D6 for real, since `shorProgram` (ShorFull.lean:33) *does* contain `ctrl` and `Circ.toGate [] shorProgram` therefore denotes an *uncontrolled* modmult today. | 0.5 d |
| **9** | **Delete `prim`; replace ShorFull's three `prim`s with real gadgets** | X's `npar_H`/`scIQFT`/`measure_phase` gadgets, GidneyPrograms.lean:51 ff. | **Small**: `prim` has **0 mentions in Equiv and 0 in SpecTransplant**; only ShorFull.lean (3, at :31/:39/:40) and AuditManifest.lean (3). It **does** change the frozen program's digest — which is exactly why to do it *before* Phase 1A freezes the manifest (the plan's own "widening now is zero-migration-cost" argument, Part I risk table). | 0.5 d |

### Two X changes to **reject**

| Rejected | Why |
|---|---|
| **Deleting `forRangeH` / `forRangeDown`** | D2 and D9 are findings, not accidents: the `seq` *tree* is part of circuit identity when the target is a `Gate` **term**. `cuccaro_maj_chain` is head-first and `Gate` equality is term equality, so `forRangeH` is not recoverable by any lemma. `forRangeDown` avoids the natural-subtraction/`k<n` trap that costs a third fold-congruence rule. X's own weld had to reintroduce the mirrored index inside `reverse` anyway. **Keep both.** |
| **Replacing `GPred` with `ite`-on-`GExpr`-nonzero** | Cost/benefit is bad. `GPred.testBit c n` unfolds to `Nat.testBit`, which is *exactly* what the repo's target term uses (`cond (c.testBit k) (Gate.X …) Gate.I`, Equiv.lean:210 / :228). Rewriting it as `(c / 2^b) mod 2` would require a `Nat.testBit` bridge in **every** constant-read proof. Migrating also touches the 12 `GPred` sites in Equiv including `toGate_ite` (:264) and both `prepConst_toGate`/`prepMasked_toGate` (:207/:225). **Instead: keep `GPred` and add `GPred.nonzero (e : GExpr)`** (and `GPred.lt` if wanted). Then X's `ite p a b` ports mechanically to `ite (.nonzero p) a b` — this is the only adaptation `GidneyPrograms.lean`'s 15 `ite` sites need. |

### Porting `GidneyPrograms.lean` / `GidneyWeld.lean` onto the merged language

The merged language is a **superset of X**, so nothing is lost. The port is:
namespace rename; `ite p` → `ite (.nonzero p)` (15 sites); `denote`/`toGate?`/`instantiate`/`cost`/
`reverse`/`wellScoped`/`runAt` all carry over unchanged. Both files' usage profile is entirely inside
the merge list (`idx` 14, `Rz` 12, `measure` 36, `cif` 9, `reverse` 10, `instantiate` 7, `cost` 12,
`wellScoped` 6, `runOn/runAt` 7, `H` 0). Estimated 0.5 d, plus converting the 55 `#eval` checks to
`#guard` so the weld actually gates the build.

**Total: ~4.5 days, with the incumbent chain untouched at every step.**

### Two things to do regardless of the merge

1. **Convert `cmp`/`chk` `#eval`s to `#guard`** in GidneyWeld/GidneyPrograms. 55 passing checks that
   cannot fail a build are documentation, not verification.
2. **Get `Shor/Program/` into the build target.** Not reachable from `FormalRV.lean`; CI runs the
   default target; so `astShorProgram_correct` is unprotected. Note `GidneyWeld` costs **3687 jobs**
   (18 audit imports) — put it in a separate CI level, not the fast one.

---

## 5. Two honest reservations about X's design that survive the merge

1. **X's answer to C2 moves qubit indices out of the frozen term.** GE2021's every register base is
   `prefixW w j = ∑_{k<j} w k`. X supplies it as an `ArrEnv` entry (a `Nat → Nat` Lean function),
   not as syntax. So for GE2021 the frozen/hashed AST **does not determine the circuit** — an
   `ArrEnv` does, and an `ArrEnv` is an arbitrary Lean function that no digest can capture. For the
   plan's `AlgorithmManifest` (Part B1) that is a genuine weakening. `sumRange` (which X deleted)
   would have kept the layout inside the term. **Flagging, not blocking** — but decide it explicitly
   before Phase 1A freezes anything, because it is the difference between "the manifest pins the
   circuit" and "the manifest pins the circuit *given* an unhashed table".
2. **`Circ.denote` has no guarded entry point.** X guards the *executable* path (`runOn?` +
   `basisDefined`) but leaves the *proof-facing* `denote` total and silently identity on `call`
   (:248) and `H` (:233). Since proofs use `denote`, the D5 trap is still live exactly where it can
   do damage. The merge should give `denote` an `Option`-valued or `basisDefined`-hypothesised
   wrapper.

---

## 6. One-paragraph answer

Merge, don't supersede. `GateLangX` is the better language on nine of twelve axes and its
`GidneyWeld` — 51 gate-for-gate identities against the repo's real GE2021 and Gidney-2025 objects,
up to `windowedExpInPlaceQ` at 3704 gates — is the strongest evidence this whole program layer has
produced. But it deleted `forRangeH` and `forRangeDown`, which are not decoration: they encode the
two `seq`-tree idioms the repo actually recurses with, and the entire 47-theorem `Equiv.lean` chain
to `astShorProgram_correct` is built on them (`cAdder` is literally one of each). Adopting X
unmodified means re-proving 47 theorems, losing the head-first syntactic match permanently
(`Gate` equality is term equality — re-association is unprovable), and building a `uc_equiv`
transport for `ModMulImpl` that the repo does not have. Adopting X's *features* into `Circ` — the
executable `runAt`, `wellScoped`, `Cost`, `reverse`, `instantiate`, `H`/`Rz`/`measure`/`cif`,
`GExpr.idx`, `toGate?`+`Gate.ctrlBy`, and deleting `prim` — is ~4.5 days of additive, mechanically
checkable work that touches five explicit `GExpr.eval` call sites and no proof term. Do that, keep
`GPred` (adding `.nonzero`) and both extra loop forms, port `GidneyPrograms`/`GidneyWeld` onto the
merged language, and convert their 55 `#eval` checks to `#guard`. Then there is one language, one
manifest, and the vanilla-Shor weld and the two Gidney welds live in the same object — which is the
stated goal.
