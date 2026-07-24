# Language design findings — from proving AST ≡ repo `Gate` syntactically

Written while proving `Circ.toGate (AST gadget) = <repo Gate term>`. Each finding is a **defect or
incompleteness in the current `Circ` design**, with the evidence that exposed it and the fix to make
before the Gidney gadgets multiply the surface. This is the input to the consolidation step.

---

## D1. `Circ.shift` vs `off` parameters — the one real gap to `modMulMCP` *(severity: HIGH)*

The repo wraps the multiplier as `modmult_inplace_shifted = Gate.shift bits (modmult_inplace_candidate …)`,
i.e. **embedding is an operation on the built term**. The AST instead threads an `off` parameter into
every gadget (`modMulConst(off,…)`, `swapAccMult(off,…)`, …) so indices read `off+2+2·bits+1+w`.

Both denote the same circuit, but they are **not the same term**, so the final
`modMulMCP = modmult_MCP_gate` step does not close by composition. Reconciling needs either
shift-equivariance lemmas for ~12 repo gadgets, or the one-line-per-gadget alternative:

```lean
theorem toGate_shift : Circ.toGate env (Circ.shift off c) = Gate.shift off (Circ.toGate env c)
```
(one induction on `Circ`), **and** the AST using `Circ.shift` where the repo uses `Gate.shift`.

**Blocker:** `Circ.shift` is currently *identity on `call`* (a call's args are parameters, not qubit
indices, so it cannot push through). So `shift` and the gadget layer do not compose today.

**Fix:** drop `off` parameters; give `GadgetDef` an explicit *register-base* notion so `shift` can push
through a call by rebasing it, or require `expand` before `shift` and state the gadget theorems at
base 0. **This is the single most important design decision to settle before scaling.**

## D2. One loop constructor was not enough — and the fix was found empirically *(severity: HIGH, fixed)*

`forRange` alone could not match the repo, because the repo builds chains with **two different
idioms**:

| idiom | repo example | `Gate` tree |
|---|---|---|
| accumulate | `aux 0 = I`, `aux (k+1) = seq (aux k) (cell k)` | `((I ; c₀) ; c₁) ; …` |
| head-first | `chain 0 q = I`, `chain (n+1) q = seq (cell q) (chain n (q+2))` | `c₀ ; (c₁ ; (… ; I))` |

`cuccaro_maj_chain` is the **only** head-first gadget; everything else accumulates (including
`uma_chain_reverse`/`maj_chain_inv`, which *look* different but unroll to the accumulate tree once the
body index descends). Added `forRangeH` — identical in action, differing only in the term `toGate`
builds. **Lesson: the loop's `seq`-association is part of the syntax, not a rendering detail.**

## D3. String-keyed binders make every loop proof cost extra *(severity: MEDIUM)*

Every loop lemma must reason about `GExpr.eval ((v, val) :: env) (var "…")` and about binders not
shadowing parameters. Two concrete costs already paid:

* `GExpr.eval env (lit 0)` does not normalize to `0` on its own — `simp only [GExpr.eval]` had to be
  added to the loop rule or the rewrite failed;
* capture-avoidance is a *convention* (gadget bodies bind only `k,b,w,s,r`; callers bind `j`) enforced
  by a comment, not by types. A **real capture bug already occurred** (the multiplier loop rebound
  `"j"`, shadowing the phase-qubit `"j"` in `a^(2^(m-1-j))`) and was caught only by reading the
  rendered output.

**Fix:** de Bruijn indices or `Fin`-indexed binders for loop variables (keep strings only for
*display*). This removes a whole error class and shortens every loop proof.

## D4. `ite` is on parameters only — no value-dependent control *(severity: MEDIUM, by design; verify for Gidney)*

`Circ.ite` branches on `GPred` (`testBit`, `isZero`) — **compile-time** predicates over parameters,
which is exactly right for `cond (c.testBit n)` / `if c = 0`. But Gidney's measured circuits do
*feed-forward on measurement outcomes*. `mz` currently measures-and-resets and returns no classical
bit, so a measurement-conditioned operation **cannot be expressed today**. Needed before the
Gidney/semi-classical programs: classical bits, `mz : qubit → cbit`, and a value-level conditional.

## D5. `applyNat` gives `prim`/`call` the wrong denotation *(severity: MEDIUM)*

`prim` (e.g. `QFTinv`) and `call` both act as **identity** in `applyNat`. For `call` that is merely
provisional (semantics = `applyNat ∘ expand`), but it means `applyNat` is *silently wrong* on an
unexpanded program rather than failing. `prim` as identity is worse: a program whose QFT is the whole
point denotes the identity at this layer. Neither is unsound *as used* (the arithmetic proofs never
see them), but both are traps.

**Fix:** make `applyNat` total only on the primitive-free fragment (return `Option`, or index the type
by a "no prim/call" predicate), so a mis-use is a type error rather than a wrong answer.

## D6. `toGate` silently drops constructs *(severity: MEDIUM)*

`toGate` maps `mz`, `prim`, `call` and even `ctrl` to something lossy (`.I`, or the body ignoring the
control). `ctrl` is *sound to ignore only because* the repo applies control at the `BaseUCom` level,
above `Gate` — a fact true for vanilla Shor that **will not hold for Gidney**, where controlled blocks
appear inside the arithmetic. Same fix as D5: restrict the domain rather than silently lose
information.

## D7. Fuel-based `expand` is unverified *(severity: LOW)*

`Circ.expand` takes a fuel (16) with no theorem that it suffices; the `noCall` guard checks it for
*this* program only, at build time. A recursive gadget would silently under-expand.

**Fix:** either forbid recursion structurally (a `GadgetEnv` in dependency order + expansion by
well-founded recursion on the index), or keep fuel and prove `noCall (expand genv fuel p)` for the
library once.

## D8. No well-typedness / disjointness discipline *(severity: MEDIUM)*

Nothing in `Circ` says how many qubits a program uses, that a `CCX`'s three indices are distinct, or
that a gadget's scratch does not collide with its caller's. The repo carries this as
`Gate.WellTyped dim` and per-gadget layout side-conditions. Without it, a layout mistake in a gadget
is invisible until a proof fails deep downstream.

**Fix:** a `Circ.wellTyped (dim) : Prop` mirroring `Gate.WellTyped`, plus a declared footprint per
`GadgetDef` (its qubit range), checked on `expand`.


## D9. Descending chains are encoded with an `n`-dependent body index *(severity: HIGH; found while proving)*

The AST writes the two descending chains as an **ascending** loop with a reversed index:

```
gadget umaChainRev(n, q)
  for k in 0 ..< n do
    UMA(a=q+2·(n-1-k), …)          -- body mentions n
```

whereas the repo keeps the body trivial and moves the base instead:

```lean
cuccaro_uma_chain_reverse (n+1) q = seq (cuccaro_uma_chain_reverse n (q+2)) (UMA q (q+1) (q+2))
```

Two concrete costs:

1. **The body depends on `n`**, so induction on `n` changes the body — neither proven loop rule
   (`toGate_forRange`, `toGate_forRangeH`) applies, and a *third* rule is needed.
2. That third rule cannot be proven by a plain `funext` rewrite: re-basing needs `k < n`, because
   **natural subtraction makes `n-1-k` wrong at `k ≥ n`**, so it requires a membership-aware fold
   congruence. This is the same natural-subtraction trap noted in D3.

**Fix (removes the whole problem instead of working around it):** add a *descending* loop form

```
| forRangeDown (loopVar) (hi) (body)      -- k = hi-1, hi-2, …, 0
```

Then `umaChainRev` and `majChainInv` are written with the **`n`-independent** body `UMA(a=q+2·k, …)`,
`toGate` folds over the reversed range, and the existing accumulate rule applies after a reindex —
no third rule, no subtraction, no membership side-condition.

**Design principle:** *iterate in the direction the circuit is built.* Encoding a descending chain as
an ascending loop with a reversed index moves the direction into arithmetic, where it becomes an
`n`-dependent body and a natural-subtraction hazard. Three loop forms (`forRange`, `forRangeH`,
`forRangeDown`) — ascending-accumulate, ascending-head-first, descending — cover every chain idiom in
this repo with trivial bodies.

---

## What the proofs established (evidence base)

| Result | Status |
|---|---|
| `toGate_forRange` — accumulate loops match any repo accumulate recursion | ✅ proven, reusable |
| `prepConst_toGate = cuccaro_prepareConstRead` | ✅ syntactic, parametric |
| `prepMasked_toGate = sqir_prepareMaskedConstRead` | ✅ syntactic, parametric |
| `foldl_range_stride2`, `majChain_represents` | ✅ semantic fallback |
| `toGate_forRangeH` — head-first loops match the stride-2 chain recursion | ✅ proven, reusable |
| `majChain_toGate = cuccaro_maj_chain` | ✅ syntactic, parametric |
| descending chains (`umaChainRev`, `majChainInv`) | blocked on **D9** (needs `forRangeDown`) |
| pure-`seq` gadgets (`adder`, `addConst`, `condAdd/Sub`, `compare*`, `cAddModN`, `qubitSwap`, `modMulInPlace`) | expected to follow by `rw`; not yet done |
| `modMulMCP = modmult_MCP_gate` | D1 resolved; now blocked only on D9 + the seq compositions |

## Recommended consolidation order

0. ~~**D1** (shift vs `off`)~~ — **DONE**: `Circ.embed` (= `Gate.shift`); five gadgets lost a parameter.
1. **D9** (`forRangeDown`) — the last loop shape; removes a whole rule and the subtraction hazard.
2. **D3** (binders) — do it before the Gidney gadgets triple the number of loop proofs.
3. **D5/D6** (restrict `applyNat`/`toGate` domains) — cheap, removes silent-wrongness traps.
4. **D4** (classical bits + feed-forward) — required *before* any Gidney measured program.
5. **D8** (well-typedness/footprints), then **D7** (expansion).
