# THE LANGUAGE — one syntax, one semantic path

**Status, 2026-08-17: IMPLEMENTED.** This document used to be a design proposal with an
"nothing here is implemented yet" banner. It is now a description of what
`FormalRV/QParamSpec/Parser.lean` accepts, `FormalRV/QParamSpec/Show.lean` prints, and
`FormalRV/QParamSpec/ParserCheck.lean` gates. Where the two disagree, **the parser wins** and the
disagreement is a defect to report, not to resolve by reading harder.

Owner directives this design answers:
1. **Core as small as possible.** One `for`, one compile-time `if`, one runtime `when`.
2. **Qubit mapping is a separately defined function**, called at the use site.
3. **Gadget size and classical-register size are DECLARED**, and the declaration is checked.
4. **One syntax definition, one semantic path.** No surface AST, no second grammar.

---

## 0. THE WHOLE PIPELINE, IN ONE PICTURE

```
Exercise/programs/<P>.prog                       ← THE PROGRAM.  There is no Lean definition.
      │
      │  FormalRV/QParamSpec/Parser.lean   —  the ONE grammar
      ▼
   Circ  +  GadgetEnv  +  declarations                (FormalRV/Shor/Program/GateLang.lean)
      │
      │  Circ.instantiate / Circ.pevalAt
      ▼
   Circ (ground)
      │                                    ╲
      │  Circ.toBaseCom                     ╲  Circ.costSym / Layering.opSupports
      ▼                                      ▼
   BaseCom ──c_eval──▶ density semantics    CostExpr  (the RESOURCE path)
```

There is **no elaboration step between the text and `Circ`**, and there is no second AST.
`FormalRV/QParamSpec/Programs.lean` declares each program with

```
prog_def dj from "programs/DJ.prog"
```

which reads the file, parses it, runs the declaration checks, and **declares the constant to be
that parse**. `scripts/checks/check_prog_sole_source.py` (a CI step) refuses a hand-written Lean term
creeping back in — that cannot be a Lean theorem, because "no Lean definition of `dj` exists" is a
statement about the source text.

---

## 1. THE GRAMMAR

### 1.1 Header

```
params  n, a, rec              -- value and wire parameters
arrays  T                      -- array parameters (the QROM table); optional
qubits  rec + n                -- the program's declared width          (REQUIRED)
records 1                      -- the program's declared classical width (default 0)

map shift(b)(i) = b + i        -- a named wire map, generator form
map pair(x, y)  = [x, y]       -- a named wire map, table form
```

### 1.2 Gadgets

```
gadget andChain[q: anc + n - 2, c: 0](n, anc):
  CCX(0, 1, anc)
  for 1 <= j < n-2:
    CCX(j+1, anc+j-1, anc+j)
```

`q:` is the declared width, `c:` the declared classical width (defaults to `0`). Both are
**checker input**: `GadgetDef` has no width fields, and adding them is a frozen-tree change.
Declaring costs nothing at the term level and buys the refusals of §2.

### 1.3 Statements

| leaf | means |
|---|---|
| `X(q)` · `H(q)` · `Z(q)` | `Circ.X` · `Circ.H` · `Circ.Rz q 0` |
| `Rz(q, k)` | `Circ.Rz q k` — phase `exp(−iπ/2^k)` on `\|1⟩`; `k` is the DEPTH |
| `CX(a,b)` · `CCX(a,b,c)` | the two-and three-wire constructors |
| `CZ(a,b)` | `ctrl a (Rz b 0)` — spelled as one line, not two |
| `measure q` | `Circ.measure q q` — ★ there is no second index to write, see §3 |
| `g(a₁,…) @ m(e₁,…)` | `Circ.call "g" [a₁,…] m` — ★ **the placement is MANDATORY**, see §4 |

| block | means |
|---|---|
| `for lo <= v < hi:` | `Circ.forRange v lo hi` — **both bounds always explicit** |
| `for lo < v < hi:` | sugar for `(lo+1) <= v < hi`, desugared at parse |
| `for hi > v >= 0:` | `Circ.forRangeDown v hi` — ⚠ legacy, §5 |
| `for lo <= v < hi headfirst:` | `Circ.forRangeH` — ⚠ legacy, §5 |
| `ctrl q:` | `Circ.ctrl` — quantum control |
| `when q:` | `Circ.cif` — **runtime**, branches on a measurement OUTCOME |
| `if p:` … `else:` | `Circ.ite` — **compile-time**, branches on a PARAMETER |
| `if not p:` | the same, branches swapped; `unless` is gone as a keyword |
| `inv:` | `Circ.inv` — run the block backwards |
| `@ m(e₁,…):` | a PLACED BLOCK (`Circ.embed`). Only a shift map is expressible (§4) |

Predicates: `bit i of e`, `e = 0`, `e != 0`, and `not p`.

★ **`when` and `if` no longer share a keyword.** Both used to print as `if …:` (`if c[q]:` against
`if n-2 ≠ 0:`), which is a readability trap: one is a quantum-classical branch that exists in the
circuit, the other vanishes at elaboration. And note what `when` really does — it lowers *through*
a measurement. `when` on a wire that has not been measured does not peek at it; it measures it and
collapses it.

---

## 2. THE DECLARATIONS ARE CHECKED

`FormalRV.QParamSpec.Parser.checkFile` is what makes §1.1–1.2 more than decoration. It runs on every
`prog_def` / `prog_env`, so a violation is a **red build**, not a report.

| declaration | refusal | non-vacuity |
|---|---|---|
| `c: K` | a body with more than `K` measurement SITES | fires on any gadget whose release grows |
| `q: W` | a wire provably outside `[0,W)` — **decided** when both are closed, **returned as an obligation** when either is symbolic | MeasAdder's two closed-width gadgets give **20 decided** bounds; the rest are 227 honest residuals across the five files |
| call name | a call to a gadget the file does not define | — |
| call arity | an argument count that disagrees with the callee's `params` | — |
| `@ m(…)` | an undefined map name, or the wrong number of map arguments | — |

An obligation is returned as DATA carrying the `Prop` it stands for (`WireObligation.holds`), so a
later lane can discharge it. Silently assuming it would reintroduce exactly the defect the
declaration exists to catch.

⚠ **HONESTY ABOUT WHAT `q:` BUYS.** Widths and maps *localise* the index-range obligation — it
becomes a relation between two parameters of the same gadget rather than a global
`base + n ≤ dim` — but they do **not discharge** it, because loop bounds are symbolic:

```
gadget f[q: w](n):
  for 0 <= i < n:   X(i)        -- mentions wire `i`; `i < n`; NOTHING ties `n` to `w`
```

⚠ **AND MAP INJECTIVITY IS NOT THE DISJOINTNESS CONDITION.** Aliasing happens *inside* a body,
before any map is applied: `gadget bad[q: 1](): ctrl 0: X(0)` aliases at local wire 0, and every
map is injective on `[0,1)`. Intra-body distinctness is a separate obligation that
`FormalRV/QParamSpec/Core/Disjoint.lean` decides (sound **and** complete for the intra-cell test).

---

## 3. ★★ `measure q` — THE RECORD INDEX IS NOT WRITABLE

`Circ.classicalOK` is `| .measure q c => q == c`, and `cif c` lowers to `Com.meas c` — it
**re-measures wire `c`**. A record at a genuinely different address would condition the reset on an
unrelated wire. The old grammar let you write `measure(2) → c[7]`, i.e. it let you write the defect
down; eight shipped guards accepted it.

The new grammar has nowhere to put the second index. `measure q` emits `Circ.measure q q` and
`when q:` emits `Circ.cif q`.

⇒ **the invariant is true by construction, not by a check.** `FormalRV/QParamSpec/ParserCheck.lean` pins it
for all five files so the construction cannot be quietly widened.

⚠ **AND THERE IS ONE INDEX SPACE, NOT TWO.** An earlier draft of this document proposed a private
slot namespace `s[0] … s[c-1]` disjoint from the wires. That is unimplementable for the reason
above. `records K` / `c: K` therefore declare the number of measurement SITES in the text (loops
count once), which is a real, enforced budget — not a namespace. Splitting the *footprint* into a
qubit column and a record column is a different question and needs no language change:
`Circ.qubitWires` / `qubitFootprint` and `Circ.measSlots` already answer it.

---

## 4. WIRE MAPS — ★ MANDATORY ON EVERY CALL

A map takes parameters, then the local index, and returns a wire of the CALLING unit. The binder is
renamed to `GateLang.idxVar` (`#i`) at parse; `#` opens a comment in this grammar, so the local
index is unforgeable in source.

★★★ **A GADGET CALL WITHOUT A PLACEMENT IS A PARSE ERROR.** A bare `djOracle(n, a)` does not answer
the one question a call raises — *which of the caller's wires do the callee's wires land on?* — and
the old grammar answered it silently with the identity, at all 178 sites. There is no default:

```
djOracle(n, a) @ id()          -- the callee's wires land where they lie: SAID, not assumed
modMulInPlace(bits, N, a, ainv) @ shift(bits)
```

⚠ **AND `@ id()` COSTS NOTHING AT THE TERM LEVEL.** `map id()(i) = i` elaborates to
`.gen (.var idxVar)`, which **is** `MapExpr.idM`; and the resolved map body is run through
`FormalRV.QParamSpec.Core.normE` (ℕ-sound, `normE_eval`), so `@ shift(0)` folds to the same term. Mandatory
placement therefore changed no circuit — which is why it could be turned on for all five programs
at once.

```
map shift(b)(i)      = b + i           -- contiguous placement
map pair(x, y)       = [x, y]          -- table form, no binder
map interleave(k)(i) = 3*i + k         -- the MeasAdder layout
```

`@ m(…)` on a **call** becomes `Circ.call`'s mandatory `place : MapExpr` field. `@ shift(e):` on a
**block** becomes `Circ.embed e` — and only a shift is accepted there, because
`FormalRV/QParam/EmbedIsAMap.lean` proves `embed` **is** the shift map (`MapTranslatesBy`) and
nothing more. A table or permutation map on a block is REFUSED rather than silently approximated.

⚠ **THE TRANSPORT THEOREM EXISTS FOR TRANSLATIONS ONLY.**
`FormalRV/QParamSpec/Placement.lean`'s `shift_placed_lowers_at_shifted_offset` rests on
`EmbedIsAMap.place_toBaseCom`, whose class is `MapTranslatesBy`. For a `pair` / `table` /
permutation map there is **no `toBaseCom` theorem yet** — and those are exactly the maps the
placement field was introduced for. Also unproved: `place` commuting with `elabAt`, i.e. that a
placed *call* (not a placed *body*) composes directly with a gadget contract.

### ⚠⚠ THE LEDGER — carrying a map and being PLACED by one are different things

`ParserCheck` pins three numbers per file, because "every call has a placement" must not be read as
"every call is placed by its map":

| file | calls placed BY a map | blocks placed by a map | calls at `@ id()` |
|---|---:|---:|---:|
| DJ · Grover · MeasAdder · Lookup | 0 · 0 · 0 · 0 | 0 | 1 · 5 · 11 · 4 |
| Shor | 0 | **2** | 36 |

**57 of 57 call sites are still at the identity.** The placement is real — it is `Circ.call`'s
mandatory field and it is now written at every site — but the *wiring* is still smuggled through
wire-valued PARAMETERS (`andChain(n, anc)`, `qftInv(n, base)`, `cAddModN(…, ctrl, flag)`). That is
why `FormalRV/QParamSpec/GroverIterate.lean` and `GroverMcz.lean` thread **68** hand-rolled
`hsep`/`hdim`/`hfit`/`hanc` side conditions between them, and why `MeasAdder.prog`'s cell gadgets
declare widths like `3·i+5` rather than a band `[0,w)`. The ugly widths are evidence for the
design, not against it.

**What it would take to move a call from the right column to the left**, and why it is not a parser
change: the callee's body must be rewritten to LOCAL wires (`andChain` writing `CCX(0,1,n)` instead
of `CCX(0,1,anc)`), which changes the `Circ` term. 34 of the 42 gadget bodies live in
`FormalRV/Shor/Program/{GidneyPrograms,Gadgets}.lean` — FROZEN, shared with the Shor/GE2021/Gidney
columns — and the other 8 (`FormalRV/QParamSpec/Oracles.lean`) are named in the call arguments of
`Programs.grover` / `Programs.shor`, so moving them changes those terms and re-opens the spec
column. Add §6.3: for the two-band case (`andChain`'s inputs *and* ancillas) a ports-exactly `rfl`
provably **cannot** survive. This is the plan's Phase 6, gated on measuring the drop in the 68.

---

## 5. ⚠ THE TWO LEGACY SPELLINGS, AND WHY THEY ARE NOT AN EXERCISE-SIDE CHOICE

`headfirst` (`Circ.forRangeH`) and `for hi > v >= 0` (`Circ.forRangeDown`) still have productions.
**Only `Shor.prog` names them, at three sites**, and both live in
`FormalRV/Shor/Program/Gadgets.lean`, which is FROZEN and shared with the Shor / GE2021 / Gidney
columns. `majChain`'s own docstring says the head-first association is what *"matches
`cuccaro_maj_chain`'s seq association"*.

`Circ.embed` survives at two further Shor sites for the same reason.

Removing them is `DEMOLITION.md` M1/M2/M3 — a frozen-tree migration needing
`toBaseCom_forRangeH_c_equiv_forRange` (whose ingredient `c_useq_assoc` already exists at
`FormalRV/Core/DensitySem.lean:70`), a `CostExpr.sumDown` collapse, and `pushEmbed_toBaseCom`. Not
a parser change.

`FormalRV/QParamSpec/ParserCheck.lean` pins the exact census — **0/0/0/0 for DJ, Grover, MeasAdder and
Lookup**, and `{embed := 2, forRangeH := 1, forRangeDown := 2}` for Shor — so a legacy construct
creeping into any other file, or a new one appearing in Shor, turns the build red.
`Circ.prim` is **zero everywhere and has no production at all**.

---

## 6. WHAT THE PROTOTYPES REFUTED

Everything below was a design belief, tested by building it, and found false. Recorded because a
design doc that only lists what worked is a sales brochure. ⚠ The prototypes themselves
(`FormalRV/QParamSpec/Core/{Syntax,Elab,Smoke,Programs2,Programs3,WF,WFDemo,Typed,Linear}.lean` — a second
surface AST plus two further syntax experiments) are **DELETED**: their mechanisms are superseded
by §1–§4, and a finding belongs in a document, not in nine modules of scaffolding.

### 6.1 Dependent widths (`Fin`) are **harmful**, not merely insufficient

`Fin`'s `OfNat` instance **wraps**, so `(3 : Fin 2) = 1` by `rfl` and `cx 3 1 : TCirc 2` **is**
`CX 1 1`. The out-of-range index is not rejected; it silently becomes an in-range one, and in doing
so *manufactures* the aliasing defect the type discipline was introduced to prevent. `Fin` does not
eliminate range errors — it launders them into aliasing, where they are harder to see. **Rejected.**

### 6.2 Linearity kills aliasing completely — and does **not** give cleanliness

Treating a qubit as a linear resource works exhaustively: `ctrl q (X q)` has **no typing derivation
at any nesting depth**. That is a complete solution to §2's intra-body gap. But the second half of
the claim is **refuted**: measurement-based uncomputation releases an ancilla by *measuring* it, and
correctness rests on a conditional phase fixup that no linear type can observe — a linear system
happily accepts the version with the fixup deleted. Cleanliness is irreducibly a proof obligation,
which is why the spec norm gives `A` its own category.

**Net:** aliasing → solvable at the type level. Range → **not** by `Fin`. Cleanliness → never.

### 6.3 A normaliser cannot place ancillas at a symbolic width

`FormalRV/QParamSpec/Core/PlacementLimit.lean`, compiled. The two-band map `i ↦ i + [i ≥ n]·(anc − n)` folds
at local wire `0` and **nowhere else**, because `[i ≥ n]` needs both `i` and `n` to be literals and
`n` never is. This is not a folding problem; it is a case analysis on a symbolic comparison, and
`GExpr` has no conditional. And §3 there is the deciding fact: band-relative `anc + (j-1)` and the
frozen `(anc + j) - 1` are **different functions over ℕ** — at `j = 0`, `anc` against `anc-1` — so
no sound normaliser may identify them, and a ports-exactly `rfl` cannot survive the port.

### 6.4 The declared layout buys **19 of 68**, not 62

`FormalRV/QParamSpec/Core/DeclaredLayout.lean`, compiled and split by shape: 19 placement-shaped conditions
(`hsep`, `hanc`) are dischargeable from facts `W` already carries; **49 fit-shaped ones are not**,
because a fit condition relates the gadget to the *machine*, and 35 of them are `base + n ≤ dim` on
`bandMat dim base n`, a matrix well-formedness condition mentioning no gadget at all. ⚠ And the 19
is a **prospective budget, never realised**: no spec file imports either module, `GroverMcz` and
`GroverIterate` still carry all 68, and `hanc_of_W` is literally `fun hn => hn`.

### 6.5 `when` cannot express its own target

`Circ.cif` lowers to `Com.meas c thenB elseB` — a construct that takes **two** branches — but
hard-codes the else branch to `Com.cskip`. So `when s: b` is strictly *less* expressive than the
thing it compiles to: there is no `when s: a else: b`. Not yet decided; flagged before proofs are
written against the current shape, since widening a conditional afterwards invalidates every
induction over it.

---

## 7. RULING — the type system STOPS at widths and maps

**Owner ruling, 2026-08-14:** *"there is no need to make the type system too complex … gadget size
declaration and specifying mapping when calling a gadget … should make verification much easier and
the program much more readable."* **Adopted, and now implemented.**

| candidate | verdict | why |
|---|---|---|
| `Fin`-indexed widths | **rejected** | §6.1 — launders range errors into aliasing |
| linear qubit resources | **rejected as typing** | §6.2 — solves aliasing, gives nothing for cleanliness, costs a whole discipline |
| disjointness as a typing rule | **rejected** | it is not even *correct*: Cuccaro's ripple REQUIRES `q+2k` and `q+2k+2` to overlap — cell `k`'s carry-out **is** cell `k+1`'s carry-in. A rule "all registers pairwise disjoint" rejects the adder |

⚠ The distinction that makes this ruling cheap: `FormalRV/QParamSpec/Core/Disjoint.lean` is **a checker, not a
type system**. It is a decision procedure over affine registers `(base, stride, len)` that runs and
either discharges an obligation or emits it. It adds **zero** constructors and imposes nothing on
the programmer. And it earns its keep empirically: **265 of 266** wire expressions in the five
programs are affine with *literal* strides, so **12 of the 13** real layouts are decided ∀-width.

### What the design actually buys — and what it does not

| | |
|---|---|
| ✅ one syntax | one parser, one printer, gated by `scripts/checks/check_one_grammar.py` |
| ✅ call arity | an arity mismatch is a parse-time refusal (was: `zip` truncated **silently**) |
| ✅ call resolution | a call to an undefined gadget is a refusal (was: it elaborated to itself) |
| ✅ record aliasing | **unrepresentable** — `measure q` has no second index (§3) |
| ✅ measurement budget | `c: K` refuses a body that grows a release |
| ✅ readability | the wiring, the width and the classical register are visible at the declaration |
| ⚠ index range | NOT discharged — *localised* to `n ≤ w`, still an obligation (§2) |
| ⚠ intra-body aliasing | NOT covered by widths or maps — needs `Core/Disjoint.lean` (§2) |
| ⚠ placement transport | translations only; `pair`/`table` have no `toBaseCom` theorem (§4) |

The three ⚠ rows are the honest limit: this design makes wiring **legible and mostly automatic**,
not **impossible to get wrong**. That is the right trade at this complexity budget.
