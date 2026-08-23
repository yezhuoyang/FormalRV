# SYNTAX PROPOSAL — declare the register structure, stop re-deriving it

> ## ⚠⚠ ADJUDICATED 2026-08-16 — READ THIS BOX BEFORE THE PROPOSAL
>
> Parts of §3 and §5 below are **REFUTED against the tree**, and §3's headline benefit is not
> achievable.  The document is kept because its DIAGNOSIS is sound and its §1/§2 are untouched.
> Full evidence in `.refactor/HANDOFF_2026-08-16.md`.
>
> * **§3 "`mz`'s aliasing becomes unrepresentable" — CANNOT AND MUST NOT HAPPEN.**
>   `Circ.classicalOK` is `| .measure q c => q == c` (`GateLang.lean:1012`) and `cif c` lowers to
>   `Com.meas c` (`GateLangLower.lean:84-87`), so a record index that is not the measured qubit
>   would condition the reset on an UNRELATED WIRE.  `elabCore`'s choice (`Elab.lean:439`) is the
>   invariant, proved for every surface program by `elabCore_classicalOK`.
>   ★ Separately: the SURFACE already cannot alias — `SCirc.measure`'s destination is a `String`,
>   so no wire index is writable there.  The proposal's "BEFORE" snippet is
>   `FormalRV/QParamSpec/Parser.lean`, which emits frozen `Circ` and never touches `Elab.lean`.
>
> * **§3 "`R_space` splits into two independently checkable numbers" — TRUE, AND IT NEEDS NO
>   LANGUAGE CHANGE.**  `Circ.qubitWires`/`qubitFootprint` (`GateLang.lean:1115`/`:1142`) and
>   `Circ.measSlots` (`Elaborate.lean:62`) already exist; `GateLang.lean:1104-1109` names both.
>   Landed as `measAdder_R_space_split` (`MeasAdderResource.lean` §R5b).
>
> * **★ WHAT §3 WAS ACTUALLY WORTH — a defect it did not name.**  Classical names were NOT
>   hygienic across inlining: loop binders were α-renamed by inline depth and records were not, so
>   a callee's record CAPTURED a caller's, and `Circ.classicalOK` is `true` on the captured term.
>   Found, fixed, and pinned in `Core/Smoke.lean` §4b.  The declared register landed as
>   `SGadgetDef.cwidth` + `cwidthViolations`, enforced at `Programs3.lean` §12.
>
> * **§5.2 "reuse the `WireCensus` walk" — DOES NOT WORK.**  `WireCensus` walks the FROZEN `Circ`;
>   `placementParams` must walk the SURFACE `SCirc`.  Two inductives, two gadget records.
>
> * **§5.5's acceptance number is MISCOUNTED.**  `GroverMcz.lean` has **33**
>   `hsep`/`hdim`/`hfit`/`hanc` occurrences, not 27 (31 code-only, 18 in binder position; no
>   counting convention yields 27).  `GroverIterate.lean` 35 and `GroverDepth.lean` 0 are CONFIRMED.
>   ⇒ The acceptance test is still the right test; its baseline needs re-taking before use.

**Principle.** Every one of these is the same move: *declare what the checker can decide, instead of
leaving it in wire arithmetic for the prover to re-establish.* Nothing here is a new notation —
each is an extension of something `FormalRV/QParamSpec/LANGUAGE.md` or `FormalRV/QParamSpec/Core/Syntax.lean` already has.

Measured motivation: `FormalRV/QParamSpec/GroverIterate.lean` (35) and `GroverMcz.lean` (27) between them
thread **62** hand-rolled `hsep`/`hdim`/`hfit`/`hanc` side conditions. `GroverDepth.lean` has **0** —
the resource column never needs them. This is a semantics-column cost, and it is all placement.

---

## 1. GADGET WIDTH — the field already exists, the surface does not use it

`FormalRV/QParamSpec/Core/Syntax.lean:534` already declares `SGadgetDef.width : GExpr` with the comment *"The
body may mention only local wires `0 … width-1`"*. No `.qprog` gadget uses it.

### BEFORE — `Exercise/programs/Grover.qprog`

```
gadget andChain(n, anc):
  CCX(0, 1, anc)
  for j in 1 ..< n-2 do
    CCX(j+1, anc+j-1, anc+j)
```

`anc` is not a parameter. **`anc` is the placement**, smuggled in as an integer. Nothing says
`anc` must be above the inputs, so `andChain(5, 1)` type-checks and silently aliases — the
`CX 2 2` defect class this repo has shipped twice.

### AFTER

```
gadget andChain[q: 2·n - 2](n):
  # local wires: inputs 0 ..< n, ancillas n ..< 2n-2.  No placement parameter.
  CCX(0, 1, n)
  for j in 1 ..< n-2 do
    CCX(j+1, n+j-1, n+j)
```

The ancillas are *inside the gadget's own width*. Disjointness is now a property of the DECLARATION,
decided once by `FormalRV/QParamSpec/Core/Disjoint.lean` — which already *"DECIDES rather than defers to a proof
obligation"* (`:257`) and is decided *"for every `n` and every placement"* (`:367`).

⇒ `hsep : m + 2 < anc` and `hdim : off + anc + m < dim` stop existing. That is the 62.

---

## 2. PLACEMENT AT THE CALL SITE — `@map`, which `Circ.call` already carries

`Circ.call` already has a mandatory `place : MapExpr`, with elaboration semantics
(`elab_call_placed`: *"the placement has been REALISED as wire indices"*). The `.qprog` surface has
no syntax for it, so all 178 call sites are `MapExpr.idM`.

### BEFORE

```
gadget mcz(n, anc):
  andChain(n, anc)          # placement passed as an integer
  ctrl(anc+n-3): Z(n-1)
  inv andChain(n, anc)
```

### AFTER

```
map shift(b)(i)   = b + i                    # a translation
map split(a, b)(i) = if i < a then i else b + (i - a)   # two disjoint bands

gadget mcz[q: 2·n - 2](n):
  andChain(n) @ shift(0)
  ctrl(2·n - 3): Z(n-1)
  inv andChain(n) @ shift(0)
```

and at a real call site, the ancilla band placed away from the operands:

```
mcz(n) @ split(n, anc)
```

★ Named maps are the elegance: `split(n, anc)` says *"first `n` local wires stay, the rest go to the
ancilla band at `anc`"* — one phrase, checkable, reusable. Compare threading `anc` through nine
gadgets and re-proving non-collision in every lemma.

⚠ **THE ONE REAL BLOCKER, AND IT IS WORTH KNOWING BEFORE COMMITTING.**
`EmbedIsAMap.place_toBaseCom` — the theorem that a placed body means the unplaced body at a shifted
offset — requires `MapTranslatesBy`, i.e. **translations only**. `split` above is NOT a translation,
and `translates_gen` proves a non-`gen` map provably fails the class. So `shift` works today and
`split` needs a transport theorem that does not exist yet. That theorem is the actual work item
behind this whole proposal, and it is the case `Circ.embed` could never express — i.e. the reason
the placement field exists at all.

---

## 3. THE CLASSICAL REGISTER — `LANGUAGE.md` already says `s`, `Circ` drops it

This is the one that makes the measured fragment expensive, and the surface is ALREADY RIGHT.

`LANGUAGE.md:21-22` names `measure q -> s` and `when s: b`, with `s` a **separate symbol**; `:58`
gives `mz q = measure q -> s ; when s: X q`. `:28` even flags the readability trap between
`if c[q]:` (runtime, quantum-classical) and `if n-2 ≠ 0:` (compile-time). `DJ.qprog` writes
`measure(i) → c[i]` and `if c[i]:`.

**But `Circ` collapses `s` into a wire index**, and the shipped instantiation aliases it onto the
qubit:

```
Circ.mz q  =  measure q q ⨾ cif q (X q)          -- q is BOTH the qubit and its record
Circ.wires (mz 2) = [2, 2, 2, 2]                 -- nothing says which are quantum
Circ.wires (measure 0 9) = [0, 9]                -- the record is reported as a WIRE
```

Consequences paid for today:
* `measAdder_R_space` claims the footprint is exactly `[0,3n)` = "`2n` operands + `n` ancillas", but
  quantifies over `Circ.wires`, which counts records. It is right ONLY because `mz` aliases `c := q`.
  A gadget measuring into a separate record breaks the space claim **silently**.
* `W : Nat → VarEnv → Prop` cannot say "wires `[0,3n)` are qubits" — it sees no wire kinds.
* `measAdder_A` must be stated TWICE (per-branch + outcome-averaged) because the record is not a
  separate object to trace out.
* MeasAdder's `n = 1` degeneracy (`measure 2 2`, twice) is invisible on the basis rail *because*
  `q = c`.

### AFTER — a declared classical width, local to the gadget

```
gadget release[q: 3, c: 1](r, t, a):
  # q-wires: r = read, t = target, a = the AND ancilla.  c-wires: one private record.
  H(a)
  measure(a) → s[0]
  when s[0]:
    X(t) ; CZ(r, t) ; X(t) ; X(a)
```

`s[0]` is the gadget's **own** classical register, declared width 1, disjoint from every qubit by
construction. Then:

* `mz`'s aliasing becomes **unrepresentable** — `s[0]` is not a qubit index, so `measure q → s[0]`
  cannot collide with `q`;
* `R_space` splits into **two independently checkable numbers**, `q: 3n` and `c: n`, instead of one
  that is right by accident;
* `A` becomes a statement about the **qubit** space, with the outcome average a trace over the
  DECLARED classical space — one clause, not `A1 ∧ A2`;
* quantum control over a classical value is a **type error** instead of a silent `Com.control?`
  refusal;
* the `if c[i]:` / `if n-2 ≠ 0:` trap `LANGUAGE.md:28` flags becomes a *sort* distinction, not a
  naming convention.

---

## 4. WHAT THIS WOULD LOOK LIKE END TO END

`Exercise/programs/MeasAdder.qprog`'s release cell, as it is and as it would be:

```
# BEFORE — placement and record both smuggled into integer parameters
gadget gidneyMeasLastRev(i, cb):
  H(3·(i-1)+2)
  measure(3·(i-1)+2) → c[3·(i-1)+2]      # record index ALIASED onto the qubit
  if c[3·(i-1)+2]:
    X(3·i+1) ; CZ(3·i, 3·i+1) ; X(3·i+1) ; X(3·(i-1)+2)

# AFTER — one placement, one private record, no index arithmetic in the body
gadget release[q: 3, c: 1](r, t, a):
  H(a) ; measure(a) → s[0]
  when s[0]: X(t) ; CZ(r, t) ; X(t) ; X(a)

gadget gidneyMeasLastRev(i):
  release() @ pick(3·i, 3·i+1, 3·(i-1)+2)
```

The index arithmetic survives — it has to, it is the layout — but it now appears **once, at the call
site, inside a map**, where `Disjoint` can decide it. Today it appears in every gate of every body
and again in every hypothesis of every lemma.

---

## ORDER I WOULD DO THEM IN

1. **Classical register** (§3) — biggest proof win, smallest language change, and the surface
   already has the notation. Nothing blocks it.
2. **Gadget width** (§1) — `SGadgetDef.width` exists; `Disjoint` already decides the obligation.
3. **`@map` at call sites** (§2) — blocked on the non-translation transport theorem. Do it last, and
   do the theorem first.

⚠ Do **not** do these by adding a second `Circ`. Each is a field on an existing declaration plus a
theorem on the canonical `elabAt → toBaseCom → c_eval` path.

---

## 5. ENFORCEMENT — "available" is not "enforced"

§1–§3 make the design *expressible*. Nothing in them stops the next lane from writing
`gadget andChain(n, anc)` again — indeed `Programs3.lean` already declares a `width` and still
smuggles `anc`. Enforcement needs a CHECKER that refuses it, plus a `#guard` over the five programs
so the build goes RED if anyone backslides.

### 5.1 The decidable criterion

**A parameter is a PLACEMENT iff every occurrence of it in the gadget body sits in a WIRE position,
and none sits in a loop bound, a compile-time predicate, or a rotation index.**

That separates the two cases exactly, on the real gadgets:

| gadget | param | occurrences | verdict |
|---|---|---|---|
| `andChain` | `n` | loop bound `sub n 2`, and wires | ALGORITHMIC — appears in a bound |
| `andChain` | `anc` | `V anc`, `add anc j`, `sub (add anc j) 1` — all wire positions | **PLACEMENT — refuse** |
| `mcz` | `n` | predicate `nonzero (sub n 2)`, wires | ALGORITHMIC |
| `mcz` | `anc` | wire positions only | **PLACEMENT — refuse** |
| `lookup` | `d`, `W` | loop bounds | ALGORITHMIC |
| `lookup` | `addrBase`, `ancBase`, `posBase`, `ctrl` | wire positions only | **PLACEMENT — refuse** |

⚠ `posStride` is the one that must NOT be refused: it MULTIPLIES an index rather than offsetting it,
so it is a LAYOUT parameter, not a placement. The criterion must distinguish "additive base" from
"stride" — `stride_zero_collides` (`Lookup.lean`) is why that distinction is real and load-bearing.

### 5.2 Where it goes — reuse the walk, do not add one

`FormalRV/QParamSpec/Core/WireCensus.lean` already walks all 251 wire expressions of the five programs and
their gadget closures; `FormalRV/QParamSpec/Core/Disjoint.lean` already DECIDES affine disjointness (`:257`,
`:367`). The checker is a CLASSIFIER over that same walk:

    def placementParams : SGadgetDef → List String   -- params occurring ONLY in wire positions
    def widthMentionsPlacement : SGadgetDef → Bool   -- the original defect: width := anc + (n−2)

### 5.3 The enforcement point — one guard, whole suite

    #guard allGadgets.all fun d => (placementParams d).isEmpty && !(widthMentionsPlacement d)

placed where the five programs are assembled. A gadget that smuggles a placement — or a width that
depends on one — turns the build RED. That is what "enforced by all programs" means operationally,
and it is the same shape as the `#guard`s that already pin the cost column.

### 5.4 ⚠ Two warnings, both learned the hard way in this repo

* **Do not ship the guard before the port.** Today all five programs FAIL it — that is the finding,
  not a regression. A guard added early is a red build that teaches nothing.
* **A refusal must be ATTRIBUTABLE.** `placementParams` must name the parameter AND a witnessing
  occurrence, not merely return `false`. `FormalRV/QParamSpec/Core/WF.lean:22` is explicit that *"a refusal that
  says 'I could not discharge injectivity' is indistinguishable from a bug"*, which is why that lane
  emits CHECKED WITNESSES. Same standard here.

### 5.5 The payoff, as a number rather than an argument

After the port, re-count `hsep`/`hdim`/`hfit`/`hanc` in `FormalRV/QParamSpec/GroverMcz.lean` (**27** today)
and `FormalRV/QParamSpec/GroverIterate.lean` (**35** today). **If those numbers do not fall, the design did
not pay, and the port should be reconsidered rather than defended.** That is the acceptance test for
this whole proposal — and `FormalRV/QParamSpec/GroverDepth.lean`'s **0** is the control showing the metric
is not vacuous.
