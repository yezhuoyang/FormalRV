# SYNTAX PROPOSAL — declare the register structure, stop re-deriving it

**Principle.** Every one of these is the same move: *declare what the checker can decide, instead of
leaving it in wire arithmetic for the prover to re-establish.* Nothing here is a new notation —
each is an extension of something `Exercise/LANGUAGE.md` or `Exercise/Core/Syntax.lean` already has.

Measured motivation: `Exercise/Spec/GroverIterate.lean` (35) and `GroverMcz.lean` (27) between them
thread **62** hand-rolled `hsep`/`hdim`/`hfit`/`hanc` side conditions. `GroverDepth.lean` has **0** —
the resource column never needs them. This is a semantics-column cost, and it is all placement.

---

## 1. GADGET WIDTH — the field already exists, the surface does not use it

`Exercise/Core/Syntax.lean:534` already declares `SGadgetDef.width : GExpr` with the comment *"The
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
decided once by `Exercise/Core/Disjoint.lean` — which already *"DECIDES rather than defers to a proof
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
