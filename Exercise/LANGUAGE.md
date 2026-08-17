# The minimal circuit language — design, for owner review

Owner directives, 2026-08-14:
1. **Core as small as possible.** Only a standard `for` and `if` as control; everything else DERIVED.
2. **Qubit mapping is a separately defined function**, called at the use site — `@` for the
   contiguous case, named maps for arbitrary ones.

Nothing here is implemented yet. Sign off first; the point of writing it down is that a language is
the one thing you cannot refactor later without invalidating every proof written against it.

---

## 1. THE CORE — nine constructors

| # | form | why it is irreducible |
|---|---|---|
| 1 | `skip` | unit of composition |
| 2 | `a ; b` | composition |
| 3 | `X q` · `H q` · `Rz q k` | the 1-qubit gates. `BaseUnitary`'s `R θ φ λ` is universal for one qubit; these three are the named instances actually used |
| 4 | `ctrl c b` | quantum control. **`CX`/`CCX` are NOT core** — see §2 |
| 5 | `measure q -> s[k]` | the only non-unitary primitive. `s[k]` is slot `k` of the gadget's **declared** classical register — see §1b |
| 6 | `when s[k]: b` | **runtime** conditional — branches on a measurement OUTCOME. ⚠ see the gap below |
| 7 | `if p: a else: b` | **compile-time** conditional — branches on a PARAMETER, resolved during elaboration |
| 8 | `for lo <= i < hi: b` | the one loop — **both bounds always explicit** |
| 9 | `g[w] @ m` | gadget call with an explicit wire map (§3) |

## 1b. THE CLASSICAL REGISTER IS **DECLARED**, NOT INFERRED

A gadget declares two widths, not one:

```
gadget release[q: 3, c: 1](r, t, a):     -- 3 qubits, ONE private record
  H(a)
  measure(a) -> s[0]
  when s[0]:
    X(t) ; CZ(r, t) ; X(t) ; X(a)
```

`q:` is `SGadgetDef.width`, `c:` is `SGadgetDef.cwidth` (defaulted to `0`, so a gadget that never
measures declares nothing). A body may name **only** `s[0] … s[c-1]`.

★ **THE DECLARATION IS ENFORCED BY THE ELABORATOR, NOT BY A CONVENTION OR A POST-HOC CENSUS.**
`Elab.lean`'s `Ctx.slotErr` checks every `measure` / `when` against the enclosing `cwidth` and
raises `ElabErr.slotUndeclared`, which carries the gadget, the offending slot, the declared width
and the slots that width provides. Compiled, in `Core/Programs3.lean` §12b:

* `slot_beyond_the_declaration_is_refused` — `s[1]` under `c:1` is an elaboration ERROR;
* `slot_within_the_declaration_is_accepted` — the one-character twin elaborates;
* `widening_the_declaration_admits_the_slot` — `c:2` admits the very slot `c:1` refused, so the
  check reads the declaration rather than hard-coding slot 0.

⚠ **THE TOP-LEVEL PROGRAM DECLARES TOO.** DJ and Grover measure at top level (`surfDJ` and
`surfGrover` both end in `for i < n: mzRecord i (rec+i)`), so `elabCirc` takes an optional
top-level `cw`. `dj_top_level_record_needs_a_declaration` shows `c:0` refuses DJ's own record band.

★ **DECLARING COSTS NOTHING.** The classical name is a lookup key that never reaches the emitted
`Circ` — `elabCore` emits `Circ.measure q q` and `Circ.cif <slot-value>`. So
`dj_is_the_frozen_circuit_declared` and `grover_is_the_frozen_circuit_declared` say the elaborate
is *identical* with and without the declaration, and every ports-exactly `rfl` stands unchanged.

⚠ **WHY THE RECORD INDEX IS THE MEASURED QUBIT, AND MUST BE.** `Circ.classicalOK` is
`.measure q c => q == c`, and `cif c` lowers to `Com.meas c` — it RE-MEASURES wire `c`. A record at
a genuinely disjoint address would condition the reset on an unrelated wire. So the declared
register is a **surface namespace with a sort discipline**, not a second index space; `s[k]` is not
a wire and cannot be written where a wire is expected. Splitting the *footprint* into a qubit
column and a record column is a separate question, and needs no language change:
`Circ.qubitWires` / `Circ.qubitFootprint` and `Circ.measSlots` already answer it.

⚠ **GAP — `Exercise/Parser.lean` IS NOT UNDER THIS DISCIPLINE.** The `.qprog` reader emits frozen
`Circ` directly and never goes through `Elab.lean`, so `measure(i) → c[i]` in a `.qprog` file is
`Circ` concrete syntax, not this surface. Either retarget the parser at `SCirc` or accept the two
as different languages — but do not read a `.qprog` file as evidence about the declared register.

### ★★★★★★ THE `.qprog` FILE **IS** THE PROGRAM — no program is defined in Lean

`Exercise/programs/<P>.qprog` is the ONE definition of program `<P>`. `Exercise/Programs.lean`
declares each with

```
qprog_def dj from "programs/DJ.qprog"
```

which (`Exercise/FromQProg.lean`) reads the file at elaboration, runs `Exercise.Parser.parseFile`,
reflects the resulting `Circ` into a term, and **declares the constant to be that parse**. There is
no hand-written Lean term to drift from, and `scripts/check_qprog_sole_source.py` (a CI step)
refuses one creeping back in — it cannot be a Lean theorem, because "no Lean definition of `dj`
exists" is a statement about the SOURCE TEXT and a second definition is just a second constant.

⚠ **THE TRANSITION WAS CHECKED, NOT ASSUMED.** Before the swap each parse was proved
DEFINITIONALLY equal to the hand-written term it replaced — `ProgramsQ.dj = Programs.dj := rfl`,
raw, not merely up to `nSeq` — so every downstream proof sees the term it always saw.

⚠ `groverDiffusion` is INLINE in `Grover.qprog`'s `program` section (not a `gadget`), so it cannot
be its own `qprog_def`. It is a named Lean sub-term pinned inside the parsed `grover` by
`grover_contains_the_diffusion := rfl`.

⚠ **GADGET LIBRARIES ARE THE ONE ASYMMETRY.** `qprog_def` consumes only a file's `program` section
and discards its `gadget` blocks — a hole a negative control caught (editing `djOracle`'s body in
`DJ.qprog` moved nothing). `qprog_env` (`Exercise/ProgramsQ.lean`) reads the blocks and checks each
against the canonical entry. The libraries themselves cannot move into the files: `measAdder`'s
eleven gadgets live in the FROZEN `FormalRV/Shor/Program/GidneyPrograms.lean`, shared with the
Shor / GE2021 / Gidney columns. So programs are sourced FROM the files; gadgets are CHECKED
AGAINST them.

⚠⚠ **STALENESS — MEASURED, AND NOT FIXED BY `include_str`.** Lake's module trace is the source hash
plus the imports' traces, with no input list, so a `.qprog` edit does NOT invalidate the olean and
`lake build` replays it. For a *definition* that means a stale definition.

    lake env lean Exercise/Programs.lean       # cache-proof: re-reads the files every time

CI runs the direct form. The permanent fix is `lakefile.lean` with the `.qprog` files as
`inputFile` targets; TOML cannot express an extra file dependency, which is why the caveat exists.

⚠ A `.qprog` file is `Circ` CONCRETE SYNTAX read by `Exercise/Parser.lean`; it does not go through
`Exercise/Core/Elab.lean`, so it is **not** evidence about the declared classical register above.

⚠ **6 and 7 are genuinely different and must not share a keyword.** Today both print as `if …:`
(`if c[q]:` vs `if n-2 ≠ 0:`) which is a readability trap: one is a quantum-classical branch that
exists in the circuit, the other vanishes at elaboration. `when` vs `if` separates them.

⚠ **On `for`.** One loop constructor, and `..<` is **deleted**. Both bounds are written explicitly:

```
for lo <= i < hi:        -- canonical; elaborates to `Circ.forRange i lo hi` exactly
for lo <  i < hi:        -- sugar for `(lo+1) <= i < hi`
```

The upper bound stays `<` (half-open) because that is what `forRange` means; making the two sides
symmetric would shift every existing loop by one.

A draft of this document retired `..<` in favour of a **single-bound** `for i < n:`. That was
**refuted**: the lower bound is load-bearing — Grover's AND-chain is `forRange "j" 1 (n-2)`, so a
form that hard-codes `lo = 0` cannot express it at all.

The loop index is a *binder*; a body may not capture it (the capture condition is a well-formedness
obligation, not a convention).

---

## 2. DERIVED — everything else, defined in the language

| derived | definition | note |
|---|---|---|
| `CX a b` | `ctrl a (X b)` | |
| `CCX a b c` | `ctrl a (ctrl b (X c))` | |
| `CZ a b` · `cphase a b k` | `ctrl a (Rz b k)` | |
| `Z q` | `Rz q 0` | |
| `mz q` | `measure q -> s ; when s: X q` | measure-and-reset |
| `mzRecord q r` | `measure q -> s ; when s: (CX q r ; X q)` | |
| `unless p: b` | `if (not p): b` | needs `not` on predicates — §4 |
| `forRangeH` | **DELETED** | proved to have the same unitary AND the same cost as `for`; it differed only in `seq` nesting. 617 mentions to migrate |
| `forRangeDown` | `for i < n: b[n-1-i]` | index reversal, not a constructor |
| `inv b` | elaboration-time `reverse` | a program TRANSFORMATION, not a term former |
| `embed o b` | **DELETED** | subsumed by the wire map — §3 |
| `prim` | **DELETED** | every oracle is now defined; the canonical lowering refuses `prim`, so nothing may use it |

**18 constructors → 9.** Every deletion is either provably redundant (`forRangeH`), expressible
(`CX`, `CCX`, `mz`, `forRangeDown`, `unless`), a transformation rather than a term (`inv`), or
subsumed by a better mechanism (`embed`, `prim`).

---

## 3. WIDTHS AND WIRE MAPS — the substantive change

### Gadgets declare a width; wires are local

```
gadget swap[2]:                    -- acts on exactly 2 qubits, named 0 and 1
  CX(0,1) ; CX(1,0) ; CX(0,1)

gadget qftInv[n]:                  -- width is a PARAMETER; local wires 0 … n-1
  for i < n:
    for t < i:
      ctrl t: Rz(i, -pi/2^(i-t))
    H(i)
  for i < n/2:
    swap[2] @ pair(i, n-1-i)
```

A gadget body may mention **only** local wires `0 … w-1`.

⚠ **REFUTED BY THE PROTOTYPE — this does NOT make the index-range obligation disappear.** The first
draft of this section claimed the rule was "true by construction rather than carried as a
hypothesis". It is not, because **loop bounds are symbolic**:

```
gadget f[w]:
  for 0 <= i < n:   X(i)        -- mentions wire `i`; `i < n`; NOTHING ties `n` to `w`
```

The body only ever names the loop variable, so it passes any syntactic "local wires only" check,
while the actual index range depends on a parameter the width does not constrain. The obligation
`n ≤ w` is still an obligation — widths *localise* it (it is now a relation between two parameters
of the same gadget rather than a global `base + n ≤ dim`), which is a real gain, but it does not
discharge it.

### Maps are named functions, defined separately

```
map shift(a)(i)      = a + i           -- contiguous placement
map pair(x,y)(i)     = if i = 0: x else: y
map interleave(k)(i) = 3*i + k         -- the MeasAdder layout: a_i, b_i, and_i
```

A map takes parameters, then the **local index** `i`, and returns a global wire.

### Call sites

```
qftInv[m]      @ shift(0)          -- or the sugar `@ (0 ..< m)`
modMul[bits]   @ shift(m)          -- replaces `at offset m:` entirely
swap[2]        @ pair(i, n-1-i)
andCell[3]     @ interleave(i)     -- arbitrary, non-contiguous
```

`@ (a ..< b)` is sugar for `@ shift(a)` with `w = b - a`.

### The obligation this creates — and it is the point

A call `g[w] @ m` is well-formed only if **`m` is injective on `[0, w)`** and its image lies inside
the caller's width.

⚠ **REFUTED — injectivity is NOT the disjointness condition.** The first draft called this "*exactly*
the wire-disjointness condition". It is not, because aliasing happens **inside a gadget body, before
any map is applied**:

```
gadget bad[1]:  ctrl 0 (X 0)      -- aliases at LOCAL wire 0; every map is injective on [0,1)
```

An injective map carries that aliasing through unchanged. Map injectivity is **necessary and not
sufficient**; intra-body wire distinctness is a *separate* obligation that widths and maps do not
touch. This matters because `CX q q` is not reversible, and **eight** shipped guards accept it
(the earlier figure of five was undercounted).

| condition | today | with widths + maps |
|---|---|---|
| index in range | external hypothesis `base+n ≤ dim` | ⚠ still an obligation — *localised* to `n ≤ w`, not discharged |
| wire disjointness, across a call | **nothing checks it** | injectivity of the map |
| wire disjointness, within a body | **nothing checks it** | ⚠ **unchanged — still nothing** |
| call arity | `zip` truncates *silently* | width mismatch = parse error |
| placement | `embed` + arithmetic, **252 constructions / 53 files** | the map |

⚠ **Honesty about decidability.** Widths and maps are symbolic (`n/2`, `n-1-i`), so injectivity is
not decidable by inspection: `pair(i, n-1-i)` is injective only when `i < n/2` — which is the loop
bound. The checker will discharge the easy shapes (`shift`, strictly-monotone affine maps like
`interleave`) syntactically and **emit the rest as proof obligations**. That is still a large gain
over today, where the condition cannot be written at all.

---

## 4. SMALL THINGS THAT FALL OUT

- **`not` on predicates.** Needed so `unless` can be derived. `isZero`/`nonzero` are already duals,
  but `testBit` has none — my own Grover oracle needs `unless bit i of s`. One combinator, and the
  language then has exactly one **compile-time** conditional form. (Not one conditional *total* —
  `when` and `if` are irreducibly two; see the gap note below.)
- **`..<` deleted** in favour of explicit bounds, `for lo <= i < hi:` (§1 row 8).
- **`forH` retired** — it existed only because the printer could not distinguish two constructors
  that we then proved semantically equal. Deleting `forRangeH` removes the reason for the keyword.

---

## 5. WHAT THIS COSTS

**In `Exercise/`** (recommended first step): a new surface syntax elaborating into the *existing*
`Circ`. No new semantics, no second proof path — maps become index substitution, which `substE`
already does. The five programs get rewritten in it and the acceptance harness proves they denote
the same circuits as today.

**In the frozen tree** (only after the above proves out) — ⚠ **the earlier figures in this section
were badly understated.** Measured 2026-08-14 by direct census:

⚠⚠ **THE FIGURES IN THIS SECTION HAVE BEEN WRONG TWICE, IN OPPOSITE DIRECTIONS.** First "87 sites",
then "2199 mentions / 269 files". Both are retracted. The 2199 was a **grep error**: the pattern
`\.embed` also matches the `.embed` inside `Com.embedU`, which is the **target IR's** constructor
(2701 occurrences) and has nothing to do with `Circ.embed`. Roughly three quarters of every "embed"
in this tree is an `embedU`. Corrected census, `Circ.`-qualified, measured 2026-08-14:

| construct | qualified constructions | files |
|---|---|---|
| `Circ.embed` | **252** | 53 |
| `forRangeDown` | 578 | 118 |
| `forRangeH` | 509 | 103 |
| `Circ.prim` | **17** | 10 |

(Plus ~163 `| .embed` **pattern arms**, which mostly disappear with the constructor rather than
needing individual thought.)

**This materially changes the recommendation.** `Circ.prim` at 17 sites in 10 files is a small,
tractable job, not a migration. `Circ.embed` at 252 is real but bounded. Only the two loop forms are
large, and those are the two with the best equivalence prospects. The earlier advice — that this
migration was so large it should not be started — rested on a number that was off by roughly 7×.

The equivalence machinery needed to make a migration proof-*preserving* now exists for the hardest
case: `FormalRV/Lang/EmbedIsAMap.lean` (33 theorems, 33/33 `#verify_clean`) proves **both halves** for
`embed`, `place_costN` unconditionally on the resource side and `place_toBaseCom` on the correctness
side under three stated side conditions. For the loops, only `circLayerDepth_forRangeH_eq`
(`FormalRV/Lang/ExE_Loops.lean:1174`) exists, and it equates `forRangeH` with `forRange` **at depth**
only — not as terms.

**Therefore: an in-place refactor of the frozen tree is not a refactor, it is a re-proof.** The only
safe shape is *migrate-and-prove-equal*: express the migrated program in the new surface and prove it
denotes the frozen one, so no existing proof is invalidated. That is a per-construct equivalence
theorem, four of them, before a single call site moves. **Owner decision — not started.**

**Recommendation:** prototype in `Exercise/`, on all five programs, and let the harness demonstrate
that the typed surface denotes exactly the current circuits before anything in `FormalRV/` moves.

---

## 6. WHAT THE PROTOTYPES REFUTED

Everything below was a *design belief* in an earlier draft of this document, tested by building it,
and found false. Recorded because a design doc that only lists what worked is a sales brochure.

### 6.1 Dependent widths (`Fin`) are **harmful**, not merely insufficient

The obvious answer to index-range errors is to index wires by `Fin w`, making out-of-range
*unrepresentable*. It does the opposite. `Fin`'s `OfNat` instance **wraps**, so

```
(3 : Fin 2) = 1     -- by rfl
cx 3 1 : TCirc 2    -- IS `CX 1 1`
```

The out-of-range index is not rejected; it silently becomes an in-range one, and in doing so
**manufactures the aliasing defect** (`CX q q`, not reversible) that the type discipline was
introduced to prevent. `Fin` does not eliminate range errors — it *launders* them into aliasing,
where they are harder to see. Rejected.

### 6.2 Linearity kills aliasing completely — and does **not** give cleanliness

Treating a qubit as a linear resource works, and works exhaustively: `ctrl q (X q)` has **no typing
derivation at any nesting depth**. That is a genuine, complete solution to §3's intra-body
disjointness gap — the one widths and maps do not touch.

But the second half of the claim — that linearity also discharges **ancilla cleanliness** — is
**refuted**. Measurement-based uncomputation (Exercise §3, Gidney's adder) releases an ancilla by
*measuring* it, and correctness rests on a conditional phase fixup that no linear type can observe.
A linear system happily accepts the version with the fixup deleted. Cleanliness is irreducibly a
proof obligation, which is exactly why the spec norm gives `A` its own category.

**Net:** aliasing → solvable at the type level. Range → **not** by `Fin`. Cleanliness → never.

### 6.3 Gap: `when` cannot express its own target

`Circ.cif` lowers to `Com.meas c thenB elseB` — a construct that takes **two** branches — but `cif`
hard-codes the else branch to `Com.cskip`. So the surface `when s: b` is strictly *less* expressive
than the thing it compiles to: there is no `when s: a else: b`. Not yet decided; flagged before
proofs are written against the current shape, since widening a conditional afterwards invalidates
every induction over it.

Note also what `when` really does: it lowers **through a measurement**. `when` on a wire that has not
been measured does not peek at it — it measures it, and collapses it. That is why basis-definedness
invariants exist around these sites.

---

## 7. RULING — the type system STOPS at widths and maps

**Owner ruling, 2026-08-14:** *"there is no need to make the type system too complex … gadget size
declaration and specifying mapping when calling a gadget … should make verification much easier and
the program much more readable."*

**Adopted.** The language is the nine constructors plus declared widths and named wire maps. Nothing
below is lifted into typing:

| candidate | verdict | why |
|---|---|---|
| `Fin`-indexed widths | **rejected** | §6.1 — launders range errors into aliasing |
| linear qubit resources | **rejected as typing** | §6.2 — solves aliasing, gives nothing for cleanliness, and costs a whole discipline |
| disjointness as a typing rule | **rejected** | it is not even *correct*: Cuccaro's ripple REQUIRES `q+2k` and `q+2k+2` to overlap — cell k's carry-out **is** cell k+1's carry-in. A rule "all registers pairwise disjoint" rejects the adder |

⚠ The distinction that makes this ruling cheap: `Exercise/Core/Disjoint.lean` is **a checker, not a
type system**. It is a decision procedure over affine registers `(base, stride, len)` that runs, and
either discharges an obligation or emits it. It adds **zero** constructors to the language and
imposes nothing on the programmer. Keeping it costs nothing that this ruling was concerned about.

And it earns its keep empirically: **265 of 266** wire expressions in the five programs are affine
with *literal* strides, so **12 of the 13** real layouts are decided **∀-width** — symbolically, with
no parameter instantiated and no obligation left over. The one exception is named (`unaryQROMSeg`,
whose stride is a program parameter). So the checker behaves as proof automation, not as a tax.

`aliasAt_iff` — the intra-cell distinctness test, sound **and complete** — is retained for the same
reason: it is what caught the `CX(2,2)` defect in `gidneyLast` at `n = 1`. ⚠ **That defect is FIXED
as of 2026-08-14** — both carriers of `3·(i-1)+2` now guard the chain `CX` with `ite (nonzero i)` —
so the test is no longer catching a live bug, and `WireCensus.lean` §7 records it as closed, with
two attributable negative controls proving the detector still fires on the superseded term. The
count above rose from 251 to 266 in the same change: the three carry-release cells moved from a
computational-basis `Circ.mz` to Gidney's X-basis measured AND-uncompute, `+5` wire expressions
each. `nonAffine` stayed at exactly **1**, which is the claim this paragraph is making.

### What widths + maps actually buy — and what they do not

| | |
|---|---|
| ✅ call arity | width mismatch is a parse error (was: `zip` truncated **silently**) |
| ✅ placement | the map replaces `embed` + arithmetic at 2199 sites |
| ✅ cross-call disjointness | injectivity of the map, decided for the affine shapes |
| ✅ readability | the wiring is visible **at the call site** |
| ⚠ intra-body aliasing | NOT covered — needs the checker (`ctrl 0 (X 0)`, §3) |
| ⚠ index range | NOT discharged — *localised* to `n ≤ w`, still an obligation (§3) |

The two ⚠ rows are the honest limit: this design makes wiring **legible and mostly automatic**, not
**impossible to get wrong**. That is the right trade at this complexity budget.
