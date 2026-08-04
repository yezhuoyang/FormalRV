# HANDOFF — Close the end-to-end semantic correctness of the frozen parametric Gidney-2025 Shor

> ## ⚠⚠ AUDITED 2026-08-03 — READ `G25_SEMANTIC_CLOSURE_ARCHITECTURE.md` FIRST
>
> The audit found this document's **framing of the gap is wrong**, and the wrong framing is what kept
> the work pointed at two blocked rails. In particular:
>
> * **"Nothing to the right of the arrow exists for Gidney-2025" is FALSE.** `FormalRV/Shor/CFS/`
>   (133 files, live in the build) is the semantic foundation of *this* algorithm and already carries
>   it to Ekerå–Håstad factor recovery. The CFS gap map's own top recommendation is "build the
>   paper's windowed dlog loop1" — **which is the frozen program.** The two halves have never been joined.
> * **The load-bearing part of the remaining gap is CLASSICAL `Nat` ARITHMETIC**, not quantum
>   semantics. "Decide the rail" framed it as the latter and made it look intractable.
> * §A's two headline ✅ claims are **totality, not content** (`∃ c, … = some c` does not exclude
>   `some cskip`), and the transport claim is `none = none` at the sites it was sold on — the file's
>   own self-audit says so.
> * §C2's `hLoops` question is **RESOLVED**: unsatisfiable for `gOnePrime` at *every* parameter set,
>   structurally. Not a program defect. Do not weaken the field — scope it.
> * Two of §C4's five allegations are **REFUTED**.
>
> The factual content of §A/§B/§C below is otherwise sound and still worth reading.

> ⚠ **THIS DOCUMENT IS A CLAIM SET, NOT A FACT SET.** Everything below is labelled ✅ VERIFIED (I ran
> it and read the output) or ⚠ CLAIMED (reported by an agent or inherited, not re-checked by me).
> **Audit before you plan.** The repo's own standing rule is that a handoff must be audited first, and
> this one is no exception — including the parts that flatter the work.

---

## THE GOAL

**Fully close the end-to-end SEMANTIC CORRECTNESS proof of the fixed parametric Gidney-2025 Shor's
algorithm, in a SPEC-DRIVEN approach.**

Not the schedule. Not the cost. Not "it lowers". **What the circuit computes**, on the frozen
parametric program, chained to factoring.

Finding gaps and hidden assumptions in the paper is **allowed and encouraged** — but whatever you
conclude must keep the paper's claims consistent with our proof and implementation. If the paper is
wrong, say so and prove it (there is precedent: `eq:max-infidelity` is FALSE and the repo proves the
correct constant). If our program is wrong, fix the program. Do not paper over a divergence.

## THE RULES (non-negotiable)

1. **Always try to REUSE an existing proof first.** This is a refactoring project. Four rounds running,
   the decisive object was already in the repo — a retired control, duplicated substitution
   infrastructure, `instantiate`'s definition, a whole lowering chain whose hypothesis had never been
   measured. **Assume the piece exists and go find it.**
2. **Clear abstraction boundaries.** Do not let a layer reach through another.
3. **Clear separation of proof obligations.** Each obligation named, owned, and dischargeable
   independently.
4. **NEVER CHEAT. VACUOUS PROOFS ARE NOT ALLOWED.** A true-but-empty theorem is worse than no theorem,
   because it stops the search. See "THE SEVEN SHAPES" below — every one of them was hit *in this repo*,
   most of them by me, and each produced a green `#verify_clean`.
5. **Fix the SPEC before proving.** If unsure whether a spec is right, test it NUMERICALLY first. Never
   amend a statement mid-proof — the failure becomes invisible afterwards, because the result is a true
   theorem.

## BUILD DISCIPLINE (hard constraints — a violation crashed this machine)

- **NEVER run two builds concurrently.** Orphaned `lean` workers accumulate; ~30 GB was reclaimed on
  2026-08-03 from a previous overlap.
- `LEAN_NUM_THREADS=2`.
- **Subagents are READ-ONLY and FORBIDDEN from running any build command.**
- Never pipe `lake build` through `head`.
- ⚠ The ROOT build is RED (pre-existing). A green sibling module proves nothing about the root.

---

## WHERE THE CHAIN BREAKS — the one thing to understand

```
frozen Circ ──expand/instantiate──> BaseCom ──???──> "computes a^x mod N" ──> factors N
                    ✅ CLOSED           ▲
                                        └── THE BREAK. This is your job.
```

Everything left of the arrow is closed (§A). Nothing to the right exists for Gidney-2025.

⚠ **And it is not a small gap.** Memory records `applyNatDefined = false` for all six shipped G25
objects — the classical value rail is *provably unavailable* there, not merely unproven. The density
column is diagonal-only (`dSem (CZ) = dSem skip` by `rfl`). **So closing this needs a different rail,
not more effort on the two that are blocked.** Read `g25-l5-step1-landed-and-real-remaining-gap` and
`g25-closure-distance-two-rail-split` before choosing an approach.

---

## §A — WHAT IS CLOSED (✅ VERIFIED this session, builds green)

| result | where |
|---|---|
| Call sites transport with **NO side conditions**, `.idx` args included — `instantiate` literalises arguments at the real `aenv` | `SignedInstantiateTransport.lean`; the pre-existing `beta_call_instantiate_toBaseCom` (`CircBaseComCongr.lean:633`) says the same — **reuse that one** |
| The frozen per-prime program **lowers to a real `BaseCom`, unconditionally** (∀ aenv/env/off/dim) | `SignedFuelDiscipline.expanded_gOnePrime_lowers` |
| `expand` at fuel **7** = maxRank+1 is call-free; at 6 it is not | same file |
| **0 of 125** frozen call sites can capture (`AvoidsB`) | `no_frozen_call_site_captures` |
| Resource count from the circuit, **two independent rails agree** | `SignedLoweredResource` + `SignedFeedForwardOrder.the_corrected_cost` — at `goodEnv`: `t=70, toff=10, cliff=161, rot=0, meas=26` |
| Feed-forward: all **three** divergence checks clean at non-degenerate params | `SignedFeedForwardOrder.all_three_feedforward_checks_are_clean` |
| **7 subtree-blind traversals repaired in source**; full chain rebuilt green, every `#guard` still passing | `Gidney2025Direct.lean:2818/2828/2836/2844/3437/3532`, `GidneyPrograms.lean:1955` |

## §B — THE STRUCTURAL BLOCKS (use these; do not re-invent)

**`LoweringCert`** (`SignedLoweringCert.lean`) — six fields, one per historic vacuity:

| defect | blocking field |
|---|---|
| `none = none` | `com` is a FIELD + `hLowers : … = some com` |
| `some cskip` | `hOps : 0 < comOps com` |
| `useq`-head / `≠ cskip` | `hOps` (a `useq` of `cskip`s has **0** ops) |
| `∃ u, embedU u` | `com` is a FIELD, not an existential |
| degenerate params | `hLoops : loopsRun … = true` |
| under-fuelled expansion | `hCallFree : … .hasCall = false` |

Two moves do the work: **the witness is a FIELD** (kills the ∃-hiding class outright) and
**non-triviality is a COUNT, not a SHAPE** (retires both `≠ cskip` and the `useq`-head test).
Inhabited by `cxCert` on a real frozen gadget.

**`foldAll`** (`SignedCircFold.lean`) — THE recursion over `Circ`, one arm per constructor, **no
catch-all**. A caller supplies only `LeafOps` and **never sees a recursive position**, so "skip this
subtree" is inexpressible and `.embed` offsets are threaded by the recursion.
`foldAll_is_total` proves it against an independent counter.
**→ NEVER hand-write a `Circ` recursion again. Instantiate `foldAll`.**

## §C — OPEN, RANKED

1. **THE CONTRACT GAP** — the goal. Nothing says the lowered `BaseCom` computes `a^x mod N`.
2. **`gOnePrime` FAILS `hLoops`** at both parameter sets tried. ⚠ **Do not weaken the field to make it
   pass.** Two readings, undistinguished: a structurally-empty loop (⇒ scope `hLoops` to the region a
   claim depends on) or a loop meant to run that doesn't (⇒ a real program defect). Locating it is a
   decidable search.
3. **⚠ CLAIMED, unverified — the `≠ cskip` twin at ★★★★★★.** `GE2021/IdealQFT/CertInstances.lean:335+`
   is reported to make the *same* argument the repo RETIRED at `Fold/ModExp.lean:445`. `comOps` is the
   ready replacement. **Verify before acting.**
4. **⚠ CLAIMED, unverified** — `none = none` "LOWERS" theorems at `GE2021/CallFactorsLower.lean:36-106`;
   empty-loop-vacuous invariants at `CircForRangeChannel.lean:88/151`; fuel-1 `instantiate` at
   `CallFactorsLower.lean:43+`; `lookupPPCalls` at `CascadeCircuitValue.lean:1099`.
5. **A three-rail transfer barrier** (✅ VERIFIED, `SignedSlotConvention.lean`): `runAt` does **not**
   shift a classical slot under `.embed`; `toBaseCom` and `flatC` **do**. Same program → slot **2** vs
   address **7**. Each rail is internally consistent; **numeric classical addresses are not
   transferable between rails**. I did NOT audit which theorems cross them.

---

## THE SEVEN SHAPES — every one hit in this repo, each passing `#verify_clean`

`#verify_clean` checks AXIOMS. **It cannot see vacuity.** These all elaborate green:

1. **`none = none`** — `toBaseCom` refuses `.call`/`.inv`/`.prim`; `.seq` propagates. An `Option`
   equation over a call-containing body says nothing.
2. **`some cskip`** — `toBaseCom` seeds every `forRange` fold at `some Com.cskip`; a zero-trip loop is
   the empty program. An `∃ c, … = some c` is satisfied by it.
3. **`useq` head / `≠ cskip`** — the head comes from the **fold seed**, so every non-empty loop has one
   whatever its body lowers to. The repo retired one of these already.
4. **`∃ u, … Com.embedU u`** — an identity `UCom` satisfies it.
5. **Offset-/subtree-blind traversal** — a `.embed` arm that drops the offset, or missing
   `.embed`/`forRange` arms falling to a catch-all. Found reporting **0 of 25** `Rz` gates.
6. **Degenerate parameters** — measuring at `bits = n = D = 1`, where loops don't run. This one bit me
   in a *diagnostic*, producing a spurious "defect" that vanished at `bits=3,n=3,D=2`.
7. **Fuel/argument confusion** — three different numbers look like bounds:
   `expand` fuel = **call depth** (`maxRank+1` works) · `instantiate` fuel = **structural depth**
   (per-constructor; still had calls at 24) · `costN? n` = **control depth** (`cost?` is `costN? 0`).

**The meta-lesson**: the fix for defect N is where defect N+1 hides. `none=none` → `some cskip` →
`useq` with no gates → `∃ u` unpinned → a *correct* check run at degenerate parameters. After
restating something to exclude a vacuity, **try to degenerate the new statement**. If you can't exhibit
the failure mode, you haven't controlled it.

---

## HOW TO WORK

- **Before proving anything**: grep for it. Then grep for the *statement shape*, not the name.
- **Before believing a number**: check the denominator. `g25Reach` is 41 gadgets and does **not**
  include the top level (`gOnePrime`/`gApproxModexp`/`gShor` are plain `Circ` defs, not `GadgetDef`s).
  A clean 0/N is evidence the denominator is wrong.
- **Before quoting a measurement**: check the parameters aren't degenerate.
- **Audit your own output before reporting.** Every defect in this thread was found that way, several
  in modules whose subject was avoiding exactly that defect.
- Prefer a **characterisation** (proving where a claim fails) over a one-sided claim. Proving the
  failure mode is what makes the positive half mean anything.
- `#guard` numbers you guess — the guard has caught wrong guesses repeatedly.
- No `decide` in real theorems; `#guard`/`rfl` are fine. `native_decide` is verifier-banned.

## FIRST MOVES

1. **Audit this document.** Re-run the ✅ claims; treat every ⚠ as unverified.
2. Read `MEMORY.md` — especially `g25-closure-distance-two-rail-split`,
   `g25-l5-step1-landed-and-real-remaining-gap`, `spec-must-carry-the-circuit-as-a-field`,
   `lowering-cert-blocks-six-vacuities`, `useq-head-is-not-nondegeneracy`.
3. Decide the **rail** for the contract gap before writing a line — the two obvious ones are blocked,
   and that decision is the whole architecture of the remaining work.
4. Whatever you build, make its obligations **fields of a certificate** (§B), so the next person cannot
   discharge them vacuously.
