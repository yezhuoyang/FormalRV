# HANDOFF — closing the end-to-end semantic correctness proof of the parametric Gidney-2025 program

## YOUR GOAL

Close an **end-to-end semantic correctness proof of Shor's algorithm as described in Gidney 2025
(arXiv:2505.15917), on the FIXED PARAMETRIC PROGRAM** — the frozen `Circ` AST in
`FormalRV/Shor/Program/Gidney2025Direct.lean` (environment `envD`, top gadget `gShor`).

Circuit-independent mathematics stated in the paper — Ekerå–Håstad, Ekerå-2023 Thm 1, the
post-processing — **may be assumed as named facts**. The quantum circuit's semantics may not.

---

## ⚠ START HERE, AND DO NOT SKIP IT

**`FormalRV/Shor/Program/Gidney2025Backbone.lean` is the single entry point.** It states, for every
stage of the program, what the stage is FOR, what must hold entering, what must hold leaving, and
what is owed. It is prose-first and written for someone who has never seen the codebase.

**Read it before writing a single tactic.** The reason is not politeness — it is that this program
is dense with symbols whose motivation is invisible from the code and obvious from the paper. Some
examples that changed how the specs were written:

* the compression stage is one wire wider on one side than the other because **the borrow IS the
  comparison** — no comparator is ever built;
* the exponentiation uses two registers that swap because **a partial product cannot be updated in
  place**;
* the adder's reverse sweep is nearly free because **an AND ancilla can be uncomputed by
  measurement** rather than by another Toffoli — the single idea the whole cost model rests on;
* the accumulator is measured **in full, with a mask**, because truncating would force the modular
  exponentiation to be run backwards, doubling the dominant cost;
* the uncompute's second pass guards on an **XOR** because that XOR *is* the paper's fifth
  optimization — dropping it does not weaken a guard, it drops the forward loop's entire deferred
  phase debt.

**Everything in this program is designed with a purpose, and the purpose is nearly always in the
paper.** The paper is vendored at `Library/2505.15917/source/main.tex`, with its reference
implementation at `.../assets/gen/detailed_example_code.py` (this is what every `py:NNN` citation
in the repo means). When you cannot find a reason, say so in the spec rather than inventing one.

---

## THE METHOD — spec first, then proof

1. **Fix the specification before proving anything.** If an entry in the backbone is wrong, argue
   with the entry first. A proof of a wrong spec is worse than no proof.
2. **Every limb owes TWO arrows, graded separately:**
   * **(1) circuit → model** — the frozen gadget computes the reference model;
   * **(2) model → purpose** — the model is the quantity the author wanted.
   ⚠ Arrow (1) alone proves nothing about Shor's algorithm. "The circuit agrees with a model I
   wrote to match the circuit" is the same emptiness as "the output is whatever the semantics
   computes", with one extra step. The backbone's §9 grades the two in separate columns for
   exactly this reason.
3. **Get numerical confidence before a hard proof.** Write the arithmetic in Python, or use
   `#guard` at small parameters, and check the statement is even true before formalising it. This
   session refuted two proposed repairs numerically before touching Lean, and caught one of its own
   simulations being wrong (it had omitted that a measure-and-reset RESETS).
4. **Reuse.** Before proving anything, grep for prior art. This repo has a large amount of
   machinery — a pair rail, a measured fragment, loop-lifting kits, value models for every loop.
   Several times this session a "new" lemma turned out to duplicate an existing one, and the right
   move was to generalise the existing one rather than add a near-duplicate.
5. **Anti-vacuity is not optional.** For every obligation ask: *can this fail?* Then try to make it
   fail. If it cannot, it is not pulling its weight. And for anything whose only effect is a PHASE,
   the control must be on the EMITTED GATES — value-level agreement is not evidence about phases.
   This codebase has twice certified an exact identity that changed nothing.

---

## ★★ THE ONE BLOCKER EVERYTHING SITS ON

Four of the six per-prime limbs — the dlog accumulation, the exponentiation, the accumulation, and
the uncompute — **acquire superposition**. The bit-value semantics is blind to that by
construction, so **no value theorem is admissible for any of them**, and that is machine-checked,
not a matter of effort. Every remaining row of the ledger funnels through the same missing object.

⇒ **The remaining work is not arithmetic. It is building a semantics that carries phase through
measurement, feed-forward, and calls.** Until that exists, arrow (1) for those four limbs cannot
even be *stated*.

What already exists toward it, and should be reused rather than rebuilt:
* a full density-matrix semantics, and a channel column proved ∀-layout for the per-prime body;
* a pair rail — but its coherence factor is EXISTENTIAL, and making it NAMED is the open piece;
* a two-semantics bridge that proves exactly where the value and channel columns agree (the release
  cells) and where they diverge (feed-forward), with the divergence witness exhibited;
* a superposition lemma reaching the frozen top level — but its branch family is existentially
  bound, so nothing can be projected out of it.

---

## WHERE THINGS STAND

**Tree state.** Green apart from `Shor/Program/GE2021QCLA.lean`, which is another workstream's file
and was red before this session. ~15,500 verifier ACCEPTS, zero `sorry` in the tracked tree.

⚠ **`sorry`-free is not proved.** The last `sorry` removed this session was a lemma whose conclusion
was its own hypothesis; closing it proved nothing, and the file says so.

**Landed this session:**
* the Clean end-to-end chain factored off its `RealModexp` oracle — the overlap-deficit bound is
  now reached from an output family alone, with no `Gate` in any binder;
* the missing input loader for the frozen program (it manufactures its seed rather than receiving
  one), with injectivity in the seed;
* a spec record that a program edit can actually falsify (the arithmetic instance record cannot);
* **four paper-faithfulness defects repaired**, each with the paper quoted:
  - a comparator flag released in the Z basis where the paper's operation is a phase — fixed by
    reordering so the phase lands between two copies of the same CNOT, at a cost of exactly one
    measurement and zero Toffoli;
  - a windowed address copy that over-read the exponent register at the paper's own parameters —
    fixed by truncating to the paper's ceiling relation;
  - the spec field that demanded exact tiling, which is FALSE at the paper's headline row and made
    the record unable to describe RSA-2048 — replaced by the paper's ceiling relation with
    refutations on both sides;
  - the missing XOR guard in the uncompute's second pass — the record it needs costs zero qubits,
    which the earlier analysis had mis-priced as a layout change.
* the specification backbone itself, reviewed by six agents and rewritten against their findings.

**What the review found, and what it means for you.** The backbone's first draft specified 8 of 46
reachable gadgets and contained two self-contradictions. The rewrite covers all of them. But the
deeper finding stands: **the ledger is not a proof backlog, it is a specification** — and most of
arrow (2) is untouched everywhere.

**Standing gaps, in priority order:**
1. the phase-carrying semantics (above) — everything else is downstream;
2. **the phase ledger**: every deferred phase must be paid EXACTLY ONCE, globally. Nothing tracks
   this today. Paying twice is as wrong as never paying, and neither is visible to a value check;
3. the arithmetic instance record has 39 fields and **not one names a circuit**, so no field of it
   can be falsified by editing the program;
4. the five deviation bounds are **assumed everywhere, at every object** — including in the
   existing end-to-end theorem. They are the paper's Assumption 2; assuming them is defensible, but
   it should be a stated decision;
5. the spec-side readout still sums a term that ignores the prime index, so it computes |P| copies
   of one prime's contribution. The frozen program is correct; the SPEC is wrong. The defect is
   proved and gated in the build. Repairing it is a ~97-site retype and a retype alone does not fix
   it — the table's type must gain a prime index or the degeneracy returns.

---

## ⚠ HAZARDS THAT HAVE BITTEN — read these before editing the program

* **Gadget calls bind parameters POSITIONALLY and the raw constructor does not check arity.**
  Adding a parameter does not break call sites; it silently mis-binds every later argument and the
  program builds green while describing a different circuit. The shipped instantiation route DOES
  guard this; raw calls in audit files do not. It bit twice this session.
* **An unbound variable evaluates to ZERO, silently.** A width computed from a missing parameter
  collapses to 0, the gadget emits nothing, and the cost DROPS — which reads as a saving. Check
  that every environment binds what your gadget reads. This bit three times.
* **The toy configuration tiles exactly**, so windowing defects are invisible there. Any windowing
  spec needs a non-tiling witness.
* **Theorems named after a count go stale silently.** Prefer a `#guard` with an attributable
  control over a name that embeds the number.
* **Prose in this repo is a claim, not evidence.** Several comments cite the paper for things the
  paper does not say; two were corrected this session, both copied from our own earlier comments.

## BUILD DISCIPLINE

One `lake build` at a time, `LEAN_NUM_THREADS=2`, never piped through `head`. Another session may
hold the tree — the idle baseline is 2 `lake.exe` processes; more than that means someone is
building, so wait rather than run concurrently (concurrent builds produce convincing phantom
missing-`.olean` errors). The LSP goes stale after a dependency rebuild; **the build is the
arbiter**. And zero errors ≠ verified: confirm new theorem names actually appear in the ACCEPTS
list.

---

## SUGGESTED FIRST MOVES

1. Read the backbone end to end. Then read the paper's §"Arithmetic Optimizations" and the code
   conventions around the vent — they explain more of the program's shape than any comment does.
2. Pick ONE limb and try to state arrow (2) for it — the model→purpose direction. You will
   immediately meet the real question: which semantics can even express it.
3. Do not start with the four superposition-acquiring limbs. Start with what a value rail can
   carry, and let that tell you exactly what the phase-carrying rail must add.
4. Whatever you close, close it with an attributable control and check it appears in ACCEPTS.
