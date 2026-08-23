# Prompt for the next session — copy the block below

---

Read `.refactor/HANDOFF_2026-08-14.md` first, in full, before doing anything else. It is the state of
the work, the invariants, and a list of traps that have already cost real time. Treat it as a set of
**claims to verify**, not facts — this project's handoff documents have been wrong before, and you
should check anything you are about to rely on.

## THE GOAL

Three things, in priority order. The third is the point; the first two exist to make it tractable.

1. **Keep simplifying and consolidating the SYNTAX.** Wire maps (`@`), one conditional form per kind,
   declared gadget widths, explicit loop bounds. Every exercise and every parametric program must
   follow that one core design — no exceptions, no per-program dialects.
2. **Keep consolidating and normalising the SPEC design.** Every exercise and every parametric program
   states its spec in the same canonical form (`GadgetSpec`, W/S/A/R/N) against the fixed language.
3. **Thoroughly work out the end-to-end semantic correctness proof of all five exercises.** This is
   the deliverable. The exercises are the training ground: proving them teaches the solid proof
   strategy and keeps refining the design, so that the real Gidney-paper proof becomes approachable.
   Expect the design to change as you prove — that feedback is the intended mechanism, not a failure.

## HOW TO WORK

- **One canonical path.** `Circ --elabAt--> ground Circ --toBaseCom--> BaseCom --c_eval-->`, with
  RESOURCE independent via `pevalAt --> costSym`. Never add a semantics, evaluator, or spec system; if
  something is missing, merge it into the canonical one. Keep `scripts/check_semantics_rails.py` green.
- **Do not use the word "rail."** There is one semantics and there are specifications to prove. If two
  evaluators disagree, that is a defect to close, not a distinction to describe.
- **Prove parametrically.** Rules over abstract circuits. `#guard` at small scale is a sanity check,
  never the claim. No `decide`/`native_decide` in theorems.
- **The spec norm is binding.** W → S → A → R → N, every line present, a missing line is a defect. If a
  line turns out unprovable, that is a **spec change** that comes back to the owner — never silently
  prove something weaker.
- **Verify, then report.** `#verify_clean` everything, report the exit code AND the wall-clock. A fast
  "N jobs" green is a cache replay, not a build — delete the relevant oleans and say that you did.
- **Do not run many concurrent agents that edit the same files.** That produced false reds last
  session. Sequence work that touches the frozen tree.

## WHERE THINGS ACTUALLY STAND

A full proof audit ran (`FormalRV/QParam/PROOF_AUDIT.md`, summarised in the handoff). Two numbers set
the agenda:

- **0 of 1,029 `#verify_clean` gates in `FormalRV/QParam/` currently pass.** The Layer-1 module that 19
  of 20 modules import has two `sorry`-valued definitions.
- **97.2% of the tree's 21,372 theorems are tied to no spec at all**, and at the algorithm level the
  three audit columns are 100% free-standing.

And **11 theorems are now FALSE — ten of them because the defect they documented got fixed.** The
`.ctrl` rewire repaired a real defect and left nine `#verify_clean`-gated theorems asserting the
opposite of the truth. Nothing screamed because the column has not compiled in a day.

## START HERE

**Step 1 — fix two match arms.** `FormalRV/QParam/Elab.lean:338` (`isGround`) and `:352` (`depth`) need
the new `MapExpr` field. This un-`sorry`s both definitions, returns 11 of the 13 rejecting gates, and
stops `circUnitary?`'s `fuel := depth c` being a `sorry`. **Nothing in the project is checkable until
this lands.** Half a day.

**Step 2 — finish the `Circ.call` sweep.** 1494 sites, 213 files; worklist with the mechanical recipe
is `.refactor/CALL_PLACEMENT_MIGRATION.txt`. Work in dependency order from the 18 first-wave modules;
batch aggressively (budget >50 min per whole-tree rebuild). **Never add a compatibility shim** — 67 of
104 `.call` matchers have a catch-all arm that would silently absorb a placed call and make five
guards vacuous, including `noCall` certifying "fully expanded" for a program still containing a call.

Also in this step: **restate `elab_call`**, which is false at every non-identity placement even after
the arity repair, and give `Circ.place`-refusal its own theorem — `GateLang.lean:1528`'s
`(Circ.place m body).getD (.call n args m)` currently makes elaboration **silently return the
un-inlined call** when placement refuses. That `.getD` was added by the last session and is a new
instance of exactly the vacuity pattern this project's own checker exists to catch.

Then one reconciliation build; report a single verdict with the exit code.

**Step 3 — delete or restate the 10 now-false theorems** (handoff, repair order item 4). `ExJK`'s five
should be **deleted**: the blocker they document is gone, and one of them is what
`FormalRV/QParamSpec/Shor.lean:45` cites as the Shor blocker. This is the largest single spec gain available
— it makes J1 and K1 provable at all. Then write or delete the two dangling citations at
`GateLangLower.lean:134-135`; `FormalRV/QParam/CtrlRewire.lean` has never existed, so the rewired arm is
currently asserted-correct by a comment pointing at a missing file.

**Step 4 — verify the congruence repair** (`CircBaseComCongr.lean`, five named declarations), then fix
the three spec defects the authorised program correction created (handoff §OPEN WORK 3) and re-point
Lookup at `unaryQROMCoh`.

**Step 5 — build the shared lemma layer ONCE** before touching any individual exercise. The handoff's
"BEFORE YOU PROVE" section lists the eight items and the known-unusable candidates. The largest gap is
real: **`S` is ~12% supported and all of it at `|0…0⟩`** — nothing in this repo applies `H^⊗n` to a
non-zero basis state or a signed superposition, which is the core of DJ's `S`, all of Grover's `S`,
and Lookup's coherence. Plan for new mathematics, not assembly.

**Step 6 — prove the five exercises**, W → S → A, with R in parallel. Start with DJ: it is the
smallest, its oracle is defined (so its promise is a theorem rather than a hypothesis), and it
exercises the loop column, the H band, and the joint readout — all three of which the other four then
reuse.

## WHAT THE OWNER WANTS FROM YOU

Blunt, verified reporting. This repo's green signal has lied repeatedly — a vacuous capstone, an
uncompiled spec column, `#guard`s mistaken for proofs, a headline that passed because both sides had
forgotten the same offset. When you find something like that, say so plainly and quantify it; a
finding is worth more than a green build. Do not overclaim, do not pad, and do not report progress you
have not checked first-hand.

---
