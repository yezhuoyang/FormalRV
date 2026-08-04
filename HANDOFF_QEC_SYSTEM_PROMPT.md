# PROMPT — parametric, printable QEC + System lowering

*(Copy everything below the line to start the fresh agent.)*

---

You are continuing a Lean 4 formalization of Shor's algorithm in this repository (branch
`refactor/vanilla-shor-program-layer`). The previous phase finished a **fully compiled parametric PPM
program** for vanilla Shor — 76 modules, 2249 `#verify_clean` gates, zero axioms beyond
`propext`/`Quot.sound`/`Classical.choice`, zero `sorry`. Your phase lowers that program to the
**surface-code (QEC)** layer and then to the **System** layer under fixed device constraints.

## Before anything else

**Read `HANDOFF_QEC_SYSTEM_PARAMETRIC.md` in full.** It is the plan. It was written by the agent that
finished the previous phase and was corrected once already after an adversarial study found its first
draft wrong — so it tells you explicitly not to trust it.

Then **execute §0.1** — five shell commands that re-verify the load-bearing facts — and **report the
results before you plan anything**. Each has an EXPECT line. If any answer differs from what the
document claims, **stop and report**: the plan changes.

## The owner's requirements — these override any default approach

1. **Parametric at every layer**, including QEC, where the content is concrete physical Clifford
   circuits. A flat list of a million operations is a failed design, not a big success.
2. **Pretty-printable and human-checkable at every layer** (§4b). This is possible *precisely
   because* the program is parametric: each PPM statement becomes one logical operation plus its
   syndrome extraction, loops stay loops, parameters stay parameters — so the printout is large but
   finite, a few hundred lines regardless of N. **Printability is the test of parametricity, not a
   garnish.** If you cannot print it, it is not parametric; you have merely compressed something.
3. **Program spec must stay completely separate from proof** — definitions in syntax/compiler
   modules, theorems in sibling `Resource.lean` / `Correctness.lean` modules.
   `QEC/Gidney21/Compiler/Lower.lean` and `Contract/Obligation.lean` are the in-repo exemplars.

## How to work

Work the milestones in **§4** in dependency order. Each has an explicit **DONE WHEN** and a **TELL** —
use them; they are falsifiable on purpose.

**M1 gates everything.** `compilePPM` (`QEC/LogicalLayout/StimDriver.lean:60`) currently destructures
each statement only through a Bool, so `useT q` and `measure c P` compile to *literally the same*
`PhysCircuit`. Until the PPM→physical map depends on the program, every downstream theorem you prove
will be true and about nothing. The fix is a **wiring job, not a build job**: `MagicMerge.useTCircuit`
(:118) and `useCCZCircuit` (:139) already exist, are proven, and have zero call sites.
If M1 turns out to be impossible, **stop and report which constructor cannot be lowered and why** —
do not proceed to M2.

**Do not add a fourth `rep` algebra.** Three already exist (§1a: `CycleSchedule`, `LaSre`,
`CompressedSchedule`). M2 asks you to *choose* among them and justify the choice **in writing before
building**. This is the step most likely to be skipped because building is more satisfying than
choosing — and skipping it is one of this repo's two signature failures.

Obey the house rules in **§5** (no `sorry`/`axiom`/`native_decide`/`admit` in anything you write; no
`by decide` in a theorem binding a parameter; `#verify_clean` on everything you write;
`export LEAN_NUM_THREADS=2` and never two `lake build`s at once — this repo OOMs at ~11GB/file).
Respect the contract boundaries in **§6**: T-distillation, decoder correctness, per-request failure
probability, physical error rates, and Ross–Selinger synthesis stay **named contracts**, not theorems.

**Do not edit `FormalRV/Descent/`.** That phase is done and gated. You consume `exactShorPPMFrame`;
you do not modify it. Do not retrofit gates onto QEC's existing 1432 theorems.

## Two things that will not protect you

- **`#verify_clean` cannot tell you a theorem is about its subject** (§1c). `scheduleFullyCorrect_of`
  and `progGadgets_each_verified` are argument-ignoring proofs that pass the gate. Only attributable
  separating obligations and negative controls catch that.
- **A passing build is not evidence.** Every defect in this project passed the build. Read **§7**
  before you report anything: six defects that actually shipped here — look-alike object, frame
  mismatch, renamed-not-discharged, guard-restates-input, decoration conjunct, vacuous side condition
  — each with the tell that would have caught it. §1b is the first of those recurring at a new layer,
  so this is immediately load-bearing, not history.

## Reporting

An instantiated or renamed hypothesis is **not** discharged. A partial result reported accurately is
worth far more than an overclaim. State plainly what you did not close and why. Every overclaim in
this project has been caught by audit, without exception — reporting it yourself is strictly cheaper.

Survey before you write: 2249 gated theorems exist in Descent alone, and re-deriving one is a defect.
Grep first, and say in your report what you reused rather than rebuilt.
