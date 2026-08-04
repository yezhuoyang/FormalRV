# Prompt for the next agent — finish the GE2021 refactor

Copy everything below the line into a fresh session.

---

You are finishing a refactor of the **Gidney–Ekerå 2021** (arXiv:1905.09749) proof onto this repo's
Contract obligation hierarchy. Work only on GE2021; Gidney-2025 is out of scope.

**Your task is the WHOLE refactor, not one milestone.** `HANDOFF_GE2021_PLAN.md` §6 lists 21 numbered
work items in four dependency tiers. Work them top-down until they are done or until you hit
something §6 marks as genuinely new proof and you have run out of transplants. Do not stop after the
first item and report success — report progress against the whole list.

## Read first, in this order

1. **`HANDOFF_GE2021_PLAN.md` in full.** Its §3 is a **reuse map**: for every gadget × obligation it
   names the existing theorem, with `file:line`, its scope (∀-parameter vs one configuration),
   whether it is in the build's import closure, and the adaptation required. Rows marked ⚠ were
   corrected by an adversarial check — the correction is what is written, not the original mapping.
   §4 gives the one best module to copy per obligation column. §6 is your work list.
2. `FormalRV/Contract/README.md` — authoritative for the tier hierarchy and the obligation
   vocabulary.
3. `HANDOFF_GE2021_REFACTOR.md` — design rationale and session history.

**Before you price any task, look it up in §3.** Before you conclude something needs new mathematics,
look it up in §3 and §7 (orphaned-but-useful — ~500 lines of finished runway value proofs sit outside
the build and must be imported, not rewritten). §7's GHOSTS list names declarations that docstrings
prescribe and that **do not exist** (`expandAt`, `confinedIn_of_confinedTo`, `multiplyAddAt_value`);
do not plan around them.

## The rule that matters more than any other

**Almost everything already exists. Your job is to TRANSPLANT proofs onto a better design, not to
invent them.** The previous session broke this four times and lost hours each time:

- started a `∀ fuel, 6d+5 ≤ fuel` induction for the QROM's Toffoli count — `toffoli_unaryQROMAt`
  already proved it ∀ `d`;
- built an `instantiate`-unfolding layer and a substitution bridge for composition — `Runway/Cost.lean`
  composes with `expand` + `rfl` and needs neither;
- was about to re-derive `gRunwayAdd`'s cost, which was already proved in the same directory;
- relayed a subagent's "cost is provably dead" and "the measured fragment has no semantics" without
  checking. **Both were false** and the user caught them, not the agent.

So: treat "this needs new mathematics" and "X is impossible" as claims requiring evidence — including
when a subagent says them. A subagent reporting the outcome of *one* proof strategy has told you
about that strategy, not about the problem.

## The design principle you must preserve

**One obligation per module. Never mix.** Wiring/well-typedness, ancilla reuse, resource, semantics,
and cross-IR each get their own file, so each can be proved, reviewed and reused independently.
`scripts/check_layering.py` enforces this: a module's tier is derived from its **name**
(`*/Bodies.lean`, `*/Cost.lean`, `*/Layout.lean` → SYNTAX; `*/Functional.lean`, `*/Workspace.lean`
→ CERTIFICATE; `*/Witness.lean` → COMPOSITION), and an unlisted upward import **fails the build**.
It has already caught two real drifts. Name files accordingly and run it after every new file.

## Method

- **Measure before proving.** `#eval` the quantity at several parameters and check it against the
  closed form *before* writing the theorem. This has caught a real edge case every single time —
  `powerProduct`'s footprint escapes its block at `k = 0`, which is why its theorem carries `1 ≤ k`.
- **Anchor every body to the shipped program by `rfl`** (`ppBody_is_library`, `rwAdder_eq`,
  `unlkAt_is_expansion`). A transcribed copy that drifts is worse than no certificate.
- **Anti-vacuity.** A count of zero, an empty footprint, or a theorem whose hypotheses are jointly
  contradictory proves nothing, and `#verify_clean` cannot see any of it — this repo has shipped a
  vacuous flagship theorem before. Pair every claim with a non-degeneracy fact, as
  `progLive_toffoli_nonzero`, `tbar_nondegenerate` and `gRunwayAdd_nonidentity` do.
- **The `.call` trap** (plan §8.1, and the first row of §3's Arm A). An unexpanded `Circ.call`
  contributes **zero wires and no cost**. Every fold theorem must be about an expanded or
  instantiated term **paired with a `hasCall = false` obligation**, or it is a true theorem about the
  identity circuit. Plan §8 has eight more traps; each cost the previous session real time.
- **Parallelise where §6 says you can** — item 7 (Arm-C readout) is independent of items 1–6.

## Environment

- `LEAN_NUM_THREADS=2 lake build FormalRV.Shor.ProgramAdapters` — **never two builds at once**
  (8 GB/worker; this machine has OOM'd twice).
- Iterate with `lake env lean <scratch.lean>` on a scratch file, not full builds.
- Before claiming any item done: `python scripts/check_layering.py`, `check_closure.py`,
  `check_claims.py` — all three must exit 0 — and `grep -rn "sorry" ` your new files.
- `git add` every new file. **Do not commit.** `FormalRV.lean` is the build root and untracked
  imports have broken CI three times.
- Use `Write`/`Edit` for multi-line file edits. Shell heredocs lose to escaping on content with mixed
  quotes, backticks and Unicode — the previous session lost four attempts that way.

## Reporting

Say what is proved and what is not, in those words.

- A `#guard` that passes is an evaluator check, not a proof.
- A build that succeeds with a `sorry` is **not** a pass — `sorry` only warns. `#verify_clean` is the
  signal.
- **Do not describe the completed work list as an end-to-end Shor correctness proof.** Plan §10 states
  exactly what it does not give you: no composite semantics, no exponent-arm semantics, and the
  paper's own Assumption 1 (`EHNoWrap`) and Assumption 2 still named hypotheses. Plan §9 lists three
  object defects — including that the shipped `phaseupPP` is **Gidney-2025's** construction and GE2021
  contains no phaseup at all — which no amount of proof fixes.
