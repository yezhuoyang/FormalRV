# Prompt for the next agent — Gidney 2025 end-to-end semantic correctness

Paste everything below the line.

---

You are continuing a Lean 4 formalization in `c:\Users\yezhu\Documents\FormalRV`, branch
`refactor/vanilla-shor-program-layer`. Goal: **a real end-to-end semantic-correctness theorem for the
frozen Gidney 2025 program** (arXiv 2505.15917) — not a model of it, not a transcription with a
caveat, the actual fixed AST in `FormalRV/Shor/Program/Gidney2025Direct.lean`.

## READ FIRST, IN THIS ORDER

1. `PLAN_G25_END_TO_END.md` — the plan. **Do its §0 verification block before planning anything.**
   It is five minutes and no build. ⚠ It is a CLAIM SET. If a claim disagrees with the source, the
   source wins and you say so.
2. `MEMORY.md` in the memory directory, then the notes it links for G25.
3. `FormalRV/Shor/ProgramAdapters/Gidney2025/Direct/DensityParametric.lean` §§13e, 14, 21, 22 and
   `DensityStepChannels.lean` §§7, 11, 12, 13 — these carry the PROVED NEGATIVE results that bound
   the problem. Do not re-litigate them; they are theorems.

## WHAT IS ALREADY DONE (370 `#verify_clean`, 0 `sorry`, 0 `native_decide`)

A complete density-channel column for the frozen program: `dFrag` (syntactic fragment), `dSafe`
(wire conditions, ∀ layout), and `dFrag_channel_dSem`, giving
`c_eval C (pureOf f) = pureOf (dSem … f)` for every gadget, every one of the six loops, and the whole
per-prime modexp body `gOnePrime` — with a satisfiability witness at a `Valid` config (`cfgPP`).

And four PROVED results that tell you where NOT to go:
* `applyNatDefined = false` for every G25 object ⇒ the `Represents`/`applyNat` rail is unavailable.
* `gApproxModexp_not_in_fragment` ⇒ the top level is outside the diagonal fragment (`scatter` band).
* `dSem_cannot_see_phase` ⇒ the diagonal column is blind to phase.
* `runAt_conflates_mx_and_mz` ⇒ the bit-value rail cannot express X-basis release.

## THE KEY INSIGHT — do not repeat the earlier mistake

An earlier conclusion, *"semantic correctness needs a rail that doesn't exist"*, was **wrong**.
`c_eval` (`Core/DensitySem.lean:36`) is already a FULL quantum semantics — `embedU` conjugates by a
unitary, and `meas n c₁ c₂` sums BOTH projected branches, so Born probabilities are traces. And
`lowerReady_sound` (`CircBaseComBridge.lean:409`) proves the lowering succeeds UNCONDITIONALLY for
the whole program, scatter band included.

⇒ The semantics and the lowering exist. **The gap is value and probability reasoning on top of
them** — layer L3 in the plan. Build there. `runAt` is not on the critical path.

## YOUR TASK

Execute the milestones in `PLAN_G25_END_TO_END.md` §4, starting at **M0**.

⚠ **READ "REVISION 1" AT THE TOP OF THE PLAN FIRST.** A sweep invalidated the first draft's M5/M6.
Five corrections, all but two verified in source:

* **G25 is EKERÅ–HÅSTAD, not textbook order finding** (`gShor` has two exponent registers `mx`/`my`
  and two `gQftMeasure` readouts). Do **not** weld to `MeasuredQPE`'s κ/(log₂N)⁴ order-finding
  bound — that would prove the frozen program equals a circuit it isn't. Target the EH analysis,
  which is circuit-free, so the weld is ONE transfer lemma.
* `FormalRV/Arithmetic/` contains **zero** files mentioning `gidneyAddNoCarry`, `gidneyModAddSub`,
  `lookupPP`, `gidneyCompare`. The arithmetic for G25's real gadgets does not exist ⇒ M2 is the
  long pole. `gidneyModAddRegMeasured_correct` is the **Z-basis** baseline; citing it for the
  shipped X-basis gadget overclaims across the release seam.
* Proved X-basis release machinery DOES exist (`measBitUncompute_perfect`,
  `measWordUncompute_perfect`, `measANDUncompute_perfect`) ⇒ M3 is an identification, not a build.
* `no_densitySeam_at_raw_call` proves the seam is **unsatisfiable at a raw `Circ.call`**. State
  everything at `Circ.instantiate`/`Circ.expand`.
* There is a **second, disjoint G25 column** in `Audit/Gidney2025/` with an EH-shaped ledger about a
  *coherent* oracle, unconnected to the frozen program.

**Your first half hour is M0's three verifications** — are that ledger's assumptions `hnw`/`hA2`
genuinely uninhabited; does `measBitUncompute_perfect` match G25's `mxCell`; what exactly is the one
EH transfer lemma. **Those three answers decide whether this is a six-milestone build or a much
shorter weld between the two existing columns.** Report them before writing any proof.

## DESIGN AND REFACTORING PRINCIPLES — these override convenience

* **Clear abstraction boundary.** Each layer states its own obligation and discharges it against the
  layer below. When a bridge is missing, build the bridge; never smuggle the lower layer's details
  upward.
* **Separation of proof obligation.** A theorem takes its obligation as a hypothesis; a *separate*
  `_of_valid` / `_of_bands` theorem discharges it from the spec. For big forwarding bundles use
  `apply …; all_goals assumption` — it matches by type and cannot drift the way positional
  application does.
* **Program separate from proof.** Never edit the frozen program to make a proof go through. Anchor
  every adapter object with a `_factors`/`_shape` equation proved by `rfl`. That `rfl` is the only
  thing that checks your transcription — it caught a real semantic error this session.
* **No cheating.** No `native_decide`; no `decide` in real theorems (`#guard`/`rfl` are fine); no
  `sorry`; `#verify_clean` on every theorem. An unbounded `∀` whose index outruns the object is
  vacuous while passing the gate — including via an additive offset. **State the non-vacuity witness
  and an attributable negative control in the SAME increment**; in this session, writing the witness
  is what uncovered a real spec gap (`cfg3`/`cfg4` cannot co-describe one prime).
* **Reuse as much as possible.** Grep for the STATEMENT SHAPE, never the name you would have chosen,
  and **report which greps you ran** — "it does not exist" is a claim that needs evidence. Reuse the
  proof SKELETON too, not just lemmas. `Descent/FactoringBridge.lean` and `Descent/FamBridgeProof`
  are a finished instance of exactly this weld for a different circuit family: read them before M3
  and M5.

## OPERATING RULES

* **Measure, don't infer.** `#eval`/`#guard` on the actual inlined object. Fuel is `g25Rank + 1` —
  read the table in `Inline.lean`, don't guess. Re-measure after every change.
* **Build discipline (hard).** LSP for local edits; build only to cross a module boundary. **Never
  overlap two builds** — a concurrent build once leaked 44 GB and crashed this machine.
  `LEAN_NUM_THREADS=2`. Subagents are read-only and forbidden from building. Exit 127/143 with zero
  logged errors is a resource kill, not a compile failure. Don't commit unless asked.
* **Report a per-level status table every turn**, with (theorems proved, distinct consumers). Only
  machine-checked facts. Never label a level closed on partial evidence. If you must stop short,
  say exactly what is left and why.
* **Honesty over headline.** If a link needs mathematics not in this repo, say so plainly and prove
  the boundary instead — a machine-checked impossibility result is worth more than a green theorem
  that says nothing. Do not call anything "end-to-end semantic correctness" unless it asserts a
  factoring/period-finding outcome with a probability bound on the FROZEN program.
