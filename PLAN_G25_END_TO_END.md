# Gidney 2025 — plan to a real end-to-end semantic-correctness theorem

> ## ⚠⚠⚠ REVISION 1 — READ BEFORE ANYTHING ELSE
>
> A repo-wide sweep landed after the first draft and **invalidated M5/M6 of it**. Four corrections,
> each VERIFIED in source by me, not taken from the sweep:
>
> **C1 — G25 IS EKERÅ–HÅSTAD, NOT TEXTBOOK ORDER FINDING.** `gShor`
> (`Gidney2025Direct.lean:2797`) has TWO exponent registers `mx`/`my` and TWO `gQftMeasure` readouts
> over a shared gradient; its own docstring says *"Ekerå–Håstad's TWO registers"*.
> ⇒ **M5/M6 must NOT target `MeasuredQPE.factoringSuccessProbDensity` /
> `exactShorPPMFrame_factors_N` / the `κ/(log₂N)⁴` bound.** Those are order-finding. Welding G25 to
> them proves the frozen program equals a circuit it is not — the "rule aimed at the wrong shape at
> the use site" failure. **Retarget at the EH analysis** (`eh_multiSeparating_success_ge`,
> `ehGate_per_run_ge_eighth`, `ehMultiRecover_eq_d`), which is CIRCUIT-FREE — so success-on-our-
> circuit costs ONE transfer lemma, not a rebuild. Keep the order-finding capstone only as a
> *shape* template (three-tier + witness discipline).
>
> **C2 — M0's BIGGEST UNKNOWN IS ALREADY ANSWERED, BADLY.** `FormalRV/Arithmetic/` contains
> **ZERO** files mentioning `gidneyAddNoCarry`, `gidneyModAddSub`, `lookupPP` or `gidneyCompare`
> (verified: `grep -rl` → 0, 0, 0, 0). The arithmetic correctness for G25's actual gadgets **does
> not exist**. ⇒ M2 is confirmed as the long pole. Do not budget it as assembly.
> ⚠ `gidneyModAddRegMeasured_correct` exists but is the **Z-basis carry-keeping baseline**, not the
> shipped split X-basis gadget — quoting it for `gidneyModAddSub` overclaims across the release seam.
> ⚠ `cxCascade` is a NAME COLLISION between columns; check which one you are citing.
>
> **C3 — M3 IS MUCH LESS RISKY THAN I SAID.** Proved X-basis release machinery EXISTS:
> `measANDUncompute_perfect` (`Shor/MeasuredANDUncompute.lean:244`), `measBitUncompute_perfect` and
> `measWordUncompute_perfect` (`Shor/MeasuredLookupUncompute.lean:207,242`). ⇒ M3's obligation is an
> **identification** (`mxCell`'s channel ≡ `measBitUncompute`, vent ≡ the fixup), not a build.
> ⚠ UNVERIFIED BY ME: that these apply to G25's cell shape. Confirm before budgeting.
>
> **C4 — A NEW HARD CONSTRAINT.** `no_densitySeam_at_raw_call` (`CircProgramSeam.lean:413`) proves
> the density seam is **unsatisfiable at a raw `Circ.call`**. Every G25 gadget is a call. ⇒ State
> every seam/lowering/channel obligation at `Circ.instantiate`/`Circ.expand`, never at a raw call.
>
> **C5 — THERE IS A SECOND, DISJOINT G25 COLUMN.** `Audit/Gidney2025/` carries an EH-shaped ledger
> (`gidney25_coherentOracle_claim2_ledger_unified`) about a *coherent* `Gate` oracle, **not** the
> frozen measured `Circ`. No theorem connects the two columns (`toBaseCom` appears in 0 files under
> `Audit/Gidney2025/`). ⚠ The sweep reports its assumptions `hnw`/`hA2` are **uninhabited** —
> UNVERIFIED BY ME, and decisive: if true, that ledger must never be quoted as discharged. **Verify
> this first**; connecting the two columns may be a better path than rebuilding, or may be a trap.

**Written 2026-08-01.** Every "VERIFIED" line below was read in the source during this session.
Every "UNVERIFIED" line is a lead that the executing agent must confirm before relying on it.
⚠ Treat this document the way you should treat any handoff: **a claim set, not facts.** Do its §0
before planning anything.

---

## §0. VERIFICATION BLOCK — do this first (~10 minutes, no build)

Confirm each, and if any disagrees with the source, **the source wins** and the plan changes.

| # | Claim | Where | Status |
|---|---|---|---|
| 1 | `c_eval` is a FULL quantum semantics: `embedU` conjugates by a unitary, `meas n c₁ c₂` sums BOTH projected branches | `Core/DensitySem.lean:36-43` | VERIFIED |
| 2 | `lowerReady` accepts `.H` and `.measure`; rejects only `call`/`inv`/`prim` | `ProgramAdapters/CircBaseComBridge.lean:375-393` | VERIFIED |
| 3 | `lowerReady_sound` is PROVED and UNCONDITIONAL — no wire conditions | same, `:409` | VERIFIED |
| 4 | `factoringSuccessProbDensity a N m ρ` is defined on an ARBITRARY density `ρ` | `Shor/MeasuredQPE.lean:139` | VERIFIED |
| 5 | `exactShorPPMFrame_factors_N` is a ∀-parameter factoring capstone: `wf ∧ successProb ≥ κ/(log₂N)⁴ ∧ factorProb` | `Descent/FactoringBridge.lean:290` | VERIFIED |
| 6 | `Circ.applyNat` sends `.H/.measure/.cif/.call/.inv` to the identity | `Shor/Program/GateLang.lean:238-249` | VERIFIED |
| 7 | `Circ.runAt` has a classical register and real feed-forward, but `.H` is the identity | same, `:871-899` | VERIFIED |
| 8 | `DensityPtrace` supplies `Matrix.trace`/partial-trace laws | `Core/DensityPtrace.lean` | VERIFIED (exists; laws not audited) |
| 9 | GE2021's `successProb` bounds exist in `Audit/Pinnacle/` and `Audit/GidneyEkera2021/Capstone/` | grep hits | UNVERIFIED — statements not read |
| 10 | `Arithmetic/` has proved adder/QROM correctness reusable for G25's gadgets | — | **UNVERIFIED — the biggest unknown. Audit before M2.** |

---

## §1. THE CORRECTION THAT REFRAMES EVERYTHING

An earlier conclusion in this project was: *"semantic correctness needs a `denote`-rail column that
does not exist."* **That was wrong, and the mistake is instructive.**

The *semantics* already exists and is complete: `c_eval` on `BaseCom` handles superposition,
Hadamard and projective measurement, and `Com.meas` summing both branches means **Born probabilities
are directly available as traces**. The *lowering* also exists and is proved unconditionally
(`lowerReady_sound`). So the whole frozen Gidney-2025 program — scatter band, measurements and all —
**already has a faithful quantum denotation**.

What is missing is not semantics and not lowering. It is **value and probability reasoning on top of
them**. That is a much better-posed problem, and the repo already contains a finished instance of it
for a different Shor construction (`Descent/FactoringBridge.lean`).

⇒ **`runAt` is NOT on the critical path.** It is a classical bit-value rail, useful for the
reversible arithmetic core and for stating what a gadget computes classically. It cannot express the
X-basis releases (`runAt_conflates_mx_and_mz`, proved). Do not build the end-to-end on it.

---

## §2. ARCHITECTURE — the abstraction boundaries, and who owes what

Each layer states its own obligation and discharges it against the layer below. **No layer may
reach past its neighbour.** A missing bridge is built as a bridge, never smuggled.

```
L5  FACTORING          ∃ d, d ∣ N ∧ 1 < d ∧ d < N, with probability ≥ bound
      ↑ obligation: factoringSuccessProbDensity of OUR final density ≥ bound
L4  BORN / POST-PROC   partial-measurement probability of the outcome register
      ↑ obligation: our final density, fed to the EXISTING functional
L3  PROGRAM ACTION     the lowered program's channel implements modexp
      ↑ obligation: c_eval C ρ₀ = (the QPE-modmult final density)      ← THE GAP
L2  BLOCK ACTION       each loop/gadget's channel implements its arithmetic step
      ↑ obligation: reversible core + measured uncompute, composed
L1  LOWERING           Circ → BaseCom                                   ✅ DONE
      ↑ lowerReady_sound (unconditional) / toBaseCom under dSafe (∀ layout, witnessed)
L0  SEMANTICS          c_eval : BaseCom → Superoperator                 ✅ EXISTS, complete
```

**Program stays separate from proof.** `Gidney2025Direct.lean` (the frozen AST) is never edited to
make a proof go through. Every adapter object is `Circ.expand envD n (Circ.call "name" args)` and
every structural claim about it is a `_factors`/`_shape` equation **proved by `rfl`**. That `rfl` is
the anchor; it is what caught a real once-per-round-vs-per-step transcription error in this session.

---

## §3. REUSE MAP

### Reuse VERBATIM
| Asset | File | Use |
|---|---|---|
| `c_eval`, `BaseCom`, `Com.meas` | `Core/DensitySem.lean`, `Core/QuantumGate.lean` | L0, unchanged |
| `lowerReady`, `lowerReady_sound` | `CircBaseComBridge.lean` | L1 for the WHOLE program incl. scatter |
| `toBaseCom` + this session's `dSafe`/`dFrag` column | `Density*.lean` | L1 ∀-layout, with witness |
| `factoringSuccessProbDensity`, `successProbDensity`, `partialMeasDensity`, `pureDensity` | `Shor/MeasuredQPE.lean` | L4/L5 interface — **do not redefine** |
| `BasicSettingRelaxed`, `OF_post`, `factorIndicator`, `κ` bound | `Descent/FactoringBridge.lean` + deps | L5 number theory |
| `DensityPtrace` trace/partial-trace laws | `Core/DensityPtrace.lean` | L4 plumbing |
| `Spec.LoopPerPrimeCfg` + `Valid` | `Gidney2025/Direct/Spec.lean` | the layout hypothesis, one object |

### Reuse as a TEMPLATE (shape, not content)
* `exactShorPPMFrame_factors_N` — the exact capstone shape to imitate, including its honesty note
  that the factor-existence conjunct is number theory, and the program-dependent content is the
  probability conjunct.
* `Descent/FamBridgeProof` — how a *different* circuit family was welded onto `MeasuredQPE`.
  **This weld is the closest analogue of L3 and should be read line by line before starting M3.**

### DO NOT reuse
* `Equiv.Represents` / `Circ.applyNat` for anything measured — **proved unavailable**
  (`applyNatDefined = false` for all six G25 objects, all three conjuncts refuted separately).
* `runAt` for the X-basis releases — **proved to conflate them with Z-basis**.
* `cfg3`/`cfg4` as a layout for the per-prime body — **proved incompatible**
  (`cfg3_cfg4_cannot_co_describe_one_prime`). Use `cfgPP`.

---

## §4. MILESTONES

Each milestone: **obligation → acceptance criterion**. A milestone is not done without its
non-vacuity witness and its attributable negative control, **in the same increment**.

### M0 — Audit (½ day, no new proofs) — **PARTLY DONE, see REVISION 1**
Do §0. The `Arithmetic/` question is already answered by C2: **the G25 gadget correctness does not
exist**, so M2 is the long pole. What REMAINS for M0, and it is now the highest-value half hour in
the plan:
1. **Verify C5.** Are `hnw`/`hA2` in `Audit/Gidney2025/`'s ledger genuinely uninhabited? Read the
   instances. If uninhabited, that column cannot be quoted and must not be built on. If
   inhabitable, connecting Column A to Column B may be far cheaper than M2–M4.
2. **Verify C3.** Does `measBitUncompute_perfect`'s shape match G25's `mxCell`? One read of
   `Release.lean` + `MeasuredLookupUncompute.lean:207`.
3. Confirm the EH transfer-lemma story: `eh_multiSeparating_success_ge` and friends are
   circuit-free ⇒ what EXACTLY is the one transfer lemma they need about our circuit?
**Accept:** answers to 1–3, each with the file:line read. **These three answers determine whether
the plan is M1→M6 or a much shorter Column-A/Column-B weld.**

### M1 — The reversible core acts as a unitary (1–2 days)
`dRev` (the reversible sub-fragment) already has `dRev_channel_is_conjugation`: on `dRev` the channel
is `ρ ↦ M ρ Mᴴ` for a single `M`. Extend it to name `M` explicitly for `cxCascade`, the adder column
and `lookupPP`'s reversible part.
**Accept:** `∀ layout, c_eval (lowering of gadget) ρ = M ρ Mᴴ` with `M` an explicit `BaseUnitary`
product, plus a control showing the statement fails for a measured gadget.

### M2 — The reversible core computes the right value (the long pole)
Weld M1's `M` to the arithmetic in `Arithmetic/`. Per gadget: `M` acts on basis states as the
arithmetic function. Reuse `uc_eval_eq_of_applyNat_eq` (5 lines, classical→unitary) and the
`toGate` rail — this is where `applyNat` IS legitimate, because the reversible core is
`applyNatDefined`.
**Accept:** for each of `cxCascade`, `gidneyAddNoCarry`, `gidneyModAddSub/Back`, `lookupPP`:
"acts as ⟨its arithmetic function⟩", ∀ layout, with a witness.

### M3 — Measured uncomputation (the conceptually hard one)
The `mx_rz` release is a genuine X-basis measurement: random outcome, phase kickback on the address,
corrected by the vent. On `c_eval` this is expressible — `Com.meas` sums both branches — so state:
*after release, the output register is `|0…0⟩` and the residual phase is exactly what the vent
cancels.* ⚠ Do NOT try this on `runAt` or `dSem`; both are proved blind to it.
**Accept:** a channel equation for ONE release cell on a general `ρ`, then the vent cancellation.
**Risk:** highest in the plan. If it stalls, M4/M5 can still proceed for the reversible-only skeleton
as a strictly-labelled partial result.

### M4 — Compose to the modexp action
Lift M2+M3 through the six loops using the `_factors` equations (already proved) and
`CircForRangeChannel`'s loop rules. ⚠ Those rules have an **unbounded `∀ k` premise** — check before
use; `dSafe_forRange_of`'s bounded premise is the model to copy.
**Accept:** `c_eval (lowering of gOnePrime) ρ` = the modmult channel, ∀ layout, at `cfgPP`.

### M5 — Weld to the EKERÅ–HÅSTAD analysis  ⚠ RETARGETED, see C1
**Not** `MeasuredQPE`/order-finding. G25's readout is two `gQftMeasure` passes over `mx`/`my`, so
the target is the EH success analysis, which is **circuit-free** — meaning the whole weld is ONE
transfer lemma: *our circuit's band marginal assigns ≥ the required mass to the good outcome set.*
Reuse `partialMeasDensity` / `BandMarginal.partialMeasDensityAt` for the marginal; do NOT define a
new probability.
⚠ **State the seam as GOOD-MASS, not pointwise, from day one.** `RecordBandSeam.lean` proves a
pointwise seam is FALSE against a reference vanishing off the good set
(`pointwise_seam_contradicts_a_sub_unit_bound`). This is a known trap in this repo; do not re-walk it.
**Accept:** the transfer lemma, stated at `Circ.instantiate` (C4), plus the EH bound instantiated.

### M6 — The capstone
Shape it like `exactShorPPMFrame_factors_N` (three tiers + witness discipline + its honesty note),
but with the EH statement, not the order-finding one.
**Accept:** `∀ n N …, Valid layout → lowers ∧ per-shot success ≥ (1−δ)/8 ∧ recovery ⇒ a nontrivial
factor`, `#verify_clean`, 0 `sorry`, 0 `axiom`, **with a concrete-parameter witness proving
non-vacuity**, and every hypothesis shown JOINTLY satisfiable.

### M7 — Audit your own capstone
Re-derive the headline from the statement alone. Check: every hypothesis satisfiable *jointly*;
no `∀` whose index outruns the object; the probability bound's inequality direction; that the
program-dependent conjunct is not implied by the number theory alone.

---

## §5. HARD RULES (non-negotiable)

1. **Clear abstraction boundary.** Each layer discharges against the layer below only. Missing
   bridge ⇒ build the bridge.
2. **Separation of proof obligation.** A theorem takes its obligation as a hypothesis and a
   *separate* `_of_valid` / `_of_bands` theorem discharges it. Use `apply …; all_goals assumption`
   for big forwarding bundles — it matches by type and cannot drift.
3. **Program separate from proof.** Never edit `Gidney2025Direct.lean` to make a proof work. Anchor
   every object with a `rfl` `_factors` equation.
4. **No cheating.** No `native_decide`. No `decide` in real theorems (`#guard`/`rfl` fine). No
   `sorry`. `#verify_clean` on every theorem. A bounded conclusion with an unbounded hypothesis is
   suspect — state the witness and an attributable negative control **in the same increment**.
5. **Reuse before deriving.** Grep for the STATEMENT SHAPE, not the name you would have chosen, and
   **report which greps you ran**. "It does not exist" is a claim needing evidence.
6. **Measure, don't infer.** `#eval`/`#guard` the predicate on the actual inlined object. Fuel is
   `g25Rank + 1` — read the table, don't guess. Re-measure after every change.
7. **Build discipline.** LSP for local edits; build only to cross a module boundary. **Never overlap
   two builds.** `LEAN_NUM_THREADS=2`. Subagents read-only, forbidden from building. Exit 127/143
   with no errors is a resource kill, not a failure.
8. **Report (theorems proved, distinct consumers)** and a per-level status table every turn. Never
   label a level closed on partial evidence.

---

## §6. KNOWN HAZARDS (each cost time this session)

* `simp` normalises `0 + k → k` in the GOAL but not in hypotheses stated at `0 + k` — different
  atoms. Prove compound-argument values with `show` + `rw`, not full `simp`.
* `simp only [GExpr.eval]` leaves the variable LOOKUP opaque; use full `simp` when a bound variable's
  value is involved.
* `first | A | B` commits to the first branch that merely makes *progress*. Put closing alternatives
  first or append `; done`.
* Counting `.2.2.2…` into a large `And` drifts silently — use `unfold … at h; omega`.
* `Array.getD_eq_getElem?_getD` **does not exist**. Check the LSP for real API names; do not guess.
* Read the **parentheses**, not the indentation, when transcribing a frozen body.
* ⚠ LIVE LAYOUT DEFECT: the program reads VALUE wires (`base + 3k + 1`) while `SReg.window` models
  frame-base wires; at `cfg3` and `cfg4` the top read wire equals the next register's base. `cfgPP`
  repairs this by declaring flat frames. **Do not reuse `cfg3`/`cfg4` for composite claims.**
