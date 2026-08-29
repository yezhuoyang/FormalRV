# NEXT SESSION — the META COMPILATION THEOREM, and the `PPM/Examples` specs it should discharge

**Your job in one line: find the right form of**

```
    P(prog)   →   P′(compile_to_ppm(prog))
```

**where `P′` is `P` lowered to PPM with an approximation error — and use the twelve artifacts in
`FormalRV/PPM/Examples` as the forcing function for its shape.**

★★ THE POINT IS THE META THEOREM, NOT THE TWELVE PROOFS. If every compiled program follows rules
that are proved once, correctness of each program is a corollary. A session that proves DJ by hand
and stops has produced one theorem; a session that gets `Lowering` right has produced all of them.
**Prefer a weaker meta theorem that composes to a stronger one that does not.**

⚠⚠ **READ §1 AND §2 BEFORE WRITING ANY LEAN.** §1 is a refutation you would otherwise spend a day
rediscovering. §2 is a live `decide`-refuted claim that must be diagnosed before anything is built
on top of it.

---

## 0. RUN THESE FIRST — state as of 2026-08-24, end of session

```
LEAN_NUM_THREADS=4 lake build FormalRV.QParamSpecPPM.Targets \
    FormalRV.QParamSpecPPM.CompilerCorrect FormalRV.QParamPPM.QuarterRotGeneralAxis \
    FormalRV.QParamSpecPPM.AllArtifactsCompiled
for s in CheckQppmRoundTrip CheckQppmSpecs CheckQppmClauseTransfer \
         CheckQppmSpecParse CheckQppmObligations CheckGateDictionaryBridge; do
  LEAN_NUM_THREADS=4 lake env lean --run scripts/$s.lean; done
PYTHONIOENCODING=utf-8 python3 .recycle_design/validate_qppm_programs.py
PYTHONIOENCODING=utf-8 python3 .recycle_design/validate_ppm_resource_states.py
```

⚠ **RUN PYTHON FROM THE REPO ROOT.** There is a stray `struct.py` in `C:\Users\…\AppData\Local\Temp`
that SHADOWS the stdlib `struct` and breaks `import numpy` for anything run from `/tmp`. Cost: 40
minutes of "the Qiskit rail hangs".
⚠ **NEVER `lake env lean --run … | tail`** — the pipeline reports *tail's* exit code. A `timeout`
kill came back as EXIT=0 twice this session.

The funnel, re-measured on every run of `CheckQppmObligations`:

```
227 spec blocks → 145 parse → 144 carry a triple → 144 resolve → 125 STATABLE
```

⚠ `125` is an **upper bound**: `Circ.comReady` is necessary for `toBaseCom`, not sufficient (it
does not check the two `ctrl` refusals). Do not quote it as a count of provable units.

---

## 1. ⚠⚠⚠ THE SHAPE OF `Lowering` — ONE REFUTATION, PAID FOR, DO NOT REPAY

**PLAIN CHANNEL EQUALITY IS FALSE AND NOT NEARLY TRUE:**

```
    c_eval C_ppm ρ = c_eval C_src ρ           -- FALSE for every gadget
```

A quarter-rotation gadget consumes a fresh `|Y+⟩` and writes two record slots. When it finishes,
the ancilla holds an X-basis outcome and the slots hold the results. The two densities differ on
the resource wires **no matter how correct the compiler is**. Writing the obligation this way and
then failing to prove it misattributes a bookkeeping mismatch to the physics.

★ **THE RELATION THAT IS TRUE IS AGREEMENT ON THE DATA BAND**, and that is also exactly what the
spec language can observe: `specTriple`'s postcondition is `satisfiesWriter … w`, and a writer
names a BAND. `CompilerCorrect.AgreeOn` is a first cut; it is almost certainly not the final form.

### ★★★ A CONCRETE PROPOSAL TO ATTACK OR REFUTE

```lean
structure Lowering (src : Circ) (p : PPMSymN) (D : Finset Nat) (ε : ℝ) : Prop where
  lowers  : ppmDenote … p = some Cp ∧ src.toBaseCom … = some Cs
  agrees  : ∀ ρ, ResourcesZero ρ → dist (restrictTo D (c_eval Cp ρ)) (c_eval Cs ρ) ≤ ε
  fresh   : the resource wires p touches are disjoint from D and from any other fragment's
```

and the meta theorem is these three:

```lean
theorem lowering_seq  : Lowering c₁ p₁ D ε₁ → Lowering c₂ p₂ D ε₂ →
                        ResourcesDisjoint p₁ p₂ → Lowering (c₁;c₂) (p₁;p₂) D (ε₁+ε₂)
theorem lowering_loop : (∀ i, Lowering (body i) (pbody i) D ε) →
                        Lowering (forRange …) (forRange …) D (n·ε)
theorem specSat_of_lowering : Lowering src p D ε → (src ⊨ b) → (p ⊨ b within ε)
```

★ **`fresh` IS THE FIELD THAT MAKES `seq` WORK**, and `toCircFresh` already supplies it — a
distinct slot per site and a distinct block per loop trip. That allocator is not an optimisation;
it is the hypothesis of the composition lemma. (Plain `toCirc` does NOT freshen: measured, 1428 `m`
writes into 30 slots.)

★ **THE ε HALF ALREADY HAS ITS LEMMAS.** `FormalRV/Descent/ApproxError.lean` proves
`dropRotationError_le`, `prod_dist_le` ("errors inside a product ADD") and `aqft_circuit_error_le`.
`lowering_seq`'s `ε₁+ε₂` should be `prod_dist_le`, not a new development.

⚠ **DO NOT MAKE ε A `GExpr`.** `SynthError.lean` records that the artifact's `within` bound denotes
**0** because `GExpr` is ℕ-valued, and that **no ℕ binding can fix it** (proved). The meta theorem's
ε must be ℝ. Reconciling it with the artifact's `within` column is a separate, owed job.

### WHAT IS ALREADY PROVED AND SHOULD BE REUSED, NOT REDONE

| fact | where | axiom-clean |
|---|---|---|
| `c_eval (useq a b) = c_eval b ∘ c_eval a` ⇒ **`seq` composes** | `CompilerCorrect.eq_seq`, `agreeOn_seq` | ✅ |
| source triple + channel agreement ⇒ `ppmSpecSat` | `CompilerCorrect.ppmSpecSat_of_channel_eq` | ✅ |
| **the π/4 gadget IS `exp(∓iπP/4)` at EVERY axis** — projectors *and* parity | `QuarterRotGeneralAxis.step2_bracket`, `quarterRot_general_axis(_flipped)` | ✅ |
| the parity rule drops out of `P²=1` alone | `QuarterRotGeneralAxis.wrongBranch_repaired_by_P` | ✅ |
| the symbolic gate dictionary IS the verified one | `gateRots_denote_applyNat`, `CheckGateDictionaryBridge` | ✅ |
| two independent `when`s = the parity `.correct` | `QuarterRotAlgebra.lean` | ✅ |
| a program that does not lower does not satisfy any spec | `Obligation.ppmSpecSat_false_of_denote_none` | ✅ |

⚠ `QuarterRotGeneralAxis` §4 rests on **two definitions** (`pzAct = P⊗Z`, `ixAct = I⊗X` in the pair
identification). They were checked numerically against real Kronecker products at 5 axes before the
Lean was written — `module` would have closed everything downstream regardless of a sign error.
**Keep that discipline.** `ring`/`module` closing an equation whose two sides are wrong the same way
is this lane's most expensive recurring defect.

---

## 2. ⚠⚠⚠ A LIVE REFUTATION — DIAGNOSE THIS FIRST, IT IS CHEAP AND IT DECIDES A LOT

`decide` **proved FALSE**:

```
(compilePPM measAddProgC).map railNorm = some measAddQppm.prog     -- FALSE
(compilePPM lookupProgC).map railNorm  = some lookupQppm.prog      -- FALSE
```

while the same statement is **TRUE** for `10_DJ` (`DJTransport.dj_artifact_is_the_compilation`) and
for `20_Grover` (`AllArtifactsCompiled.grover_artifact_is_the_compilation`).

★ **IT IS NOT STALENESS.** The obvious reading was drift — another session edited
`30_MeasAdder.prog` mid-session. The emitter was re-run against the current sources and **both are
still refuted.** Do not re-emit and expect it to go away.

⚠ THE LIKELY CAUSE IS THAT `railNorm` IS **DJ-SHAPED**: it normalises exactly two things (the
single-wire `meas` form, right-nested `app`) because those are the two ways *DJ's* reader and
compiler differed. MeasAdder and Lookup each carry a `call` and loop forms DJ does not.

**Diff the two `PPMSymN` terms and find out which it is. The answer decides a great deal:**
* a **missing normalisation** ⇒ bookkeeping, add a third `railNorm` clause, move on;
* a **real discrepancy** ⇒ the shipped artifact is *not* the compiler's output, which invalidates
  every downstream claim about those two files and is a far more serious finding than anything else
  outstanding.

⚠ `01_primer` is a LIBRARY — its `prog` is `.nop` on both sides, so the program-level equation holds
**vacuously**. It is deliberately NOT stated in `AllArtifactsCompiled`; state the GADGET-level
equation instead. A vacuous `rfl` beside real theorems is how a corpus comes to look uniformly
proved. The other eight artifacts have not been attempted (`decide` scaling is untested past
Grover; `70_Gidney2025` at 2482 lines will likely need `native_decide` or a structural argument).

---

## 3. THE FOUR HARD THINGS, AND WHERE EACH ACTUALLY BITES

| the difficulty | where it lives now | what the meta theory needs |
|---|---|---|
| **extra measurement** | the record slots — the reason §1's equality fails | `restrictTo D` + `fresh`. This is THE design question. |
| **magic states** | `injectTRot`, the `\|T⟩` arm | only the `\|Y+⟩` / π/4 arm is proved. The π/8 arm is validated numerically (`validate_ppm_gadgets`, all 4 branches, Born = 1) and **not proved**. ⚠ a SIGN IS A BRANCH: the negative π/8 injection once matched 0 of 120 branches. |
| **arbitrary rotation → `ppmrot` + error** | `toCircFresh` **REFUSES** `ppmRot` | ⚠⚠ **this is why ε is currently vacuous.** Every unit that lowers is EXACT (`synthEps = 0`, no `ppmRot`); the only nonzero-error units — `rzLadder`, `rungCell` — are exactly the `ppmRot` carriers, which do not lower. **So the ε half of the meta theory is entirely untested by the present corpus.** Getting `ppmRot` to lower *with* a proved error bound is the single biggest gap, and it is what makes `P′` differ from `P`. |
| **qubit control** | `cond`/`cif`, and `toBaseCom`'s `.ctrl` refusal | `forRange` and `cond` have **no induction arm** — `eq_seq` covers `useq` ONLY. ⚠ `cif` is fine (it lowers to `Com.meas` on the record wire); the documented "a controlled measurement is not a controlled unitary" refusal is about `.ctrl`, NOT `cif`. |

⚠⚠ **A `prepare`/`measure` CAN SIT INSIDE A `when`.** `30_MeasAdder`'s T-injection implements its S
correction as a *conditional quarter-rotation gadget* (commit `3ee49872`: "a Clifford is a
MEASUREMENT" — a `frameC` would be deleted by the ground lowering). DJ and Grover put only `frame`
inside a `when`, so any model that treats conditional prepare/measure as unconditional passes both
and then silently mis-handles MeasAdder. Cost this session: a validator that reported MeasAdder's
sum lane at 0.53125, which reads exactly like a broken adder. **The artifact was correct.**

---

## 4. CONSOLIDATION OWED IN `QParamPPM` / `QParamSpecPPM`

* ⚠ **TWO SPEC RAILS ARE LIVE.** `SpecDecl` (`Core/SpecAst.lean`, `requires` only) vs `SpecBlock`
  (`QParamAst.lean`, the full five lines). `specTriple` consumes `SpecBlock`. Landing in the wrong
  one gives a parse no obligation consumes.
* ⚠ **THE PPM `resource` VOCABULARY IS DISJOINT FROM `ResKey`'s ten.** `SpecParse.semanticLines`
  DROPS the `resource` line, so `SpecBlock.resource` is **empty** and `specCostOK` over one of these
  blocks is **VACUOUSLY TRUE**. Never quote it as a resource result — that column is
  `Spec.specPPMCostOK`'s, which has its own two defects (compares a ceiling with `==`; ground
  `magicT` is structurally 0).
* `SpecParse` needs `·`→`*` and a `within`-suffix cut before `parseSpecBlock` accepts a line: fed
  raw, the reader refuses **all 227** blocks (165 for `·`, 60 for resource keys, 2 for `within`).
* `CheckQppmObligations`' `lowers` column should test the FULL `ppmDenote`, not `toCircFresh` +
  `comReady`. Named in the file; not fixed.
* `ppmRot_head_refused` proves the head case only; the **nested** induction is owed, so §0's
  "every unit that lowers is exact" is a MEASUREMENT, not a theorem.

---

## 5. ⚠ TRAPS PAID FOR THIS SESSION — DO NOT RE-PAY

* ⚠⚠⚠ **A CHECKER THAT SHARES A SLICER WITH THE EMITTER AGREES WITH ITS BUGS.**
  `specBlocksOf` treated a **blank line as end-of-block**, cutting 17 of 89 source blocks after
  `requires` and destroying **49** `assumes`/`ensures`/`outcomes` lines — all 13 of MeasAdder's, 4
  of Lookup's. `CheckQppmClauseTransfer` was byte-green throughout because it sliced BOTH sides with
  that same function. The ONE COPY rule prevents DIVERGENCE; it does nothing about a SHARED defect.
  Fixed, and the gate now cross-checks against `parseSpecFile` (an independent reader). Transport
  ceiling **128 → 144**. ⇒ **the previous handoff's "MeasAdder and Lookup state ZERO triples — do
  not count them as targets" was reading the damage, not the source.**
* ⚠⚠ **THE ARTIFACT MUST CARRY ITS OWN `amps` + `define` TABLE.** Before it did, **65 of 126**
  transferred triples had an unresolved call — including **all 8 of Grover's** — and
  `SExpr.evalF`'s `.app` arm is `| none => 0`, so `ensures {{ Σ x . l1Update(…)(x) * … }}` denoted
  the **ZERO VECTOR**. No text gate can see this. `SpecParse.blockOf` now REFUSES an unresolved
  name, so a vacuous spec cannot become a Lean constant.
* ⚠ **PATHS MOVE UNDER YOU.** Three lanes moved during one session (`371e7814` cuccaro/gidney,
  `eb23a442` MeasAdder, and the paper artifacts to `FormalRV/Audit/`). Use
  `SourceSpecs.resolveQppm` / `resolveProg`; never spell a path inline. `git log -3` before blaming
  yourself — four commits landed from other sessions while I worked.
* ⚠ **AN ORPHANED `/-- … -/` IS A PARSE ERROR.** Inserting a definition between a docstring and its
  definition breaks the file. Hit once.
* ⚠ **`decide` proved a proposition FALSE** rather than failing to prove it — read the error text.
  That is how §2 was found and it is a *result*, not a build failure.

---

## 6. THE STANDARD

> **Don't cheat — the proof must be non-vacuous, built on a correct quantum circuit model, and it
> must model measurement / frame update correctly.**

Two audits that cost minutes and caught real defects this session:
1. **List the leaves your model refuses.** 19 units have a full, resolving triple and still do not
   lower. If the interesting ones are on that list, you have not proved what you think.
2. **Ask what your green gate COMPARES.** Two counters agreeing on zero is not agreement; a checker
   sharing a slicer with the emitter is not a check.

★ And when a number disagrees with a claim, **do not assume the claim is wrong**. My axis counter
said `nparH` was multi-factor; the handoff said single-qubit. The CHECK was wrong — it was counting
the gadget's parity ancilla as an axis factor. A check disagreeing with a formula does not say which
is at fault.

★ **Write the audit as a SCRIPT, not a sentence.** Every real finding this session came from running
something: the 49 lost clauses, the 65 vacuous triples, the MeasAdder/Lookup refutation, the
0.53125 that turned out to be my own simulator. None came from re-reading prose.

---

## 7. VALIDATION THAT ALREADY EXISTS — reuse it, and trust it only as far as it goes

`.recycle_design/qppm_sim.py` **parses and runs a `.qppm`** (the first thing in this tree that does).
`.recycle_design/validate_qppm_programs.py` holds DJ / Grover / MeasAdder to their own
`assumes`/`ensures`/`outcomes` on **two independent rails** — an exact projector walk and a real
Qiskit/Aer circuit with mid-circuit measurement — with four negative controls. **ALL PASS.**

★ **THE BRANCH COUNT IS ITSELF A RESULT.** DJ at n=3 runs ~48 measurements; without working frame
corrections the exact ensemble would be 2⁴⁸. It peaks at **16**. Sweeping every correction shows
**30 of DJ's 44 are load-bearing** (the other 14 act on `|0⟩` where their Pauli is the identity —
which is why dropping only the *first* does not break DJ, and why a one-shot control would have
reported the corrections as decorative).

⚠⚠ **THIS IS VALIDATION, NOT PROOF, AND IT IS AT SMALL `n`.** It is the right oracle for a candidate
meta theorem — if `Lowering` is stated wrongly, these programs will disagree with it numerically
before you spend a week on the Lean. **Use it that way: state the candidate, test it in Python at
n = 1..3, then prove it.**
