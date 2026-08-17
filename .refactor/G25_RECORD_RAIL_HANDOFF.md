# HANDOFF — the record-aware (classical-quantum) rail for Gidney-2025

Written 2026-08-13. **Every line below is labelled VERIFIED or UNVERIFIED.** The handoff this
session inherited claimed "tree green, zero `sorry`, ~15,500 ACCEPTS" and all three were false — four
files were red and `gOnePrime_expand7_noCall` was `sorryAx`-tainted. Do not repeat that. Nothing here
is a claim about a build you have not run.

---

## 0. ⚠ READ FIRST — SHARED-TREE CONTENTION COST MORE THAN ANY PROOF THIS SESSION

Another session rebuilds the GE2021 column continuously. Symptom:

    object file '...X.olean' of module X does not exist        /  failed to open file '...'

on a module you never touched. That is **always** contention, never your code — but it is a
DIAGNOSIS, not a verification, and a Lean file that never elaborated is worth nothing here.

⚠ **`tasklist | grep -ci lake <= 2` IS NOT A QUIESCENCE TEST.** It dips mid-rebuild while oleans are
still being written. Two rounds were lost to this; the second produced a complete ∀-layout draft with
ZERO verification. Use BOTH, and the first is the real one:

```bash
find .lake/build/lib/lean/FormalRV -name "*.olean" -newermt "-5 minutes" | wc -l   # == 0
tasklist | grep -ci lake                                                           # <= 2
```

Before any multi-round work in this repo, coordinate with whoever owns that rebuild.

---

## 1. THE IDEA, IN WORDS — read this before touching the Lean

An earlier round (mine) declared the frozen `gidneyModAddBackRec` release **"unrepresentable"** and
RETRACTED the entire ∀-layout density column. **That was wrong**, and the error is the most useful
thing in this document:

1. it treated *"the target I happened to use has no classical memory"* as *"no target can"*;
2. it computed a rank by **marginalising over a classical record the program never discards** —
   `gUnloop3Step` reads that slot to form the paper's XOR guard (py:316).

**THE PROGRAM STATE IS CLASSICAL-QUANTUM.** A classical record (slot → bit; written by `measure`,
read by `cif`; never erased, never superposed) correlated with a quantum register:
`σ : Record → subnormalised quantum state`. No coherence BETWEEN records, full coherence WITHIN each.
`U` acts branchwise; `measure q c` SPLITS branches; `cif c b` acts only where `r(c) = 1`.

Run the disputed cell `H q ; measure q s ; cif s (X q)` (slot `s ≠ q`) on a basis input `f`:

| branch | record | state |
|---|---|---|
| `m=0` | `s ↦ 0` | `(1/√2)·\|f[q:=0]⟩` |
| `m=1` | `s ↦ 1` | `(1/√2)·(−1)^(f q)·\|f[q:=0]⟩` |

Wire `q` released in BOTH branches, EACH BRANCH PURE, differing by a KNOWN SIGN.
⇒ **that sign IS the deferred phase debt and the record is the receipt.** Ordinary measurement-based
uncomputation — the reason the vent exists at all.

★ RULE: before declaring anything unrepresentable, write the state in words, run the gadget by hand
on a basis input, and check whether the "impossibility" is a marginal you took. Then grep for the
rail that keeps what you discarded. Here it was one file away (`CircBaseComFF`).

---

## 2. VERIFIED — built, audited first-hand, `#verify_clean`, no `sorry`/`decide`/`native_decide`

Files, all tracked and imported in `FormalRV.lean`:

| file | what |
|---|---|
| `Audit/Gidney2025/CompressionShippedGap.lean` | §5.2 arrow (2) CLOSED on the program's own modulus `pAt i - 1`; arrow (1) proved VACUOUS at both shipped configs |
| `.../Loop2/LitCallSite.lean` | §5.2 arrow (1) UN-VACUATED via `GExpr.lit` — live at `smallD` |
| `.../Semantics/BaseCom/RecordedRelease.lean` | the recorded release on the FF rail + **`mxAt_named_sign`** |
| `.../Semantics/BaseCom/RecordFragment.lean` | `RDist`/`rMass`, `dSemR`, `dFragR`, `dSafeR`, `dFragR_channel_dSemR`, `dFrag_le_dFragR`, `dSafe_le_dSafeR` |
| `.../Gidney2025/Program/RecordedStepFragment.lean` | `gLoop3StepOn_dFragR`, `gUnloop3StepOn_dFragR` (∀ args) + step channels at cfg3 |
| `.../Gidney2025/Program/PerPrimeRecordChannel.lean` | `gLoop3On/gUnloop3On/gOnePrimeOn_dFragR` (∀ args) + `gOnePrimeOn_channelR_at_cfgPP` |

**The two results worth quoting:**
* `mxAt_named_sign` — the branch sign is an explicit `if f j then (-1:ℂ) else 1`. NOT existential.
  This closes, for this cell, the standing "the pair rail's coherence factor is EXISTENTIAL" blocker.
* `gOnePrimeOn_channelR_at_cfgPP` — an actual channel for the whole per-prime body:
  `∀ f, c_eval C (pureOf f) = rMass (dSemR … f)`.

⚠ **SCOPE, so this is not over-read:**
* `cfgPP` is TINY (`W1=1, D=2, W3a=3, W3b=1, W4=1`). The cfg3 rungs carry the real trip counts.
* Everything is **DIAGONAL** (`pureOf → rMass`). The named sign lives at the VECTOR level and is
  invisible to every theorem in the fragment.
* `gUnloop3On` at full cfg3 width hits `(kernel) excessive memory consumption` under `-M 8000`. That
  is a CEILING, not a proof gap; the rung was dropped to `W3b = 2` and says so.

---

## 3. UNVERIFIED — do not cite, do not build on

`.../Gidney2025/Program/RecordedLimbSafety.lean` — ∀-layout `dSafeR` for the four non-`recFree` limbs
(`lookupPP`, `mxSweep`, `modAddSub`, `modAddBackRec`), an introduction calculus, and a
`dSafe_seq_split` splitter. Tracked and header-marked; **deliberately NOT imported** into
`FormalRV.lean` (importing unverified code would redden the root for everyone). Verification queued
at `/tmp/rls_verify2.txt`.

### 3a. A 3-lens READ-ONLY ADVERSARIAL AUDIT was run on it (no builds). Results:

⚠ **THE AUTHOR'S RISK LIST WAS WRONG ON ALL THREE COUNTS, AND MISSED THE ACTUAL BLOCKER.**
All three flagged risks are FALSE ALARMS (checked against the definitions): `recFree` never forces a
`GExpr` so it reduces; the `isReleaseS … = none` sites all whnf to a non-`.H` head and fall to
`| _ => none`; `dSafeR_seq_release` exists with the right argument order and the `cast` is legitimate.

★ **THE REAL BLOCKER, found by the audit and NOT on that list:** `envD` is an UNBOUND IDENTIFIER in
the *statement* of `lookupOn_dSafeR`. `open` is file-scoped and `DensityParametric` opening it does
not re-export the short name. That is `unknown identifier` in a theorem SIGNATURE ⇒ the declaration
cannot even be stated. **FIXED** (one `open` line, with a comment saying why). ⇒ the header's
"failures were attributable to contention, NOT to this file" was WRONG.

**NO VACUOUS BUNDLE.** All nine limb bundles were re-derived by hand at cfg3 (dim 324, recBase 200)
and are jointly satisfiable, with the killer check answered: the RANGE family upper-bounds `recBase`,
the DISJOINTNESS family is a pure inequation — independent, 6 wires of slack at cfg3.

Remaining defects, all documentation or control quality, none making a theorem false:
* `mxSweepOn_dSafeR_at_cfg3` is stated at `GExpr.lit 5` but the shipped limb passes
  `GExpr.add ellE (GExpr.lit 1)`. `GExpr` is an inductive with `DecidableEq`, so these are DIFFERENT
  `Circ` values — the instance is not composable through `gLoop3Step_factors`. FIX: state it at
  `GExpr.add (GExpr.lit 4) (GExpr.lit 1)`; `hWv := rfl` still works.
* §6 claims "every ∀-layout lemma is instantiated at cfg3". Two are not — `ppReleaseOn_dSafeR` and
  `lookupOn_dSafeR`, i.e. exactly the two carrying `hdisj`/`hsep`/`hrecpp`. Both ARE satisfiable
  (worked by hand); the file just never says so.
* `dSafe_seq_split` is a VERBATIM DUPLICATE of `CircMzFragment.dSafe_seq_elim`, already opened in the
  file. Delete it and rename the five uses.
* `disjointness_hypothesis_is_refutable` is content-free: a tautology conjoined with a re-export of a
  whole-gadget refutation. The ATTRIBUTABLE control would be
  `¬ dSafeR 1000 0 0 (mxSweepOn …) [] []` — the same limb the file proves, with `hne` violated.
* The "`hne` is the weakest hypothesis, implied by the conclusion" claim FAILS at zero-trip points
  (`mxSweepOn` at W=0; `ppReleaseOn` at K≤1, which carries no `0 < K` guard). Sound hypothesis,
  wrong minimality claim.
* 4 of 24 declarations are ungated by `#verify_clean`, and all four are load-bearing.

⚠⚠ **AND ONE FINDING THAT TOUCHES THE VERIFIED WORK.** At cfg3 the record SLOT 120 is written TWICE
inside one `gLoop3Step` — by `mxSweep`'s k=1 release (slot = wire = 120) and by `modAddBackRec`'s
`rslot = 120` — so both hit physical record wire `200 + 120 = 320`. `dSafeR` is structurally BLIND to
record-slot reuse; the project's names for the missing conditions are `RecBandDisjoint` /
`RecBandClear` (`CircBaseComFF.lean`). Nothing verified becomes false — `dSemR`/`ff_release_general`
model both record-bit values faithfully, so the channel theorems still hold — but
`ff_release_general`'s `b0 = true` branch proves a release firing on an already-set record wire does
NOT release its wire. ⇒ do not read the cfg3 channel results as "every release releases".

★ ONE RESULT SURVIVES REGARDLESS, because it is an argument not a tactic: for slot = wire,
`off + w ≠ recBase + w` collapses to the SCALAR `off ≠ recBase` by `Nat.add_right_cancel` — an
EQUIVALENCE, hence provably the weakest disjointness hypothesis possible. Only `modAddBackRec` needs
the two-index form; bare `Circ.mz` needs none (`isReleaseS` demands an `.H` head).

---

## 4. THE FRONTIER, measured not guessed

1. **Verify §3.** Then steps 2-5: `gLoop3StepOn_dSafeR` → loop arms → `gOnePrimeOn_dSafeR` → ∀-layout
   channel corollaries. ⚠ Audit hardest where the limb hypothesis bundles are AGGREGATED into one
   layout-level bundle — that is exactly where an unsatisfiable bundle would hide.
2. **`gOnePrimeOn_pair_channel` (COHERENCE, distinct from the diagonal channel).** MEASURED: both
   hypotheses of `dFrag_pair_channel` are **FALSE on this object, not merely unproved** —
   `dFrag gOnePrimeAt0 = false`, and `dSafeB … = false` because `dSafe` has no record band (raising
   `dim` cannot repair it). Needs: a record-aware version of `dFrag_pair_channel` (guard half already
   ∀-layout), an **off-diagonal analogue of `rMass`** (`IsPair` is stated against the POINT map
   `dSem`), and note `PairChan` lowers via `toBaseCom`, which carries no record band at all.
3. Repoint `MainTheorem.shipped_circuit_computes_the_model` / `EndToEndSemantics.gLoop2_limb_value`
   at the `lit` arrow — they still quote the VACUOUS `var "modulus"` one. Strict strengthening.
4. §5.1 arrow (1) supplies `hs0` (the entry band) — until then `LitCallSite`'s hypothesis-free
   instance is at a CONSTRUCTED witness, not the state `gLoop1` leaves.
5. The phase ledger: every deferred phase paid EXACTLY ONCE, globally. Untouched.

---

## 5. TRAPS THAT BIT THIS SESSION (all cost real time)

* **Measure a reported blocker before planning around it.** THREE reported blockers were false —
  "the limbs are `Circ.call` nodes", "`forRangeH`", and my own "the off-diagonal analogue is what
  blocks the per-prime channel". Each took ~2 minutes to refute by `#eval`.
* **A count in a theorem name goes stale silently.** `denote_faithful_off_the_three` (there are four);
  `value_guards_ignore_7494_of_57443_gates`, whose hypothesis became unsatisfiable so it kept
  building while proving nothing. Both renamed.
* **`dSafe` unsatisfiable ⇒ `dSafe X → P X` proves itself.** Nine such sites found; all retracted,
  none exploited. A negative control that fires at EVERY width attributes nothing.
* **Positional arity + truncating `List.zip`.** Four sites passed 12 args to 13-/15-param gadgets;
  the unbound params evaluated to 0, so every reading was about a different circuit.
* **An anti-vacuity table that does nothing.** `tbarOnes` was documented as activating every
  table-driven `ite`; measured `activeItes` 12 → 12 (the gadget reads `Tanf`, not `Tbar`). Results
  were true; the stated reason was not operative. `arrsActive` replaced it.
* **Census untracked files before believing green.** Four new files were untracked at one point.
