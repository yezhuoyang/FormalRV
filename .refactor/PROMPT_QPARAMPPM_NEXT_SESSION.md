# NEXT SESSION — QParamPPM / QParamSpecPPM

## ⚠⚠⚠ READ FIRST — THE PREVIOUS HANDOFF'S ★★★ PLAN RESTS ON A PREMISE THAT IS FALSE

The last handoff opened with "proving a `.qppm` spec is not a from-scratch proof — it is a
TRANSPORT", and proposed

```
theorem qppm_spec_of_prog_spec (g : Gadget) (h : progSpecHolds g) : qppmSpecHolds (compile g)
```
> "Every one of the ~217 units then discharges by `exact qppm_spec_of_prog_spec _ (by prog_pin)`."

**`qppmSpecHolds` cannot be written today.** Measured 2026-08-23:

* **There is NO denotation for `PPMSymN`.** `grep` for a semantics/channel/`c_eval` on `PPMSymN`
  returns nothing. `FormalRV/PPM/Semantics.lean` is a real tree, but everything in it is about
  GROUND objects — `PPMProg`, `PPMProgram`, `StabilizerState`.
* The one arrow that looks like the target, `CircuitToPPMSemanticBridge`, is at the
  `Gate`/`PPMProgram` level, covers only the **ICX fragment** (`I`/`CX`/`CCX`), and carries its
  converse as an explicit unproved hypothesis `PPMReflectsGateRel` — its own docstring says
  *"discharging it for `cxMacroPPMSemanticsModel n` is a future tick."*
* The `.qppm` corpus is not in that fragment. It is frames, T-injection, `ppmrot`, loops and calls.

⇒ **The transport is blocked on a MISSING OBJECT, not on effort.** Naming it precisely: a
denotation for `PPMSymN` that agrees with `Circ`'s on the compiled fragment. That is a project,
not a lemma.

**And `[[g25-two-semantics-first-arrow]]` predicts where it will hurt.** The analogous arrow one
layer down (`dSem` vs `Circ.denote`) is proved to AGREE on the whole arithmetic/release vocabulary
and to **DIVERGE at genuine feed-forward `cif`**, with an exhibited witness — so a general
agreement theorem is FALSE and any bridge must carry a side condition. `injectT` emits
`when m[k]: frame …` at every single T-injection, so the compiled corpus is saturated with exactly
the construct that diverges. Do not start the induction before reading that memory.

---

## ✅ WHAT THIS SESSION CLOSED (all three gates green, all with negative controls)

Run all three; each ships a self-test that is shown FIRING before any verdict is believed.

```
LEAN_NUM_THREADS=4 lake env lean --run scripts/CheckQppmRoundTrip.lean
LEAN_NUM_THREADS=4 lake env lean --run scripts/CheckQppmSpecs.lean
LEAN_NUM_THREADS=4 lake env lean --run scripts/CheckQppmClauseTransfer.lean
```

### 1. The round-trip (old defect 2) — `a5026413`

`ALL 14 ARTIFACTS ROUND-TRIP EXACTLY — render (parse t) = t`

It was worse than reported: **14 of 14 failed, not 4.** Three causes, all now fixed.

* ⚠⚠ **`parseCall` returned `[]` as its remaining lines**, so a gadget call TRUNCATED its own
  block — every statement after a call vanished from the parse. `70_Gidney2025` 1158 → 1000,
  `40_Lookup` 138 → 110. **The gadget count stayed exactly right throughout**, which is why the
  emitter's `back.gadgets.length != gs.length` tally never saw it.
  ★ The on-disk text was almost entirely FINE. The bug was in the READER — so every number the
  checker derived by re-parsing was computed on a truncated program.
* Spec bodies were stored from `layout`, which TRIMS, so every spec line came back with its
  indentation gone. Now stored as the RAW line. (Reconstructing from `indentOf` cannot work — that
  is `spaces / 2` and truncates.)
* The emitter copied ten `#` commentary lines out of `70_Gidney2025.prog`'s spec blocks into the
  artifact, where the reader strips them. `Render.lean`'s directive is that a `.qppm` has no
  comments.

**The gate is now the fixpoint `render (parse t) == t`**, which needs no second printer and no
notion of what a difference MEANS.

### 2. The spec checker (old defect 1) — `419a8e33`

`ALL SPECS AGREE WITH THEIR PROGRAMS — 217 units across 14 files` (was 223 problems)

* It tested the RETIRED rule `within == magicT·epsT`. Corrected to `synthEps`.
* ⚠⚠ **It looked for a spelling nothing emits** — `withinOf` split on unicode `within ‖·‖ ≤ `
  while the emitter writes ASCII `within ||.|| <= `, so it found NO bound anywhere in the corpus —
  **and its self-test passed, because the self-test used the unicode spelling too.** The mark is
  one shared constant now and the self-test asserts it against a line lifted from a real artifact.
* Comparison needed **AC normalisation**. `foldE` folds only literal-against-literal, so it cannot
  reassociate; the reader's `seqAll` is right-nested, so a body the emitter counted as `14` comes
  back from the parse as `1+(1+(1+…))`. Same number, different tree, 223 reported differences that
  were not differences. `normE` flattens `+`/`·`, folds literals, sorts, rebuilds. **`-` is MONUS
  and stays opaque** — reassociating it would let a genuinely different count through, and a
  self-test pins that.
* Also now checks the `synthEps` resource key itself; the bound was being compared against a key
  nobody checked.

✅ `within` appears on exactly the 4 `ppmrot`-bearing files and nowhere else — the rule the old
handoff asked for.

### 3. ★ NEW — the clause transfer is CHECKED (transport step 0) — `b7f9edbb`

`EVERY .qppm SPEC IS ITS .prog SPEC, VERBATIM — 217 units`

Every transport argument starts from "the emitter transfers `assumes`/`ensures` verbatim, and that
is correctness, not laziness". **Nothing had ever checked it**, and the transfer is a hand-rolled
line slicer with four skip rules. The checker inverts the emitter's edits and demands equality.
The premise HOLDS. `specBlocksOf`/`srcOf` now live in `FormalRV/QParamSpecPPM/SourceSpecs.lean` so
the emitter and checker cut the source the same way.

### ⚠⚠ AND THE TRANSPORT CEILING IS **128**, NOT 217

Only **128 of 217** units have BOTH an `assumes` and an `ensures`. `specTriple` reads a missing
`ensures` as **`False`**, not as satisfied — deliberately — so the other **89 have no triple to
transport at all**. `30_MeasAdder` (13 units), `40_Lookup` (3) and the entire `ex_` lineage (21)
state **zero** of each. A transport theorem could never discharge them; the `.prog` lane has to
state them first. Do not quote "217 units" as if it were the specified corpus.

### 4. The error budget denotes ZERO (old defect 3, sharper) — `5e25f1d2`

The artifacts write `within ||.|| <= (n·synthEps[j+1])`, a `GExpr`. **`GExpr` is ℕ-VALUED** and
`synthEps[·]` is an array parameter **nothing in the tree binds**.

⚠⚠ **An unbound array parameter evaluates to `0`.** So the clause currently reads `‖·‖ ≤ 0` —
not a missing claim but the claim of **EXACTNESS**, the strongest available, and exactly the one
the error model exists to deny. MEASURED: `n·synthEps[j+1]` at `n=5, j=3` with no arrays bound
evaluates to `0`, and so does `totallyMadeUp[j]` — **a real budget and a typo are
indistinguishable.**

★ And it is a LANGUAGE limit, not an oversight. `SynthError.lean` §3, three axiom-clean theorems:

| theorem | content |
|---|---|
| `synthEps_lt_one` | `π/2^k < 1` for every depth `k ≥ 2` the corpus uses |
| `nat_bound_unsound_or_trivial` | `synthEps k ≤ (m:ℝ) ↔ 1 ≤ m` |
| `zero_is_not_a_bound` | `0` does NOT bound the error, exhibited at `k = 2` |

A natural number is either **UNSOUND** (`0`) or **TRIVIAL** (`≥ 1`, above the operator-norm
diameter, since `‖U−V‖ ≤ 2`). Nothing lies between, because the true value is strictly inside
`(0,1)`. ⇒ **the `within` column cannot be closed inside `GExpr`.** It needs a real-valued clause
bound to §1 `synthEps` or §2 `synthEpsRS`. `CheckQppmSpecs` checks that figure for INTERNAL
CONSISTENCY with the `synthEps` resource key — which it has, and which is a different property
from soundness.

---

## ⚠ NEW FINDING — THE WHOLE PPM SPEC LAYER IS OUTSIDE THE BUILD GRAPH

`FormalRV.lean` imports **neither** `FormalRV.QParamPPM.*` **nor** `FormalRV.QParamSpecPPM.*`.
Nothing in the root graph does. So `QParamPPM/{Ast,Parser,File,Render}` and
`QParamSpecPPM/{Spec,FromQppm,Pins,SynthError,SourceSpecs}` — including `Pins.lean`'s 17 KB of
pins — are built **only when a script happens to ask for them**.

`FormalRV.lean`'s own docstrings state the rule twice: *"an edit to a module no target builds is an
edit CI cannot check"*, and *"an unbuilt suite protects nothing"*.

⚠ AND CI DOES NOT RUN `lake build` AT ALL — `.github/workflows/lean_action_ci.yml` runs six python
`check_*.py` scripts and two `lake env lean` files. Nothing type-checks this layer in CI.

**I did not make this edit**: `FormalRV.lean` had 49 lines of ANOTHER SESSION'S uncommitted work in
it at the time, and committing it would have meant committing their unverified changes. The fix is
two lines at the end of `FormalRV.lean`:

```lean
import FormalRV.QParamPPM.Render      -- pulls Ast/Parser/File
import FormalRV.QParamSpecPPM.Pins    -- pulls Spec/FromQppm; add SynthError + SourceSpecs too
```

⚠ `lake build FormalRV` currently FAILS for an unrelated, pre-existing reason:
`Shor/ProgramAdapters/Semantics/Core/CircGround.lean` is missing `ifLt` alternatives (a `GExpr`
constructor added without updating it) and has six `sorryAx` rejections. Last touched by
`10ae1b4b`, not by this lane. Fix that before wiring anything in, or the new imports will look
like the cause.

---

## Suggested order for the next session

1. **Wire the layer into `FormalRV.lean`** (above) once `CircGround.lean` is fixed, and get a
   `lake build` step into CI. Everything below is unprotected until then.
2. **Decide the `within` column's type.** It cannot stay a `GExpr`. Either it becomes a
   real-valued clause in the spec language, or the artifact stops claiming a bound it cannot
   express. This is a design call for the owner — `SynthError.lean` §3 states the constraint
   precisely and proves there is no third option.
3. **The 89 unspecified units.** They are a `.prog`-lane job, not a PPM one. `30_MeasAdder`,
   `40_Lookup` and all of `ex_` state no `assumes`/`ensures` at all.
4. **Only then the transport**, and start by building a `PPMSymN` denotation — reading
   `[[g25-two-semantics-first-arrow]]` first, because the feed-forward `cif` divergence is proved
   and will decide the shape of the side condition.
5. Quantum control (old defect 5) still blocks `50_Shor` and `ex_Shor`, one site each,
   `ctrl a (embed off (call …))`. Unchanged.
6. `magicCount`'s `call` arm still returns 0 (old defect 6). `PPMCounts.countsWith` supersedes it.

---

## ⚠ Traps — the previous list still applies, plus these

* **`lake env lean --run` READS STALE OLEANS.** `lake build` the changed modules FIRST.
* **`lake build … | tail` reports TAIL's exit code.** A FAILED build announces "exit 0".
* **A self-test can test a fiction.** `CheckQppmSpecs` asserted its bound reader against a unicode
  spelling nothing emits, so it passed while seeing no bound in the entire corpus. Lift self-test
  fixtures from REAL artifact lines.
* **A tally is not a text.** The emitter's gadget-count gate was blind to a reader that dropped
  every statement after a call. Compare the artifact, not a summary of it.
* **A 223 → 0 drop is the shape of a checker that stopped checking.** Every gate here was
  negative-controlled against the REAL corpus (perturb, run, restore, confirm byte-identical
  restore), not only against synthetic inputs.
* **OTHER SESSIONS ARE EDITING THIS TREE.** Three of my commits landed interleaved with another
  lane's, every corpus `.prog` changed under me mid-session, and `FormalRV.lean` had 49 lines of
  someone else's uncommitted work. `git log -3` before blaming your own change; commit to defend.
