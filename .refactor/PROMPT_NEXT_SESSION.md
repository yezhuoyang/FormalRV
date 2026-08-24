# CLOSE THE SPECS, CONSOLIDATE THE RAIL, HARDEN THE DESIGN

You are continuing formal verification of the **QParam** (circuits) / **QParamSpec** (specs)
corpus in `c:\Users\yezhu\Documents\FormalRV`.

**Run these before planning anything. Never quote a number you have not run.**

```bash
export PYTHONIOENCODING=utf-8
python scripts/survey_basis_rows.py            # the ONLY ledger. Now NAMES the open rows.
python scripts/check_record_slot_disjoint.py   # measuring blocks whose spec cannot be true
```

Then read `.refactor/PROMPT_CLOSE_REMAINING_SPECS.md` **§0 first** — §0 supersedes §1 and §4 of
that file and carries the compiled corrections. Then `MEMORY.md`'s standing rules.

⚠ **THE DENOMINATOR MOVES AND SO DOES THE FILE LAYOUT.** During the last session another agent
moved three lanes (`CainXu2026` → `Audit/`, the paper lanes → `Audit/`, **`30_MeasAdder.prog` →
`FormalRV/Arithmetic/MeasuredAdder/`**). Quote the survey, never a remembered number.

---

## 1. THE THREE GOALS, IN PRIORITY ORDER

1. **Close rows.** 50 of 63. Thirteen open, and they are NOT a uniform pile — see §3.
2. **Consolidate the canonical proof path.** One rail, no second copy. Debts in §6.
3. **Harden the design.** The last session surfaced five *design* gaps, not proof gaps. §7.
   These are the ones that decide whether the corpus means anything; do not treat them as chores.

---

## 2. ✅ DONE — `measurePhase` IS CLOSED (2026-08-24). 50 → **51 of 63**.

`CorpusShor.measurePhase_correct` + `measurePhase_row_is_satisfiable`, axiom-clean, in
`Corpus/Shor/Proof.lean` §17. The survey confirms `measurePhase` has left the OPEN list.

⚠⚠ **THE HANDOFF'S ROUTE BELOW WAS WRONG IN ITS KEY STEP, AND THE `#eval` IS WHAT CAUGHT IT.**
`GroverReadout.ez_recordBand` **does not apply to `measurePhase`**: its loop body is
`Circ.mzInto (.var "i") (recE.add (.var "i"))` — it measures the **bare loop variable** — while
`measurePhase` measures `base + i`. The text below calls these "same shape, base offset", but `off`
CANNOT absorb a base: `off` is the wire shift `toBaseCom` applies to the whole lowered circuit, and
the lowering shifts the QUBIT index and deliberately **not** the RECORD index
(`GateLangLower.lean:108`), so folding `base` into `off` moves the record slot too.
★ The fix is `GroverReadout.ez_recordBandAt` (commit `ac4868f0`) — the index expressions become
parameters; `ez_recordBand` is now **derived** from it, so this is one rail, not two.
★ ALSO WRONG BELOW: `ez_recordBand` is **not** pinned to `groverGenv`. Its `{genv}` binder is free,
and its own docstring (lines 19-27) records that the `groverGenv` was an accidental `autoImplicit`
and was fixed. It was citable for a corpus row all along.
★ One more trap, for the next band row: `show` CANNOT unfold the obligation inline — the goal is
`underBinders … [] c (fun c => match …)` and the unifier will not simultaneously reduce the
`underBinders` arm, unfold the `qparmspec_def` constant and iota-reduce two nested matches (measured:
it fails even with every subterm written out). State it as a top-level `rfl` (`mp_obligation`) and
`rw` with that — the KERNEL does it without complaint.

The original route, kept because its ingredient list was otherwise accurate:

`.refactor/PROMPT_CLOSE_REMAINING_SPECS.md` **§0.12** has the whole route. Summary:

* Its spec was **false as written** and is now repaired (`32aff9d7`): it gained
  `rec + n ≤ cb ∧ cb + n ≤ dim`.
* Its lowering is `unrollAsc (fun i => Circ.mzInto (base+i) (cb+i)) n` — **`#eval`'d**, not
  assumed. That is exactly the cell `MeasAdderAncilla.zeroAt_mzInto_cell` is stated about.
* Five ingredients, all compiled and named: `ez_unrollAsc_release` (`GroverAncilla.lean:258`),
  `zeroAt_mzInto_cell` / `ez_mzInto_at`, the preserver composite
  `kz_seq (kz_measure …) (kz_cif … (kz_X …))` (pattern at `GroverAncilla.lean:576`),
  `satisfiesWriter_ketConst_of_support`, `elab_forRange`.
* **Template: `GroverReadout.ez_recordBand` (`GroverReadout.lean:74`)** — same shape, base offset.
  ⚠ It is stated over **`groverGenv`, a hand-built sibling**, so it cannot be cited for a corpus
  row. Its KZ/EZ lemmas are genv-FREE; restate the argument over `shGadgets`.
* Owed with it: a `measurePhase_lower` `rfl` pin (none exists) and a `_row_is_satisfiable` that
  **supplies** the lowering at `n = 2` — two trips, so a preserver cell is really exercised;
  `n = 1` makes every `∀ j` side-condition vacuous.

★ **The repaired conjunct is exactly what the proof consumes.** For wire `base+k`, the preserver
side-conditions need `cb+j ≥ cb ≥ rec+n > base+k`, derivable ONLY from the new `rec + n ≤ cb`.
That is the guard being right, confirmed from the proof side. If your proof does not spend that
conjunct, you have proved the wrong thing.

---

## 3. THE THIRTEEN, BUCKETED — every call below is compiled

The bucket is decided by **one `#eval` on `Assertion.asWriter ensures`**, not by reading the
gadget body. `some w` → band STABILISATION (a measurement on unnamed wires is harmless);
`none` → full `dim`-wire RANK-ONE density equality (false by construction for a measuring block).

| bucket | rows | what it needs |
|---|---|---|
| ✅ **CLOSED 2026-08-24** | ~~`measurePhase`~~ | **DONE — 51 of 63.** See §2. |
| **A — reachable** | `gidneyMeasReverse`, `groverStep`, `groverIterate`, `groverProgram` | proof work; specs repaired and rows bound |
| **A′ — reachable but with a named structural blocker** | `gidneyAddMeasured` | a BAND mismatch, not arithmetic — see below |
| **B — needs a `specTriple` arm** | `gadgetPaper`, `lookup`, `unaryQROMCoh`, `unaryQROMSegCoh` | the record-marginal arm — §7.1 |
| **C — missing semantics** | `shor`, `qftInv` | construction jobs — §7.2, §7.3 |
| **D — NO BOUND CIRCUIT** | `measAdder` | a `prog_def`, before anything else |

⚠ **`qftInv` IS BUCKET C, NOT A** (an earlier handoff said A). ✅ **`measurePhase` IS CLOSED.**

⚠⚠ **`measAdder` WAS IN BUCKET A AND THAT WAS WRONG — IT CANNOT BE STATED.**
`#eval GadgetEnv.find maGadgets "measAdder"` returns **`none`**. It is a `program` block, and
`prog_env` binds only the GADGET blocks (`f.env`); a program body is `f.prog` and needs a
**`prog_def`**, which `Corpus/MeasAdder/Proof.lean` does not have. So it has a bound spec
(`maMeasAdderReq`) and no circuit for that spec to be about. ⚠ The survey does not catch this — it
flags only rows with no `qparmspec_def`, and `measAdder` HAS one. **`#eval GadgetEnv.find` before
planning any row.** Its binders are also TWO (`a`, `b`), where every proved row in that file has one.

⚠ **`gidneyAddMeasured`'s blocker is a BAND mismatch, not the value chain.** The three sub-gadget
`ensures` do not chain: `gidneyForward` pins `q[0,3n)`, `finalCxCascade` pins `q[0,3n-1)`, and
`gidneyMeasReverse` pins `q[0,3n)` — so wire `3n-1` needs a frame step across the middle link that
no lemma in that file supplies. Separately, "`vAll(j,x)` at `j = n-2` IS the composite" is FALSE
syntactically (`repr` comparison ran `false`: `(n-2)+1` vs `n-1`); it holds in VALUE only under the
`2 ≤ n` its `requires` does carry, so it needs an explicit ℕ-monus step, not `rfl`.

★ `groverStep`/`groverIterate` take the **equality** arm but never measure — sound for them, **and
an equality composes by transitivity**, which is the route: `groverOracle ⨾ groverDiffusion`.
★ `groverProgram` measures but its `ensures` is the bare writer `|0⟩_q[0,rec+n)` → stabilisation
arm. A measuring PROGRAM is reachable while the measuring GADGET `gadgetPaper` is not; the
difference is the shape of the `ensures`, not the presence of a measurement.

### Verified structural facts you may build on (do not re-derive)

⚠⚠ **THIS SECTION IS NOT TRUSTWORTHY AS WRITTEN — THREE OF ITS CLAIMS FAILED WHEN RUN (2026-08-24).**
Corrections are inline below. Treat every remaining bullet as a LEAD and `#eval` the parse before
spending a row on it.

* ~~**Grover composes definitionally.** `grvNegDiffuse(n, grvMark(s,α))(x)` is `l1Update(n,s,α)(x)`
  character for character.~~ ⚠⚠ **REFUTED — AND IT RESTATES A DELETED DEFECT.**
  `git show e4bb41dc` is titled "`l1Update` silently DISCARDED the oracle — **the eighth false
  spec**" and its entire content is replacing `grvNegDiffuse(n, grvMark(s, α))(x)` with the
  written-out `grvMark(s, α)(x) - 2 * (Σ y < 2^n . grvMark(s, α)(y)) / 2^n`, plus a
  `# ⚠⚠ l1Update MUST WRITE THE DIFFUSION OUT` comment. Fed to the real parser the composed form
  yields `.appFun "grvNegDiffuse" [n, .app "grvMark" [s,α]] x` — the inner `grvMark` is a **scalar
  `.app`**, so the amplitude family is dropped and **the oracle vanishes**. `.appFun`'s eval arm
  binds args through `vars` while `α(y)` reads `c.amps` (`QParamExpr.lean:451-463`); they never meet.
  ★ The SECOND half of the old bullet IS correct: `grDefs` holds the fixed, written-out `l1Update`.
  ★ The semantic composition is real — `grvNegDiffuse(n,β)(x) = β(x) - 2·(Σ_y β(y))/2^n` at
  `β := grvMark(s,α)` — but it is **inexpressible as a nested call** and is **proved nowhere in
  Lean**. So `groverStep`'s route is NOT "compose the two sub-gadget ensures definitionally".
* **`∀α` is not a trap.** `underBinders`' amplitude arm (`QParamAst.lean:222`) quantifies over an
  arbitrary Lean `g : ℕ → ℂ`, so instantiating at the derived family `grvMark(s,α)` is available.
* **`groverStep` and `groverIterate` are NOT equal as blocks** — `grStepReq = grIterReq` fails
  definitionally. Use `CorpusGrover.specTriple_grStep_eq_grIter` (§16b): the two OBLIGATIONS are
  the same `Prop`, so **one proof closes both rows**.
* **MeasAdder composes definitionally.** `vAll(j,x)` at `j = n-2` is exactly the composite of the
  three sub-gadget `ensures`, and the loop `gidneyMeasInteriorRev(n-2-k, cb+1+k)` walks
  `n-2 … 1`, matching `vRevSeg`'s recursion.
  ⚠ Still ABSENT in the corpus: the `vRevSeg` / `vAll` value chain, and a `measAdder_lower` pin.
  ⚠ `finalCxCascade` is declared `q: 3*n-1` with binder `∀ x < 2^(3*n-1)` but used in a `3n`-wide
  chain; the widening is true (`vCas` touches only wires `< 3n-1`) but is not free.

---

## 4. NON-NEGOTIABLES — each was paid for, several in the last session

1. **The obligation must BE the parse.** Never hand-write a Lean `def` for something a `.prog`
   states, and **`#eval` a block's shape before believing any prose about it — including your own,
   including a repo docstring.** Docstrings in this tree have produced *four* false verdicts.
2. **A `.prog` edit does not rebuild the module that parses it — AND NEITHER DOES `touch`.**
   Lake hashes CONTENT. Measured again last session: edit + `touch` + rebuild gave `LAKE_EXIT=0`,
   0 errors, 3724 jobs, and the parsed constants still held the **OLD text** (`Replayed`, not
   `Built`). **Force it by deleting the artefacts**, then grep the log for `Built`:
   ```bash
   rm -f .lake/build/lib/lean/FormalRV/QParamSpec/Corpus/<Lane>/Proof.{olean,trace,ilean}
   lake build <Module>          # then: grep -E "Built|Replayed" — `Replayed` is FAILURE
   ```
   **Then `#eval` the parsed constant.** Knowing this trap did not catch it; the `#eval` did.
3. **Name the theorem after the block** — `<blockName>_correct`. An abbreviated stem is invisible
   to the ledger and has silently cost a row twice.
4. **Ship a `_row_is_satisfiable` that SUPPLIES the lowering**, at a NON-DEGENERATE point. State
   which parameter and why it is real. Caught three times: an empty `foldl`, `a = 0` making a DJ
   oracle all-`cskip`, a compile-time `if` taking one arm only.
5. **`#print axioms` against the BUILT oleans** — `[propext, Classical.choice, Quot.sound]` and
   nothing else. ⚠ **Never `native_decide`**: it adds `ofReduceBool`. ⚠ `SpecBlock`/`SExpr` have
   **no `DecidableEq`**, so `decide` fails to synthesise; route `≠` through `rfl` pins.
6. **Use the lane's own `prog_env` / `qparmspec_def` constants.** `groverGenv`, `lookupGenv`,
   `maGadgets`-from-elsewhere are hand-built siblings and a proof over one is not about the corpus.
   **This is still the single most common failure.**
7. **Capture `${PIPESTATUS[0]}`.** `lake … | tail` reports *tail's* status, and a background task
   reported "exit code 0" for a build whose `LAKE_EXIT` was `1`.

---

## 5. ⚠⚠ THIS WORKTREE IS SHARED, AND IT FOUGHT THE LAST SESSION HARD

* Another session committed **6+ times** underneath and left `FormalRV/QParamSpec/Parser.lean` —
  the module that parses every `.prog` — **modified and rebuilding**.
* **Seven olean deletions mid-probe.** Each presents as `object file … does not exist` or
  `failed to open file …: 2` and is **indistinguishable from a real failure**. Before believing any
  "does not compile", re-run it against a settled build.
* **The real diagnosis was a file-lock deadlock**, not churn:
  `failed to delete '…\Grover.olean': 5` — Windows `ACCESS_DENIED`, because the other session's
  `lean.exe` had it mapped. **Two concurrent `lake build`s on one `.lake` cannot both win;
  retrying does not fix it.** It converged only when the other session paused.
* **`git log -3` before blaming yourself.** Commit early to defend your work.
* Lanes move mid-session. If a script's numbers drop, suspect a move before suspecting a
  regression — see §7.5.

---

## 6. CONSOLIDATION DEBTS (goal 2)

* **Move `mcz`'s `ConjBy`/`PermAct` to `Corpus/Rail.lean` §13.** Marked `⚠ RAIL MATERIAL` in
  place. Move them the moment a second row wants them, so a third copy is never written.
* **Fix `Rail` §11's `ampAt` docstring** — it claims `gadgetPaper` needs `Ket.ampAt`. **It does
  not** (`α(x)` is an `SExpr`). Text-only but needs a Rail rebuild, which cascades.
* **Do not re-derive** the release calculus or `Meaning.bandReadsProb` — a duplicate of the latter
  was shipped and deleted once already.
* **`Corpus/Lookup/` has no `Proof.lean`** and `40_Lookup.prog` is the one corpus `.prog` with no
  `qparmspec_defs` table. Its three rows are **unstatable**, not unproved.
* Rail §11 is **complete for the corpus**; `Ket.ampAt` has no consumer. Do not build for it.

---

## 7. HARDEN THE DESIGN (goal 3) — the gaps that decide whether any of this means anything

### 7.1 `specTriple` cannot express a measuring block with a Σ `ensures` — **the big one**
`asWriter = none` sends the row to a full `dim`-wire rank-one density equality, but a measured
block leaves a MIXTURE on record wires the `ensures` grammar cannot name (`|x⟩_c[…]` is illegal).
So the equality is **false by construction**. Blocks `gadgetPaper` + all three Lookup rows.
Two candidate readings — decide with compiled evidence, not taste:
  (i) **partial trace** over unnamed wires; (ii) **projector stabilisation generalised from a
  writer to a general ket** (`P ρ = ρ` with `P = ketOuter ⊗ I`), the exact analogue of what
  `satisfiesWriter` already does — and it needs no partial-trace theory.
⚠ Constraints: the `some w` branch must be UNTOUCHED (50 proved rows depend on it), the `none`
branch must stay a real obligation, and `Assertion.toVec` yields a FULL `dim`-wide vector padded
with `|0⟩` — so you must be able to COMPUTE an assertion's named wires. Prototype it as a NEW
definition beside `specTriple` first; it compiles without disturbing anything.
⚠ Cost: `QParamMeaning.lean` is imported by the whole corpus. Blast radius is a full rebuild.
⚠ **Payoff is ONE statable row** (`gadgetPaper`), not four — the other three need the Lookup lane
to exist first. Decide whether that is worth it *before* starting.

### 7.2 `Com.control?` has NO adequacy theorem — blocks `shor`
`FormalRV/Core/ControlCompile.lean` (⚠ **not** `FormalRV/QParamSpec/Core/…`) says so in terms, and
adds that the file it used to cite, `FormalRV/QParam/CtrlRewire.lean`, **has never existed**. The
lowering SUCCEEDS, so the hole is *adequacy*, not compilation: **no theorem says the term
`Com.control? c C` MEANS the controlled channel of `C`.** What is missing is the `Com`-level lift
through the `useq`/`cskip` arms; `SQIRPort.control_compile_adequate` is per-leaf.

### 7.3 There is no wire-relabel congruence for `Circ`/`BaseCom` — blocks `qftInv`, and generalises
The corpus's `qftInv` is an ASCENDING ladder (controls below target) plus a trailing reversal
cascade. The tree's verified `ExH.iqftLadder` is DESCENDING with no swaps; an `#eval` equality
between the two ground terms printed **FALSE**. The corpus term is the wire-MIRROR of the verified
one, and **nothing in the tree proves that relabelling wires preserves semantics.**
Also: every verified IQFT lemma is pinned at `dim = n, off = 0`, while the corpus needs
`base + n ≤ dim` — padding on BOTH sides, and the two existing padded lemmas cover one side each.
`ExH_QFT.lean`'s own header calls this open and names it **PATH GAP 2**.
★ **A relabel congruence would be reusable far beyond `qftInv`** — it is the general reason a
corpus circuit cannot be transported to a verified library circuit. Consider it on its merits.

### 7.4 `_correct` is only the STATE half — `outcomes` is not folded into `specTriple`
`Meaning.specOutcomes` EXISTS but is a separate column, so a green row says nothing about
measurement statistics. Only `dj` has a proved Born column (`CorpusDJ.djC_outcomes` — the worked
example, six borrowed steps). `mz` carries an `outcomes` line its row does not cover; the survey
warns about it. ⚠ `mz`'s Born read is blocked by a READER defect, not a spec defect: `dropRecBase`
DELETES a gadget's `#rec` while `ctxOf` re-adds the declared `q:` width, so `Pr[c[cb] = …]` reads
wire `q0+1+cb`, which the circuit never touches. **Scope that fresh — it was never costed, and the
two halves of the repo disagree about which side is wrong.**

### 7.5 ★★ THE TOOLING ITSELF WAS THE LEADING SOURCE OF FALSE CONFIDENCE
Three ledger defects were found and fixed last session, and **two of them were HIDING work**:
* the slot guard globbed `Corpus/*/` and stopped seeing lanes that moved to `Audit/` —
  refusals `10 → 1`, **exit code unchanged**;
* the survey globbed `FormalRV/QParamSpec` and a lane move dropped **ten PROVED rows** —
  `50 → 40`, **exit 0, no warning**;
* the slot guard could not see a gadget that measures only THROUGH A CALL — 46 such units.

**The generalisable lesson: A GLOB ROOTED AT ONE SUBTREE IS A HARDCODED PATH WITH EXTRA STEPS.**
The survey now **follows the `qparmspec_def` binding**, which the elaborator checks, so a lane that
moves without updating its binder breaks the BUILD rather than the ledger. Prefer that pattern.
⚠ **Read the COUNTS, not the verdict.** A partially-disabled guard that still finds one refusal
exits 1 exactly like a working one.
⚠ And **do not ship a noisy guard**: folding the 46 call-only wrappers into REFUSED took it
`10 → 33`, but 24 carried `base=<literal>` — flagged for want of a base, not on the merits. They
are REPORTED, not refused, with the gap stated. A gate that fails on everything gets ignored,
which is worse than one that is vacuously green.

---

## 8. STILL OPEN FROM LAST SESSION

* **Nine slot-guard refusals remain**, all in `60_GE2021` / `70_Gidney2025` / `80_CainXu2026` —
  the same false-spec class, in lanes never examined. Out of scope for the design corpus, but they
  are real.
* **46 call-only measuring wrappers are reported but undecided.** Deciding them needs a
  **direction-aware** rule: for `gidneyMeasReverse[q: 3*n, c: cb+n]`, the conjunct `cb + n ≤ dim`
  names a base root AND a `q:` symbol, so the present SYNTACTIC rule would call it CLEAN — but the
  separation it needs is `3*n ≤ cb`, a bound in the OPPOSITE direction.
* **Five recon lanes from last session were never adversarially verified** (the refuters all died
  on a session limit). Treat their ingredient lists as leads. Historical survival rate of unrefuted
  lists in this tree: about one in twenty.
* `gadgetPaper`'s mathematics is SOUND — `Rz(q,0)` is `Z` (`Parser.lean:1272` parses `Z(q)` as
  exactly that), and the Z-mask is load-bearing: it cancels `(-1)^{p(x)}` on the `m=1` branch.
  The spec is TRUE on the data band and ancilla; only the unnameable record wire fails. So it has
  exactly one defect (§7.1), not two.

---

## 9. METHOD

**Nearly every real finding comes from running something, not from reasoning about it.** Last
session: an `#eval` beat two pieces of my own prose; a negative control caught a repair that a
green build said had landed; a guard I had just fixed turned out to have a second, different hole.
**Four of my own claims needed correcting and none was caught by thinking harder.**

* When you delegate, make verifiers **recompile rather than trust**, and **count survivors rather
  than successes**. A merge that keeps three copies of a deduped lemma still compiles green.
* **Never plan a row off an unverified ingredient list.** A lemma that exists but is stated over a
  different `genv`, or at one witness where the row needs `∀`, is the norm.
* **Commit early and often** — this worktree is shared and uncommitted work has been swept into
  another session's commit.
* If a guard's numbers move in your favour, **find out why before believing it.**
