# CLOSE THE REMAINING CORPUS SPECS

**Read this file, then `MEMORY.md`'s standing rules. Do not quote a number you have not run.**

```
python scripts/survey_basis_rows.py          # the ONLY number you may quote
python scripts/check_record_slot_disjoint.py # measuring blocks whose spec cannot be true
```

**State at 2026-08-24: `50` rows proved** — 34 basis + 16 phase/measuring.

⚠ **THE DENOMINATOR IS NOT STABLE, SO QUOTE THE SURVEY, NEVER A REMEMBERED NUMBER.** It read
`50 of 63` for most of 2026-08-24 and now reads `50 of 95`: another session added an untracked
32-block lane (`Corpus/CainXu2026/80_CainXu2026.prog`) with no `Proof.lean`. Nothing was proved or
unproved by that — but a handoff that hardcodes "63" starts lying the moment the corpus grows,
which is why this file does not. **The 13 rows §1 sorts are the 13 open rows of the SIX design
files**; `CainXu2026` is a separate lane with its own owner and is out of scope here.

---

## 1. THE ONE THING TO UNDERSTAND BEFORE PLANNING

**The remaining 13 are not 13 rows of glue.** Four of them are blocked on machinery that does not
exist, and no amount of proving effort moves them. Sort every row into a bucket before you start:

| bucket | rows | what it needs |
|---|---|---|
| **A. reachable through the existing rail** | `measAdder`, `gidneyAddMeasured`, `qftInv`, `groverProgram` | glue; use the worked examples in §3 |
| **B. blocked on ONE `.prog` fix** | `groverStep`, `groverIterate` | see §4a — one edit unblocks both |
| **C. blocked on a `specTriple` extension** | `gadgetPaper`, **`lookup`, `unaryQROMCoh`, `unaryQROMSegCoh`**, and every future measuring block | see §4b — **HIGHEST LEVERAGE: this is now FOUR rows, not one** |
| **D. blocked on missing semantics** | `shor` | see §4c — a construction job in the QPE layer |

Plus `mz`'s `outcomes` column (§4d). **Say which bucket a row is in when you report on it.**

---

## 2. NON-NEGOTIABLES (each was paid for in this codebase)

1. **The obligation must BE the parse.** Never hand-write a Lean `def` for something a `.prog`
   states. And *the SHAPE of an obligation is the parse too* — `#eval` a block's `assumes` before
   believing any prose about it, including your own. This cost a whole turn: I read a `.prog` line
   plus my own docstring, concluded `mcz` needed a new `Ket` arm, and was wrong. One `#eval`
   settled it. See `alpha-of-x-is-an-sexpr-not-the-ampAt-ket-arm`.
2. **Name the theorem after the block.** `<blockName>_correct`. An abbreviated stem is invisible to
   the ledger and **silently cost a row twice in one session** (`gmfr_`, `gdiff_`). Both times the
   only tell was the printed total coming in one below hand arithmetic.
3. **Ship a `_row_is_satisfiable` witness that SUPPLIES the lowering**, at a NON-DEGENERATE point.
   A witness at an empty loop range, a zero-width band, `k = 0`, or an all-zero secret proves the
   row about nothing — and looks like diligence. This has been caught twice: an `n = 3` witness
   whose `(List.range m0).foldl` was the empty fold, and `a = 0` making a DJ oracle all-`cskip`.
4. **`#print axioms` against the BUILT oleans.** Expect `[propext, Classical.choice, Quot.sound]`.
   ⚠ `lean_verify` has reported a *stale* `sorryAx`; a fast "N jobs" green is a REPLAY, not a build
   (a verifier caught exactly that this session — "0 built, 166 replayed" — and re-elaborated from
   source instead).
5. **Fix a defective spec rather than widening the language** — but check WHICH half is wrong
   first. Seven specs were found false this session; one of them (`mz`) looked like a missing
   `requires` conjunct and was actually a missing *parameter*.
6. **This worktree is SHARED.** Commit to defend your work — uncommitted changes have been swept
   into another session's commit here. `git log -3` before blaming yourself for a break.

---

## 3. THE WORKED EXAMPLES — read these before writing anything

| example | file | what it demonstrates |
|---|---|---|
| `mcz_correct` | `Corpus/Grover/Proof.lean` | Σ-with-amplitudes, the `∀α` binder, a `define` applied in the `ensures`, BOTH arms of a compile-time `if`, and `ConjBy`/`PermAct` — which build the conjugating matrix compositionally out of the lowering's own shape, so nothing is ever re-associated |
| `groverOracle_correct` | same | an X-mask conjugation around `mcz`; how to reuse the above |
| `mz_correct` | `Corpus/Primer/Proof.lean` §15 | a MEASURING row through the release calculus |
| `djC_correct` + `djC_outcomes` | `Corpus/DJ/Proof.lean` | a whole PROGRAM, and the only proved Born column |

★ **Rail §11 is COMPLETE for the corpus** — `w`/`smul`/`sum`/`add` span every `assumes`/`ensures`
looked at. `Ket.ampAt` is uncovered and has **no known consumer**; do not build a lemma for it "to
finish the section". (Rail's own §11 docstring still claims `gadgetPaper` needs it — **that is
wrong**, verified by `#eval`; fixing that docstring is an owed item.)

★ **The release calculus is BUILT** (`MeasAdderAncilla.zeroAt_mzInto_cell`, `ez_mzInto`,
`Meaning.satisfiesWriter_ketConst_of_support`, `outer_conjTranspose`). Do not re-derive it. Measure
an import before refusing one: `ZeroAt` is already in scope via `Grover.lean`.

---

## 4. THE FOUR CONSTRUCTION JOBS

### 4a. `l1Update` — ✅ **FIXED 2026-08-24 (`e4bb41dc`)**, rows still open

The defect below is repaired; `groverStep`/`groverIterate` are now provable against a spec that
means what it says. They are bucket **A**. What follows is kept because it is the diagnosis.

### 4a-was. `l1Update` — a function-valued `define` applied to a function-valued `define`

`20_Grover.prog:27`: `define l1Update(n, s, α)(x) = grvNegDiffuse(n, grvMark(s, α))(x)`. `SExpr`
cannot express this: the inner `grvMark(s, α)` parses as a plain `SExpr.app` bound into
`Ctx.vars`, while every `α(y)` reads `Ctx.amps`. **The oracle is silently discarded and `s` is
ignored.** Two agents independently compiled `gr_l1Update_ignores_s`. `groverStep` and
`groverIterate` are field-for-field identical blocks (`grStepReq_is_grIterReq`), so **one fix
unblocks both**. A compiled replacement bridging to `GroverL2.l1Update` exists in scratch
(`l1UpdateFixed_value`). ⚠ After editing that `.prog`, REBUILD `Corpus/Grover/Proof.lean` — three
proved rows pin their parses by `rfl` and a `.prog` edit can turn a green row red.

### 4b. `specTriple` needs a RECORD-MARGINAL reading — **highest leverage**

`gadgetPaper` is FALSE as stated, and the refutation compiles. `QParamMeaning.lean:711-719`: an
`ensures` whose `Assertion.asWriter` is `none` lands in a **full `dim`-wire density equality**. But
the gadget measures, so the outcome stands on a record wire — and the grammar forbids naming it
(`|x⟩_c[…]` is not legal). No `ensures` ket can describe the post-state, so the equality cannot
hold. **This is not specific to `gadgetPaper`: it blocks every measuring block whose `ensures` is a
`sum`/`add` ket.** The fix is a marginal (trace-out the record band) arm in `specTriple`, and it is
worth more than any single row.

★★ **CONFIRMED AND WIDENED 2026-08-24: this blocks ALL THREE `40_Lookup.prog` ROWS TOO.** Three
agents converged on it independently. A `Σ`-ket `ensures` makes `asWriter = none`, so `specTriple`
compares against `toVec * toVecᴴ` — **rank one by construction** — while the measured X-basis
AND-uncompute yields a `2^(2^d−1)`-term MIXTURE on record wires the `ensures` never names. Every
other measuring row escapes only because its `ensures` is a bare WRITER, whose stabilisation arm
ignores the record band; a `Σ` cannot. ⚠ `lookup` is *refuted* (a compiled `¬ specTriple`);
`unaryQROMCoh`/`unaryQROMSegCoh` are strongly evidenced but **NOT** refuted — do not cite them as
proved-false. **Do not spend a session on these three before this arm exists.**
◻ Two further spec defects found and left unfixed: `unaryQROMCoh`/`unaryQROMSegCoh` need a LOWER
bound on `cb` (`qWidth ≤ cb`) — the current `cb + 2^d − 1 ≤ dim` bounds the record COUNT, never the
BASE, and a `cb = 0` collision compiles that every conjunct admits; `lookup` needs
`ctlW + 2^d ≤ dim`. Neither rescues a row.

### 4c. `shor` has no semantics to reason about

Its `m` controlled multipliers compile through `Com.control?`, which has **no adequacy theorem**
(`Core/ControlCompile.lean:242-249` says so in terms). `SQIRPort.control_compile_adequate` is
per-leaf; what is missing is the `Com`-level lift through `Com.control?`'s `useq`/`cskip` arms.
Until that exists the row has nothing to stand on. ★ The `outcomes` mathematics is already done and
axiom-free — `BQAlgo.Shor_correct_with_sqir_verified_modmult_usable`, at the same multiplier family
`modMulMCP` is proved to be. ⚠ A recon claimed `shor`'s outcomes line is FALSE because
`measurePhase` is called with `cb = 0`; **that is refuted** — `resolveRecArgs` (`Parser.lean:2543`,
inside `parseChecked`) rewrites a surface `0` to the program's `q:` width. `shor` is a PROGRAM and
the gadget base defect does not touch it.

### 4d. The placement fix — `mz`'s `outcomes`, and the owner's convention

**Owner's convention:** classical bits are 0-based **per unit**, consecutive, start at 0, and are
**NEVER REUSED**; PPM carries a **second** such set; ancillas always start `|0⟩`. A record write
lowers to an **XOR into a 0 slot**, so a second write ERASES the value — no-reuse is load-bearing,
not stylistic. `Parser.checkFile` enforces slot-vs-slot but **nothing compares a slot against the
`q:` band**; `scripts/check_record_slot_disjoint.py` now fills that gap.

The two halves disagree for GADGETS: `dropRecBase` (`Parser.lean:956`) DELETES a gadget's `#rec`,
while `ctxOf` (`QParamBinding.lean:140`) adds the declared `q:` width for every block. ⚠ **An
earlier note in this repo recommends fixing the SPEC side (`rbase := 0`). Under the owner's
convention that is BACKWARDS** — a record can never legitimately sit on a data qubit, so the
CIRCUIT half is the wrong one. Scope it fresh; it was never costed.

---

## 5. WHAT ELSE IS OWED

* **10 real refusals** from `check_record_slot_disjoint.py`, all in `60_GE2021.prog` /
  `70_Gidney2025.prog` — the same false-spec class, in lanes never examined. Seven further gadgets
  are reported separately as having *no spec block at all* (they are cross-file duplicates; that is
  `check_prog_no_dup_gadget.py`'s baseline of 21, not this guard's business).
* **Move `mcz`'s `ConjBy`/`PermAct`** to `Corpus/Rail.lean` §13. They are marked `⚠ RAIL MATERIAL`
  in place; move them the moment a second row wants them, so a third copy is never written.
* **Fix Rail §11's `ampAt` docstring** (see §3). Text-only, but needs a `Rail` rebuild.
* `mz`'s `outcomes` and `dj`'s are the only Born columns in play; `djC_outcomes` is the worked
  example (six borrowed steps: channel → `recBandAssign_rec` → `proj_minusAt_eq` →
  `bandProj_recWires_support` → `bandReadsProb_of_support` → `trace_minusAt`).

---

## 6. HOW THIS SESSION ACTUALLY MADE PROGRESS — the method, not the trivia

Nearly every real finding came from **running something**, not from reasoning about it. A `#eval`
beat two pieces of my own prose. A verifier found a fifth false spec in output I had already been
given and skimmed. A merge caught a pin that had gone *false* mid-flight because another commit
landed underneath it. A guard I wrote was wrong in a way only running it revealed — twice.

Four of my own claims needed correcting; **none was caught by thinking harder about them.**

So: when you delegate, make the verifier **recompile rather than trust**, and make it **count
survivors rather than successes** (a merge that keeps three copies of a deduped lemma still
compiles). Of roughly twenty ingredient lists agents produced this session, **exactly one survived
adversarial checking** — a lemma that exists but is stated over a different `genv`, or at one
witness where the row needs `∀`, is the norm rather than the exception. Never plan a row off an
unverified list.
