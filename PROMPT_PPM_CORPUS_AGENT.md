# AGENT PROMPT — compile the whole `.prog` corpus to PPM, and consolidate QParamPPM / QParamSpecPPM

**Written 2026-08-22**, handing off mid-stream. Everything below marked *measured* was run; the
commands are quoted so you can re-run them. **Do not inherit any number here without re-measuring —
one of my own measurements in this session was taken against a stale olean and was wrong.**

## THE GOAL, IN ONE SENTENCE

Every `.prog` in `FormalRV/QParamSpec/QParam/` compiles to the PPM layer, expressed in
**QParamPPM** with a **QParamSpecPPM** spec, keeping loops as loops and gadgets as gadgets.

---

## §1 WHAT EXISTS NOW (built this session, all green)

| module | what it is |
|---|---|
| `FormalRV/QParamPPM/Ast.lean` | the language. **AST is `PPMSymN`** — no new IR; ratchet reads PPM=20 |
| `FormalRV/QParamPPM/Parser.lean` | leaves + Pauli products. **Reuses** QParam's `parseExpr`/`parsePred`/`indentOf` |
| `FormalRV/QParamPPM/File.lean` | whole file: `params`, `gadget`, `program[q:,c:]`, `spec` |
| `FormalRV/QParamSpecPPM/Spec.lean` | `specPPMCostOK` — counts the lowered program, compares key by key |
| `FormalRV/QParamSpecPPM/FromQppm.lean` | `qppm_def name from "…"` — the constant IS the parse |
| `FormalRV/QParamSpecPPM/Pins.lean` | corpus bound, shape pinned by `rfl` |
| `FormalRV/QParamSpecPPM/QParamPPM/*.qppm` | 4 examples |
| `FormalRV/PPM/Examples/10_DJ.qppm` | parametric; the three `.ppm` beside it are marked SUPERSEDED |

**Phase L0 is DONE** (`Descent/CoherentPPM.lean`): `PPMSymN` gained `call`, `measP`, `frameP`,
`substE`, `PPMGadget`/`PPMGadgetEnv`, and `eventsIn`. `Circ.toPPMSymN` now maps `.call → .call`.

---

## §2 ⚠⚠ THE BLOCKER, MEASURED TODAY — 7 OF 8 TARGET FILES DO NOT PARSE

```
lake env lean <scratch>/Final.lean     # parseChecked on each FormalRV/QParamSpec/QParam/*.prog
```

| file | state |
|---|---|
| `01_primer` | ✅ parses, `toPPMSymN = true` — **the only one** |
| `10_DJ` | ❌ *"`spec dj:` — this file declares no unit called `dj`"* |
| `20_Grover` | ❌ *"`spec groverProgram:` — no unit called `grover…`"* |
| `30_MeasAdder` | ❌ same shape |
| `40_Lookup` | ❌ *"`define` calls `posSeg(…)`, declared LATER in the file"* |
| `50_Shor` | ❌ *"`define` calls `BasicSetting(…)`, declared LATER"* |
| `60_GE2021` | ❌ *"unknown header line: wExp, wMul, W, …"* |
| `70_Gidney2025` | ❌ *"unknown header line: trunc, maskBits, …"* |

⚠ **Earlier in this session I measured "3 of 8 parse". That was WRONG** — it was taken while
`FormalRV/QParamSpec/Parser.lean` was being served from a stale olean built before the
`Exercise/` → `FormalRV/QParamSpec/` rename. I repaired that module (its imports/opens still named
`Exercise.Core.*`, which no longer exists), and the figures above are from the repaired parser.
**Re-run before trusting even these.**

⇒ **The corpus cannot reach PPM because it does not reach `Circ`.** Three distinct causes, all in
the SPEC READER, none in the PPM layer:
1. **spec unit names** — `spec dj:` vs a program named `program`;
2. **forward-declared `define`s** — the reader requires declaration before use;
3. **unknown header lines** — GE2021/G25 declare parameter lists the grammar does not accept.

⚠ These are in **`FormalRV/QParamSpec/`, another agent's column**. Coordinate before editing.
Fixing (1) may be as small as the `progName` field the parser already has.

---

## §3 THE REST OF THE PATH, ONCE THEY PARSE

Measured on the LIVE corpus (`Exercise/programs/`, 5 files, all parse):

| | before L0 | **after L0** |
|---|---|---|
| descend to PPM directly | 0/5 | **4/5** |
| still refused | all | `Shor` — top-level `prim` + a general `ctrl` |

⚠ **`toPPMSymN`'s green is now WEAKER than it was.** It no longer inspects a gadget's body at the
call site, so a gadget containing `prim` or a general `ctrl` is accepted by the arrow and refused
later, at elaboration, where `eventsIn` yields no events. `Lookup` "passes" only because its
controlled `CCX` is inside a body nobody has looked at yet.

> ⚠⚠ **CORRECTION, MEASURED 2026-08-22 (next session).** The sentence that stood here — "`eventsIn`
> yields no events and **`refusals` counts it**" — was **FALSE**, and the advice "always pin
> `refusalsAt … = 0`" pointed at an instrument that could not see the thing it was named for.
> `refusals : List Event → Nat` takes the ELABORATED events, and an unresolved `.call` produces no
> events at all — so there is nothing for it to count. Measured directly:
> `eventsIn [] … (.call "noSuchGadget" …)` gives `events = 0, refusals = 0`. A dropped gadget was
> **invisible**.
>
> This was not hypothetical. `QParamSpecPPM/Spec.lean`'s `lowerAt` and `refusalsAt` both called
> `PPMSymN.events` — the GADGET-FREE function — so `QppmFile.gadgets` was parsed, stored and never
> read. On the shipped `40_GadgetLoop.qppm` at `n = 3` the whole program lowered to **0 statements**
> (its only statement is a gadget call in a loop) while `refusalsAt` reported **0 refusals**.
>
> FIXED: `PPMSymN.callRefusals` now exists beside `eventsIn` (`Descent/CoherentPPM.lean`) and walks
> the AST to count calls the elaboration dropped; `lowerAt`/`refusalsAt` thread `f.gadgets`. Pinned
> in `Pins.lean` §4, with the empty-environment negative control. **`refusals` and `callRefusals`
> are COMPLEMENTARY — neither alone is sound.**

---

## §4 WHAT IS DELIBERATELY MISSING — do not "fix" these without deciding

1. **No rotation production in the QParamPPM grammar.** A rotation at symbolic depth is what the
   `Circ → PPM` compiler EMITS; a surface form would invite hand-written rotations no `Circ` ever
   produced. ⇒ **DJ's gate phase cannot be written as source**, only its read-off. If you want full
   programs as `.qppm` SOURCE, this is the decision to make first.
2. **No `PPMSymN.place`.** Placement is bounded to `id()` and `shift(e)`; any other `MapExpr` yields
   no events and is counted by `refusals`. A general one needs `Circ.place`'s 12 arms mirrored,
   including its live trap: *"`k` IS NOT A WIRE"* — `RotSym.exp` is a depth, and mapping it is the
   `Rz 5 8`-instead-of-`Rz 5 3` corruption.
3. **No `PPMSymN` printer.** So a `.prog` cannot be EMITTED as a parametric `.qppm`; the `.qppm`
   corpus is hand-written. A printer + `parse ∘ print = id` is what would let §2's corpus be
   generated rather than transcribed.
4. **`requires` is captured, never evaluated.** Needs the `SProp` interpreter from
   `QParamSpec/Core/SpecAst.lean`. Nothing currently claims a precondition holds.
5. **Two resource keys are weak.** `magicT` UNDER-COUNTS (a depth-≥4 rotation consumes further
   magic with no `.useT`); `magicCCZ` has NO SOURCE ANCHOR — nothing emits `.useCCZ`, so
   `magicCCZ: 0` is satisfied by every compiled program and is **evidence of nothing**.

---

## §5 TRAPS THAT COST ME TIME TODAY

1. ⚠⚠ **A stale olean hid a module that could not compile at all.** `QParamSpec.Parser` had been
   un-buildable since the rename and looked green. If a measurement surprises you, check whether
   Lake is replaying. **After editing a `.qppm`/`.prog`, make a CONTENT change to the `.lean` that
   reads it** — source files are not tracked by Lake.
2. ⚠⚠ **Do not refactor a verified path in passing.** Rewriting `events` to delegate broke the four
   `paramPPM = groundPPM` `#guard`s. Put new functions BESIDE verified ones (`eventsIn` beside
   `events`), never through them.
3. ⚠ **`sed`/Python edits fail silently.** Two of mine did not match and I reported success anyway;
   one reached a commit message. Prefer the `Edit` tool, and **verify by running, not by re-reading
   the diff**.
4. ⚠ **`rfl` does not reduce past `partial`.** Anything downstream of `alloc` needs `#guard`.
5. ⚠ **`lake … | tail` reports tail's exit code.** Capture `${PIPESTATUS[0]}`.
6. ⚠ **The namespace is `Exercise.Parser`, not `FormalRV.QParamSpec.Parser`** — deliberate
   filename/namespace divergence. Referencing the path will not resolve.
7. ⚠ **Never instantiate a large check matrix in Lean.** A `rfl` over `bb18`'s 248×248 crashed the
   kernel after 647 s. Prove the LAW parametrically; let Python supply the data
   (`scripts/check_qec_resource_model.py` is the working pattern).

---

## §6 GATES — run all of these, with `PYTHONIOENCODING=utf-8`

```bash
python scripts/check_layering.py
python scripts/check_semantics_rails.py
python scripts/check_one_syntax_per_layer.py     # ★ mine: PPM=20 QEC=15 System=2 — must not grow
python scripts/check_one_grammar.py
python scripts/check_qec_resource_model.py       # Lean's laws vs Python's data
LEAN_NUM_THREADS=2 lake build FormalRV.QParamSpecPPM.Pins
LEAN_NUM_THREADS=2 lake build FormalRV.Descent.CoherentPPM   # the four paramPPM=groundPPM #guards
```

⚠ `check_system_ledger.py` was red at session start and was fixed by another session, not me.

---

## §7 SUGGESTED ORDER

1. **Re-measure §2.** Do not trust it.
2. **Unblock the parse** — talk to whoever owns `QParamSpec/`. Cause (1), the spec unit name, looks
   smallest and unblocks three files.
3. **Then, per file:** `toPPMSymN` → `eventsIn` with the gadget env → `alloc` → count → write the
   `.qppm` with a `resource` line → check `specPPMCostOK` **and** `refusalsAt = 0`.
4. **Decide §4.1** (rotation production) before attempting DJ/Grover as full source — otherwise you
   will get the read-off phase only, as `FormalRV/PPM/Examples/10_DJ.qppm` does today.
5. **A `PPMSymN` printer + round trip** is the highest-leverage missing piece: it turns the corpus
   from transcribed into generated, and gives QParamPPM the `roundTrips` discipline the `.qec`
   surface already has.

---

## §7b SESSION RECORD — 2026-08-22 (the agent that picked this up)

**§2 was RE-MEASURED and its table is CONFIRMED** (all 8, through `SourceLoad.loadProg`).
⚠ My own first re-measurement called `IO.FS.readFile` directly and got a DIFFERENT table — `use` is
implemented in `Core/SourceLoad.expandUses`, at the LOADER, not in `parseFile`. **Measure through
`loadProg` or you are measuring a different object.**

### Landed, each verified by running

| # | fix | effect, measured |
|---|---|---|
| A | `ProgFile.progName` — the parser read the program's name, checked it with `isIdent`, then dropped it; `checkFile` compared `s.unit == "program"` against a literal | **corpus parse 1/8 → 3/8.** `10_DJ` and `20_Grover` now parse AND reach `toPPMSymN` |
| B | `params` continuation lines split into repeated `params` lines in `60_GE2021` / `70_Gidney2025` (no new syntax — both rails already accumulate) | spec rail reads **27 params (was 8)** for GE2021, **37 (was 15)** for G25 |
| C | `PPMSymN.callRefusals`, beside `eventsIn`; `lowerAt`/`refusalsAt` thread `f.gadgets` | see the §3 correction above |
| D | `eventsIn`'s `forRangeDown` was missing `.reverse` | a DESCENDING loop elaborated ASCENDING: `events` `[2,1,0]` vs `eventsIn` `[0,1,2]`, **no `.call` involved**. `Shor.prog` is the file that uses it |
| E | `qppm_file_def` — binds the WHOLE `QppmFile`; `qppm_def` bound only `f.prog` | the `resource` line `specPPMCostOK` checks is now the FILE's, not a copy hand-transcribed into Lean beside it |

**PHASE L0 IS FAITHFUL, and this is the first time it was checked.** Route A (`Circ.expand` then
`events`) vs route B (`.call` preserved, then `eventsIn`) produce **identical** programs:
`10_DJ` 34 events / 92 stmts, `20_Grover` 34 events / 86 stmts, `refusals = 0` both routes.
⚠ `01_primer` "agrees" at 0 = 0 — it has no program, and that row is evidence of nothing.

### ⚠⚠ `FormalRV/QParamSpec/ParserCheck.lean` IS RED AT HEAD — the parser's CONTROL file

13 errors, established by building HEAD's `Parser.lean` (swap hash-verified, restored). Two matter:
* `Unknown constant Exercise.Parser.Err.specDefineNotRead` — a control names a constructor that was
  **never added to the `Err` inductive**;
* a **FAILING CONTROL**: *"header-spec control: a `spec` block in the HEADER was ACCEPTED — the
  silent-loss defect is back"*. A `spec` block above the first `gadget`/`program` line is walked
  past and lost, silently.

⇒ **none of `ParserCheck`'s controls are running.** Not caused by this session; not fixed by it.

### ★★★ THE OWNER SPLIT THE PPM CLASSICAL REGISTER (2026-08-22)

*"PPM needs new measurements record — start a different classical register to store that result, to
differentiate with the measurements in higher program. The convention is still index starting from
0."*

`10_DJ.ppm` was the exhibit: `c0 … c56` held DJ's THREE answer bits interleaved with 54
gate-teleportation outcomes (three per `H`), at indices set by how many rotations preceded them.
The algorithm's result was unnameable. Now:

| register | who writes it | renders |
|---|---|---|
| `p0, p1, …` | the PPM machine's own measurements | `p17 = Measure Z[0]Z[21]` |
| `c0, c1, …` | **`PPMStmt.record`**, one per SOURCE measurement | `c0 := p54` |

Both 0-based. `record` binds zero `p` slots, touches no qubit, and denotes the identity — so
`wf`/`cwidth`/`wfFrom_append` are UNCHANGED and `wfAll = wf && rwf` is the predicate for anything
out of `alloc`. `ExecState.recs` is the record trace, and `ProgSim.Rel` gained a `recs` conjunct:
the encoded program must now compute the same ANSWERS, which the old three fields never required.
⚠ `Alloc.recIdx`, not `.rec` — that name collides with the auto-generated recursor.

### The four REMAINING blockers, each re-measured after A and B

⚠⚠ **RE-MEASURED AFTER THE REGISTER WORK — the list below moved, and not only because of me.**
Another session committed 6 times into this tree mid-run (`0566b7fc` → `ad6bf68f`). Their
`267e132f` fixed the `define`-in-`requires` blocker and **`50_Shor` now parses** (25 gadgets, 26
spec blocks). `progName`, which I had just added, arrived in HEAD from them. **Run `git log` before
claiming a blocker.**

**PARSING: 4/8** — `01_primer`, `10_DJ`, `20_Grover`, `50_Shor`.

Two more parser fixes landed here, both LEXICAL — no production added:
* **wrapped statements + wrapped block headers.** Two decidable rules: a statement whose brackets
  are still open cannot have ended (`joinOpenBrackets`); a `gadget`/`program` header runs until it
  ends with `:` (`joinHeaderLine`, guarded so a malformed header cannot swallow the file). Blocks
  are indentation-delimited, so a continuation was being read as a nested block.
  `70_Gidney2025` needed BOTH — its `ventPhaseup` header balances its brackets one line before it
  ends.
* **`%` was listed spaced (`" % "`).** `60_GE2021` writes `numMults%2`; `*` had already been
  unspaced for exactly this reason and `%` was left behind.

**WHAT IS LEFT — and TWO OF THE FOUR ARE RULINGS, NOT BUGS:**

1. ⚠⚠ **`30_MeasAdder` + `40_Lookup` — THE TWO CORPORA DISAGREE ABOUT WHAT A RECORD-BASE ARGUMENT
   MEANS.** Live writes the PHYSICAL base — `gidneyAddMeasured(n, 3·n) @ id()`; the new corpus
   writes the SURFACE base — `gidneyAddMeasured(n, 0)`. §9.6 rules that the physical base is
   "resolved by the elaborator, **never written here**", so the NEW corpus is conformant and the
   checker implements the LEGACY convention. The fix is to rebase record-base call arguments by
   `recBaseVar` **and migrate the five live files together**; the elaborated `Circ` ought to come
   out identical, but that must be MEASURED, not assumed. Not done here — it is a cross-corpus
   migration over files that many Lean proofs bind.
2. `60_GE2021` — a real CORPUS defect, now correctly diagnosed: `regWidth(…)`, a `define`, appears
   in a wire index, which §9.3 forbids outright. The message names the repair (pass the value as a
   parameter); making it changes what the file declares.
3. `70_Gidney2025` — needs a RULING. `requires … ∧ c[mBase, mBase + stride*width : stride) = mr`
   uses a STRIDED BAND READ as a term. §6 defines `cband` for STATE ASSERTIONS only; whether it is
   also a term in the proposition language is unstated, and inventing it would be adding spec
   syntax.
4. `60_GE2021` declares **TWO** `program` blocks (`ge2021Ideal`, `ge2021Semiclassical`) and
   `ProgFile` holds one — the second silently REPLACED the first. Now refused loudly. Needs
   `ProgFile` to carry a list.

⚠ A `.prog` in `FormalRV/QParamSpec/QParam/` is **not covered by `check_one_grammar.py`** — it
reports "5 .prog file(s)", i.e. `Exercise/programs/` only. The new corpus has no grammar gate.

---

## §8 THE TWO OWNER DECISIONS STILL OPEN

* **The bridge system** for cross-code merges at QEC — `08_merge_cross_code.qec` is knowingly
  under-counted, and says so.
* **One-basis vs two-basis extraction ancillas** — the tree counts both (`2d²−1`, reproducing the
  proved `patchPhysQubits surface27 = 1457`); Cain–Xu count one (`1.5d²−0.5`). **~25% of every
  `phys_qubits` number.** `extractionAncOneBasis` sits beside `extractionAnc` so the gap is
  computable.
