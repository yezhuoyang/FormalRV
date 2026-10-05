# PROMPT — execute `PLAN_ARITHMETIC_PORT.md`

Paste everything below the line into a fresh session.

---

You are continuing a refactor in `c:\Users\yezhu\Documents\FormalRV` (Lean 4 + Mathlib, Windows,
branch `refactor/vanilla-shor-program-layer`).

## READ FIRST, IN THIS ORDER — do not skip, do not skim

1. `FormalRV/QParamSpec/QParam/PLAN_ARITHMETIC_PORT.md` — **the plan you are executing.** Its §1
   (the five holes) and §5 (standing traps) are the two sections that decide whether your work
   counts.
2. `FormalRV/QParamSpec/QParam/GRAMMAR.md` — the QParam/QParamSpec surface syntax.
3. `FormalRV/QParamSpec/QParam/TRANSPLANT.md` — the two obligations §12c reduces a row to.
4. `FormalRV/QParamSpec/CorpusRail.lean` §12, §12b, §12c, §12d — the `Gate`-IR bridge you will ride.
5. `FormalRV/QParamSpec/CorpusShor.lean:1279 adder_meets_its_spec` and everything it depends on —
   **the measured row template.** 12 obligations, ~229 row-specific lines. Do not invent a shape;
   copy this one.

## THE GOAL, AND YOUR SCOPE THIS SESSION

**The goal of the whole refactor:** every gadget under `FormalRV/Arithmetic/` gets a `.prog` file in
QParam syntax, and its semantic correctness is discharged as a QParamSpec spec row on the canonical
path (`Circ → elabAt → toBaseCom → c_eval`, via `CorpusRail`) — never as a bare Lean theorem
standing beside the block.

**Your scope this session is S0 and S1 only.** Do not write a single new gadget body until S1's
decision gate has passed. The plan is ~130 gadgets and ~55 rows; committing to that shape before
testing its load-bearing assumption is the one mistake that cannot be undone cheaply.

### S0 — MEASURE AND FREEZE. No `.lean` or `.prog` edit in this stage.

Partition all **237** circuit-valued defs under `FormalRV/Arithmetic/` into four disjoint lists,
one row per def, with FILE:LINE evidence for each:

| list | meaning |
|---|---|
| `PORT` | gets a `.prog` gadget **and** a state spec |
| `RESOURCE-ONLY` | the 16 deliberately-wrong / count-only twins — `resource:` line, no `assumes`/`ensures` |
| `EXCLUDED-BY-RULE` | `Gate→Gate` transformers, index relabellers (those **are** `@ map`), dead aliases |
| `ALREADY-CARRIED` | has a corpus twin — each marked `PINNED` (a `rfl` pin exists) or `CLAIMED-UNPINNED` |

Deliverables:
- `FormalRV/QParamSpec/QParam/ARITH_PORT_LEDGER.tsv` — `name, file:line, IR, list, evidence`
- `scripts/checks/check_arith_prog_pairing.py` — fails if a `PORT` row has no gadget, or a gadget has no
  ledger row
- `scripts/checks/check_prog_no_dup_gadget.py` — fails if a gadget name is declared in two `.prog` files
  after `use` expansion. **It must report 21 today.** If it reports anything else, your `use`
  expansion is wrong — fix the script, not the number.

⚠⚠ **The ~42 `CLAIMED-UNPINNED` correspondences are the highest-risk item in the refactor.**
`CorpusShor.lean:17-26` records that **six** `Shor` gadgets carried a *silently wrong* circuit
until 2026-08-23 — they passed bare `q`/`c` where formals were expected, and **a free name in a
gadget body elaborates to `0`**. Diff each claimed correspondence body-for-body against its Lean
def, or demote it to `CLAIMED-UNPINNED` and say so. Never upgrade a name match to a pin by
inspection.

### S1 — GIVE §12c ITS FIRST CONSUMER. **This is a decision gate, not a deliverable.**

`specTriple_of_gate_transplant` (`CorpusRail.lean:1284`) has **zero consumers** — verify this
yourself first:

```
grep -rn 'specTriple_of_gate_transplant' --include=*.lean --include=*.md . | grep -v worktrees
```

Expect exactly two hits: its own definition, and one prose sentence at `TRANSPLANT.md:26`.

That theorem is the entire economy of this refactor — it is what lets a row *quote* an existing
`Gate.applyNat` theorem instead of re-proving arithmetic. Nothing has ever consumed it.

**Do this:** re-derive **one already-proved row** through §12c and measure the line delta against
the hand-rolled version. Recommended candidate: `prepConst_correct` (`CorpusShor.lean:2676`) — it
already quotes `cuccaro_prepareConstRead` through `abbrev ccPrep` (`CorpusShor.lean:3804`), so
`TRANSPLANT.md`'s obligations (A) the encoding bridge and (B) the old theorem are the only new work.

Then close the **3 OPEN basis rows** that need no new rail capability:
`modMulConst` and `modMulInPlace`. (`modMulMCP` is **deferred** — it needs the placement rule, which
is stage S6. Do not attempt it.)

**Acceptance:**
```
grep -c specTriple_of_gate_transplant FormalRV/QParamSpec/Corpus*.lean     # ≥ 1
python scripts/surveys/survey_basis_rows.py                                        # Shor → 26 / 22 / 21
```

**⚠⚠ THE REVERSAL CONDITION — this is why S1 exists.** If the §12c transplant does **not** reduce
the row (if it costs as much as or more than the hand-rolled proof, or if obligation (A) turns out
to need per-row mathematics), then **STOP. Do not proceed to S2. Report the measurement and
re-plan.** The whole plan assumes "the row quotes and proves no arithmetic". If that is false,
~130 gadgets is the wrong shape, and finding out here costs one row instead of fifty.

## HARD RULES — violating one disqualifies the work, not merely degrades it

1. **THE OBLIGATION MUST *BE* THE PARSE.** A row is discharged about a `qparmspec_def` constant read
   out of a `.prog` file. A theorem proving the same mathematics beside the block closes nothing.
   A hand-written Lean `Circ` is legal **only** if pinned to the parse by `rfl`.
2. **NEVER ADD SPEC SYNTAX.** If a gadget cannot be expressed, the spec is defective — fix the spec,
   or record a refusal with a FILE:LINE reason. Do not extend the grammar.
3. **ONE CANONICAL PROOF PATH.** New rail capabilities go in `CorpusRail.lean` as a new numbered
   section. A separate file would be a second rail.
4. **NEVER RE-DERIVE THE ADDER.** The whole Cuccaro family is closed
   (`MAJ`/`UMA`/`MAJinv`/`majChain`/`umaChainRev`/`majChainInv`/`adder`). `FormalRV/Arithmetic/`
   holds 2,183 theorems with zero `sorry` — it is the SOURCE a row quotes, not something to redo.
5. **DELETE BY CONSUMER COUNT, never by docstring.** And count consumers with word-boundary-exact
   greps that exclude `.claude/worktrees/`.
6. **SHIP AN `_is_satisfiable` WITNESS** with any new hypothesis stack. An unsatisfiable hypothesis
   passes every gate in this repo.

## STANDING TRAPS — each of these has cost a previous session hours

1. **A `.prog` edit does NOT invalidate the `.olean` of the module that parses it, and `touch` does
   not either** (lake hashes content). Every acceptance run must explicitly rebuild
   `QParamFromProg.lean`, `FromProg.lean` and every `Corpus*.lean`. This is why CI uses
   `lake env lean`, not `lake build`, for `ParserCheck.lean`.
2. **`lake build … | tail` reports *tail's* exit code** — a FAILED build announces "exit 0". Read
   the build's own status.
3. **A rename or an addition silently disables `scripts/check_*.py`.** Three have hardcoded file
   lists (`survey_basis_rows.py:29 FILES`, `check_gadget_body_scope.py:20 DESIGN`,
   `check_one_grammar.py`). Read the COUNTS, never the verdict.
4. **Free names in gadget bodies elaborate to `0`** and pass `parseChecked`. Run
   `scripts/checks/check_gadget_body_scope.py` on anything you touch.
5. **`@ map` injectivity and image-in-range are NOT enforced.** `map collapse()(i) = 0` and
   `map blast()(i) = i+1000` both parse-and-check clean today.
6. **Other sessions edit this worktree while you work**, and they reset files. Get a restore point
   first and **commit to defend**. Run `git log -3` before blaming your own change. A duplicate tree
   at `.claude/worktrees/agent-*/` doubles raw grep counts unless excluded.
7. **Verify on every rail the edit touches.** Byte-identical output only covers what that output
   depends on; it has hidden two defects here already.
8. **`use` IS real file inclusion** (`Core/SourceLoad.lean:79 expandUses`, called at `:129`) —
   recursive, cycle-refusing, header-hoisting. Do not re-derive this; two prior agents read
   `QParamParser.lean:941` and wrongly concluded nothing reads the file.

## REPORTING

When you finish (or hit the reversal condition), report:
- the four ledger counts, and how many `ALREADY-CARRIED` entries you upgraded to `PINNED` vs left
  `CLAIMED-UNPINNED`;
- the **measured** line delta for the §12c transplant, against the hand-rolled row;
- the live `survey_basis_rows.py` table;
- every claim you could not verify, marked `UNVERIFIED` explicitly.

Do not report a stage complete unless its acceptance command was run and its output pasted. If a
build failed, say so with the output. If you skipped something, say what and why.
