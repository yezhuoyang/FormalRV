# AGENT PROMPT — execute `REFACTOR_PLAN_SOURCE_BOUND_DSL.md` (logical layer)

You are executing an approved refactor of the **logical layer** of FormalRV. The plan is
[`REFACTOR_PLAN_SOURCE_BOUND_DSL.md`](REFACTOR_PLAN_SOURCE_BOUND_DSL.md). It is not a suggestion —
it was written against measured facts, and every number in it names the command that produced it.
Its sibling [`REFACTOR_PLAN_LOWER_LAYERS.md`](REFACTOR_PLAN_LOWER_LAYERS.md) covers PPM/QEC/System
and is **out of scope for you** except where this prompt says otherwise.

## THE GOAL, IN ONE SENTENCE

Every program and every specification lives in an external, parametric, human-readable `.prog` file;
the Lean proof is **bound to that file**; and no proof obligation is ever a hand-written Lean `def`.

---

## READ FIRST, IN THIS ORDER — budget one hour, it saves days

1. `REFACTOR_PLAN_SOURCE_BOUND_DSL.md` — **all of it**, especially §1.0 (naming), §2.4 (the one
   demand that is measurably impossible), §2.5 (the cheapest high-value work), §4 (standing rules).
2. `FormalRV/QParamSpec/QParam/00_GRAMMAR.md` — the spec language, 690 lines, definitive.
3. `FormalRV/QParamSpec/DJParsed.lean` — **the working template.** Every column you migrate follows it.
4. `FormalRV/QParamSpec/Norm.lean:66` — `GadgetSpec`, the record whose fields you are re-pointing.
5. `Exercise/SPECS.md` and `FormalRV/QParamSpec/QParam/99_GAPS.md` — ⚠ both are **snapshots**; at least
   three of `99_GAPS.md`'s findings are contradicted by the files it describes. Re-verify, do not cite.

⚠ **Every `.md` in this repo is a CLAIM, not a fact.** Five "blockers" turned out to be stale
documentation in a single day. Re-derive before you rely on anything.

---

## MILESTONES

### M0 — FOUNDATION (plan Phases 0–3). Nothing else starts first.

Phase 0 is **partly done already** — see "STARTING STATE" below. Finish it, then land Phases 1–3:
one spec language, Lake input tracking, one-read/one-parse.

**Done when:** all eight gate scripts exit 0 with self-tests firing · `check_spec_one_home.py` exits
0 **and is in CI** · a one-token `.prog` edit turns `lake build` red **and** restoring it turns it
green · `git status --porcelain` is empty and `@{u}` resolves · `TRUST_BOUNDARY.md` and
`SOURCE_BINDING.md` exist and state measured facts.

### M1 — THE FIVE EXERCISES, ON THE NEW DESIGN, **ACTUALLY PROVED** (plan Phases 4–6)

DJ · Grover · MeasAdder · Lookup · Shor. For each lane, every statable obligation column is **a parse
of its `.prog` file**, is **the `GadgetSpec` record's field**, and is **proved**.

⚠ **Three things about this milestone that you must internalise before you start, or you will
overclaim and then have to retract:**

1. **"Proved" means the record field is the parse.** Today **43 obligations are proved as parses and
   not one of them is a `GadgetSpec` field** — they are free-standing theorems sitting *beside* the
   record. A `*_parsed_holds` theorem is **not** a migrated column. The migration step is
   re-pointing the field and keeping the old Lean `def` as a derived lemma until its last reference
   is gone.
2. **10 of the 35 lane columns cannot be surface lines at all.** `N_moves` and `N_false_at` have no
   line among the grammar's five. They close through Phase 6's *generated* obligations, not through
   `.prog` text. Adding a sixth line is a spec-syntax change requiring the owner's explicit approval
   (`Core/SpecAst.lean:73-81`) — **do not do it on your own authority.**
3. **Some columns are blocked on missing mathematics, not on this refactor.** Named, so you do not
   spend a session rediscovering them: `mcz` has **no matrix semantics** (a missing *definition*);
   Grover's `S` needs de Moivre's expansion, which is not in the tree; Lookup's `R_depth` `Ripple`
   claim is **false past d=3**; Shor's `hR` is **open, not false** — five refutations were retracted,
   and retracting a refutation is not a proof. **Deliver every other column in full and report these
   as residue with their citations.** Do not fake them, do not weaken a spec to reach them, and do
   not silently drop them.

**Done when:** `check_specs_parsed.py` reports `missing columns: (none)` for all five files · the
LEAN list contains only `Norm.lean`'s seven probe rows · every migrated column is `#verify_clean` ·
each has a **discriminating negative control** (delete the line from the `.prog`, make a *content*
edit to the reading `.lean`, confirm red, restore) · `specSat` is repaired (cost conjunct flipped
from `∀`-shaped to the `∃`-weld, `specOutcomes` + `specLayeringOK` conjuncts added) and **discharged
for DJ** · the residue from (3) is listed with citations.

### M2 — THE PAPERS: `.prog` FILES THAT ARE CLEAR AND CORRECT

Gidney–Ekerå 2021 (`FormalRV/Audit/GidneyEkera2021/`, corpus `60_GE2021.prog`), Gidney 2025
(`FormalRV/Audit/Gidney2025/`, corpus `70_Gidney2025.prog`), and Cain–Xu 2026
(`FormalRV/Audit/CainXu2026/` — this is what "QianXu26" refers to; there is no `QianXu` in-tree).

The goal here is **correctness of the source text first, proof second.** These corpora carry the
bulk of the **167 documented gaps** and were never parsed by Lean.

Order of work:
1. **Repoint the only mechanical checker.** `check_spectem.py` hardcodes `…\FormalRV\QParamSpec`,
   which does not exist — it has been **silently vacuously green since the rename**, over a
   1,947-line corpus. Repoint it at `FormalRV/QParamSpec/QParam/` (or delete it and fold its checks into a
   gate that runs in CI). **Do this before reading a single spec line** — its output is your work-list.
2. **Triage `98_AUDIT.md` and `99_GAPS.md` against the current files.** Two adversarial passes
   already found 15 invented specs, 12 provenance failures, 36 syntax violations and 6 coverage
   gaps. ⚠ At least three `99_GAPS.md` findings are **refuted** by the files themselves (the `Pr[…]`
   grammar *is* used at three G25 units; `min`/`max` *are* used; a Born rail *does* exist). Produce a
   re-verified list; do not inherit the old one.
3. **Fix the source text**, per the standing rule: a defective spec is **fixed**, not reported. But
   ⚠ **never widen the grammar to make a program fit** — a line that cannot be written is a finding
   about the program and goes in the gap register.
4. **Prove the easy specs** — enough to establish that the rail carries weight on these corpora.
   Choose columns whose meaning functions already exist and whose gadgets are already verified
   elsewhere. `requires` and `resource` on leaf gadgets are the right first targets.

⚠ **Do not port corpus lines verbatim into the shipped `.prog` files.** Two shipped-vs-corpus numeric
disagreements are live and *proved*: MeasAdder `clifford` reads **14n−6** shipped vs **12n−6** in the
corpus, and Grover's `clifford` reads **+6** vs **+2**. The recorded instruction "VERBATIM, do not
author new ones" is **unsafe as written** and must be read against the shipped proofs.

⚠ These programs are **hand-written Lean `Circ` terms today** (`ge2021FullShor`,
`gidney2025FullShor`, …) over hand-written `GadgetEnv` records — they are not source-bound at any
layer, and `check_prog_sole_source.py` does not police them. Making them source-bound is a
**464-file `Circ` blast radius**. **Scope M2 to the spec text and the easy proofs; do NOT attempt the
program-term migration without checking in first.**

**Done when:** the checker runs and is green for a stated reason · the re-verified gap list exists ·
the corrected `.prog` files parse under `parseChecked` · at least one non-trivial spec per paper is
proved as a parse and `#verify_clean`-accepted · every remaining gap is recorded with a citation and
a reason.

### M3 — EVERY LOGICAL-LEVEL PROOF ON THIS DESIGN, SEMANTIC AND RESOURCE

Sweep the rest of the logical layer onto the rail: no obligation anywhere at logic level is a
hand-written Lean `def`; the resource column rides the parsed `resource` line with an `∃`-witness
weld; and the acceptance status is a machine-checked ledger rather than a document.

**Done when:** the LEAN list is empty except the probe · `check_specs_parsed.py` runs **in CI** with
`--strict` on (⚠ only after its `re.M` bug at `:84` is fixed — turning it on before that refuses
rows that are already parses, and a gate that fails on day one is a gate someone disables) · the
`ops`/`qubits` meaning functions exist so `resourceIsFullyMeant` stops being a prohibition · CI
audits axioms rather than only exit codes.

---

## STARTING STATE — verified 2026-08-21, re-verify before trusting

**Already done (do not redo):**
* `FormalRV/QParamSpec/DJ.lean` restored to 3,731 lines, renamespaced; demo re-homed to `DJDemo.lean`;
  the duplicate import in `FormalRV/QParamSpec.lean` resolved.
* `ParserCheck.lean`'s five `include_str` paths fixed to `"../../Exercise/programs/…"`.
* The `QParam` rename landed: files `FormalRV/QParamSpec/QParam*.lean`, corpus `FormalRV/QParamSpec/QParam/`,
  namespace `FormalRV.QParamSpec.QParamSpec`, commands `qparmspec_def`/`qparmspec_defs`.
  ⚠ **The filename/namespace divergence is DELIBERATE (plan §1.0). Do not "fix" it.**

**Still broken / still owed:**
* **242 dirty paths and no upstream** on `refactor/vanilla-shor-program-layer`. Commit and push an
  upstream early — this tree has already lost a 3,731-line file once to a filename collision.
* `check_system_ledger.py` **fails** (exit 1) and is CI step 4.
* `check_spec_one_home.py` **refuses** (two spec expression languages live) and is **not in CI**.
* `check_one_grammar.py`'s one-parser regex does not match `def parseSpecFile`, so the second parser
  walked past the guard that exists to stop exactly that.
* `check_specs_parsed.py` has a one-character bug (`re.S` without `re.M` at `:84`) that makes it
  **under-report**; `--strict` is off.
* The basename-collision audit over the rest of the `Exercise/` → `FormalRV/QParamSpec/` flattening.

**The ledger baseline you must reproduce before changing anything:**

```
43 obligations PROVED as a parse · 8 generic rules · 2 stated-not-proved
42 GadgetSpec obligation fields bound to Lean (6 files × 7 columns)
missing columns:  Lookup {A,S} · MeasAdder {A,S} · Shor {A,R_count,R_depth,S}
```

---

## THE LAWS — violating any of these invalidates the work

1. ⚠⚠ **THE CACHE REFLEX.** Until plan Phase 2 lands, a `.prog` edit changes **nothing Lake tracks**.
   After *any* `.prog` edit, make a **content** change (append then remove a comment) to the `.lean`
   that runs the reflection command **before believing any build result, green or red**. This has
   produced three false results in a single day, in both directions.
2. **A fast "N jobs" green is a replay, not a build.** Measure by Lake's job counter.
3. **The obligation must BE the parse, and be the record's FIELD.** "I closed obligation X" is true
   only if X is a parse *in the record*. Otherwise say "I closed the Lean-defined X, which is not yet
   the spec."
4. **Never widen the grammar to fit a program.** That is a finding for the gap register.
5. **Never add a second rail.** Before writing a new interpreter, parser, printer, semantics or cost
   walk, run `check_spec_one_home.py` and `check_semantics_rails.py` and read
   `SEMANTICS_ALLOWLIST.txt`. Sixteen `Circ` semantics already exist and **two are proved to
   disagree**. To change a ratchet, amend it **in the same diff**, with the argument written down.
6. **A control that asserts "refused" is not a control.** Every negative test must fail for the
   clause it names.
7. **No `sorry`, no new `axiom`, no `native_decide` in any final chain.** ⚠ And know what
   `#verify_clean` does *not* check: it does not check the target is a `Prop`, it accepts a
   declaration whose elaboration errored, it cannot see vacuity, and it resolves through `export`
   aliases. It is transitive — that part is real.
8. **Strip comments and string literals before any text census.** Naive greps are ~8× wrong here.
9. **Never run a build concurrently with a rename.** The last red in this tree was a torn run.
10. **Report what was skipped.** A milestone delivered in part is delivered in part.

---

## TRAPS THAT COST A SESSION EACH — all measured, all in the plan

* `qparmspec_def` constants carry **no equation lemmas** (`hints := .abbrev`), so `simp` cannot
  unfold them — every column must first `rw` with an explicit `rfl` pin.
* `simp only [SExpr.evalF]` must **never** reach a parsed resource goal — it unfolds `.sum` into a
  `List.foldl` before a popcount lemma can fire. That is why `QParamEval.lean` exists.
* `CmpOp.rel` is `@[reducible]` **on purpose**: `omega` unfolds only reducible definitions.
* `∧` is **right**-associative, deliberately — a left parse breaks every `obtain ⟨h₁,…,h₅⟩`.
* `specCostOK` takes a **bare `Cost`**: without the `∃ cost, Circ.cost? … = some cost` weld a column
  says *the block evaluates*, not *the gadget costs*.
* **Two opposite vacuity traps**: an omitted key inside a `resource` block reads as a claim of
  **zero**; an entirely **absent** `resource` line is **vacuously true of every cost**.
* **Fuel is part of the meaning.** `.app` is the only fuel-consuming arm; every consumer passes `64`.
  A `∀n` claim written over a recursive `define` is **false past the fuel, silently**. `elab_seq`
  gives both `⨾` branches the same fuel, so a mismatched fuel triple is unconnectable.
* **Deleting the old Lean `def` can silently WEAKEN the spec** — for DJ the parsed `ensures`
  expresses two of `dj_A`'s three clauses, while the parsed `dj_S` is *stronger* than the Lean one.
  Compare the two statements before deleting either.
* `Circ.cost?` is **already `none`** on `shorProgram`, so the logical resource spec is vacuous on the
  flagship program. Fix before extending the pattern.

---

## HOW TO VERIFY ANYTHING

```bash
python scripts/check_specs_parsed.py          # the ledger (fix its re.M bug first)
python scripts/check_spec_one_home.py         # one spec language
python scripts/check_one_grammar.py           # one program grammar
python scripts/check_prog_sole_source.py      # no Lean-side program definition
python scripts/check_layering.py              # import layering (R1-R3, R10-R11)
python scripts/check_semantics_rails.py       # no new Circ → quantum rail
lake env lean FormalRV/QParamSpec/ParserCheck.lean  # cache-proof .prog acceptance
lake env lean FormalRV/QParamSpec/ProgramsQ.lean    # cache-proof: .prog IS the source
LEAN_NUM_THREADS=2 lake build FormalRV        # ~8,676 jobs; tens of minutes
```

⚠ `lake env lean` is the **cache-proof** form — direct elaboration has no olean to replay. `lake
build` can replay a stale verdict on anything that reads a `.prog`.

---

## WORKING DISCIPLINE

* **One reviewable commit per phase.** Never mix a rename with a logical change.
* **Land the cheap high-value items from plan §2.5 as you pass them** — the QParamSpec scope check is
  the single best effort-to-value item in the tree, and `evalFast_eq_eval` is the second.
* **When a plan claim and the code disagree, the code wins** — and say so in your report. The plan
  has already been corrected twice this way; that is the process working.
* **Ask before:** adding a grammar production · adding a `Circ` constructor · amending a ratchet ·
  migrating the paper program terms (M2 note) · anything that changes what a shipped number means.

## REPORT, IN THIS ORDER

The strongest theorem now bound to a source file, and the exact file · files created/modified ·
commands run with their output · axiom-audit results · the per-lane per-column ledger before and
after · what you skipped and why · source defects that need the owner's judgement.
