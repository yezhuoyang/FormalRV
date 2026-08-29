# REFACTOR PLAN — every program, every spec, every proof bound to a `.prog` source

**Written 2026-08-21.** Audience: the AI agent that will execute it. Every claim marked *measured*
names the command that produced it; everything else is a judgement and says so. **Nothing in this
document has been implemented, and no file in the working tree was modified to produce it.**

This plan answers an external architecture proposal written by an agent that had not read this
repository. That proposal is **right about the goal and wrong about the starting point.** It
describes a system this repo has already built — twice, in halves — and its one non-negotiable
demand is *measurably impossible here* (§2.4). The job is to **repair, join, and bind**, not to
build a third system.

---

## §0 ✅ RESOLVED 2026-08-21 — THE DJ FILE HAS BEEN RESTORED (keep this section as the precedent)

**Re-measured after the restore:** `wc -l FormalRV/QParamSpec/DJ.lean` → **3731**, with
`namespace FormalRV.QParamSpec.DJ` and `import FormalRV.QParamSpec.Norm` — restored **and** renamespaced
correctly. The emergency below is closed. ⚠ **Keep the section**: the collision class is real, the
basename-collision precondition at the end of it still applies to every future move, and the tree is
still 239 paths dirty with no upstream.

<details><summary>The original finding, preserved</summary>

**`FormalRV/QParamSpec/DJ.lean` on disk is a 58-line demo file. The real 3,731-line DJ specification and
proof file exists ONLY as the staged git blob.** Measured:

```
$ wc -l FormalRV/QParamSpec/DJ.lean            #    58   ← on disk
$ git show :FormalRV/QParamSpec/DJ.lean | wc -l  #  3731   ← in the index
$ git show HEAD:Exercise/DJ.lean | wc -l   #    58   ← the demo
$ git show HEAD:Exercise/Spec/DJ.lean | wc -l  # 3731   ← the proofs
```

The 2026-08-21 `Exercise/` retirement flattened `Exercise/*.lean` **and** `Exercise/Spec/*.lean` into
the single directory `FormalRV/QParamSpec/`. Two different files collided on the name `DJ.lean`, and the
58-line one won on disk. Every declaration `DJParsed.lean` cites — `dj_A_holds` (`DJParsed.lean:184`),
`dj_W`, `dj_channel`, `djFinal_rec`, `trace_minusAt` — is **absent from the working tree**.

> ⚠ **A single `git add -A` commits the 58-line file and the 3,731 lines are gone.**

⚠ **`git checkout --` alone is NOT the fix.** The staged blob is the **pre-move** text: it carries
**176 `Exercise` tokens**, including `import Exercise.Spec.Norm`, `import Exercise.Programs` and
`namespace Exercise.Spec.DJ`. The 58-line demo currently on disk *has* been renamespaced correctly.
So the recovery is a restore **plus** the rewrite the retirement applied to every other file:

```bash
git show :FormalRV/QParamSpec/DJ.lean > /tmp/DJ_proofs.lean     # 3731 lines
# rewrite, matching the spelling every migrated sibling uses (cf. Grover.lean:186,209):
#   Exercise.Spec.     -> FormalRV.QParamSpec.
#   Exercise.Programs  -> FormalRV.QParamSpec.Programs
#   Exercise.Oracles   -> FormalRV.QParamSpec.Oracles
git show HEAD:Exercise/DJ.lean > FormalRV/QParamSpec/DJDemo.lean # re-home the 58-line demo
mv /tmp/DJ_proofs.lean FormalRV/QParamSpec/DJ.lean
```

Then fix `FormalRV/QParamSpec.lean`, which **imports `FormalRV.QParamSpec.DJ` twice** (`:68` and `:88`) — the
residue of the two source files collapsing onto one module name. One import becomes `…DJDemo`.

⚠ **And make a basename-collision check a precondition of every future move:**

```bash
comm -12 <(git ls-tree --name-only HEAD Exercise/      | xargs -n1 basename | sort) \
         <(git ls-tree --name-only HEAD Exercise/Spec/ | xargs -n1 basename | sort)
```

**No measurement, ledger figure, or `lake build` result taken before this restore means anything.**

</details>

✅ **Fully closed, verified 2026-08-21:** `FormalRV/QParamSpec/DJDemo.lean` exists and `FormalRV/QParamSpec.lean`
now imports `…DJDemo` at `:68` and `…DJ` at `:88`. The demo was re-homed, not deleted.

---

## §1 GROUND TRUTH — measured 2026-08-21

### 1.0 ⚠ NAMING — the filename and the namespace DELIBERATELY DISAGREE. Do not "fix" it.

Renamed 2026-08-21 (184 module references across 29 files). The convention is **deliberate** and was
recorded as such; an agent that "corrects" one to match the other will be undoing an intentional
decision, and the next agent will undo it back.

| thing | spelling | note |
|---|---|---|
| the **parametric program** syntax | **QParam** | the `.prog` language |
| the **specification** language | **QParamSpec** | the five-line spec surface |
| Lean module files | `FormalRV/QParamSpec/QParam*.lean` | `QParamAst`, `QParamExpr`, `QParamParser`, `QParamMeaning`, `QParamBinding`, `QParamEval`, `QParamFromProg`, `QParamCompose`, `QParamLayering`, `QParamBridge` |
| the corpus folder | `FormalRV/QParamSpec/QParam/` | 8 `.prog` files + `00_GRAMMAR.md` |
| namespace | `FormalRV.QParamSpec.QParamSpec` | **unchanged** |
| reflection commands | `qparmspec_def` / `qparmspec_defs` | **unchanged** |

★ The rename was made safe by one regex: `QParamSpec` followed by an uppercase letter is a *module*
name; followed by `.` or nothing it is the *namespace*. Any future rename must preserve that
distinction or it will hit the namespace and the commands.

⚠ `check_spectem.py` at the repo root was swept along with everything else and now hardcodes
`…\FormalRV\QParamSpec` — **also nonexistent**. It is unreferenced and vacuously green either way
(§1.7); delete it or repoint it at `FormalRV/QParamSpec/QParam/`.

### 1.1 Scale and toolchain

| quantity | value |
|---|---|
| Lean files / lines | 2,354 / 815,404 |
| modules in a full build | ~8,798 (from a full-build timing run: 461/8798 recompiled); the split build has since been reported green twice at **8,676 jobs** |
| toolchain | `leanprover/lean4:v4.29.1` + Mathlib `v4.29.1`, pinned |
| memory policy | `-M 8000` per worker; `LEAN_NUM_THREADS=2` (Lake 5.0 removed `-j`) |
| `FormalRV/QParamSpec/` | 66 modules, 50,211 lines |
| the five shipped programs | `DJ` 5.8 KB · `Grover` 14.3 KB · `Lookup` 7.8 KB · `MeasAdder` 11.3 KB · `Shor` 10.6 KB |
| the design corpus | 8 files, `70_Gidney2025.prog` 57.8 KB |
| `lake build` of the spec suite | ~8,663 jobs, **~14 min wall clock** at `LEAN_NUM_THREADS=2` |

### 1.2 Four independent things are broken right now

1. **§0** — the DJ file loss.
2. **A CI gate cannot elaborate.** `FormalRV/QParamSpec/ParserCheck.lean:82-86` does
   `include_str "programs/DJ.prog"` (×5). `include_str` resolves relative to the **containing file's
   directory** (Lean 4.29.1, `Lean/Elab/BuiltinTerm.lean:394-401`), which is now `FormalRV/QParamSpec/`.
   Measured with a probe placed there:
   `error: no such file or directory — file: FormalRV/QParamSpec\programs/DJ.prog`.
   The CI step `lake env lean FormalRV/QParamSpec/ParserCheck.lean` therefore cannot pass.
   ⚠ `Exercise/programs/*.prog` deliberately did **not** move (`lakefile.toml`), and the readers use
   **two opposite path conventions**: `prog_def`/`prog_env`/`spec_def` prepend `"Exercise/"` in code
   (`FromProg.lean:160,194,241`), while the 14 `qparmspec_def` sites write the full
   `"Exercise/programs/…"` literal (`GroverGadgets.lean:68-70`, `MeasAdderGadgets.lean:70-80`).
   **A single find-and-replace will break one of them.**
3. ~~**The `FormalRV` root build is red at HEAD**~~ — ⚠ **RETRACTED 2026-08-21.** Reported green
   **twice independently at 8,676 jobs**; the red observed earlier was a **torn run** — a build
   reading files while the `QParam` rename was moving them. ★ **Keep the lesson, not the claim:**
   *a build run concurrently with a rename produces a red that means nothing.* Serialise them, and
   never record a build verdict taken during a file move. The original report was 24 modules from an
   unfinished `Circ.inv` /
   `GExpr.ifLt` refactor (commit `77429008`, noted in `4b20b4d6`); re-derive before acting on it. A red root build is not evidence
   about anything downstream of it.
4. **`scripts/check_spec_one_home.py` REFUSES today** and is **not in CI** (§1.7).
5. **`scripts/check_system_ledger.py` FAILS today** (exit 1, measured) — and it **is** in CI, as the
   fourth step. `FormalRV.System.SurfacePPMListing` (tracked, committed, 156 lines) is neither in the
   6-root audited closure nor on `scripts/system_ledger.tsv`.

Plus: 239 dirty paths (`git status --porcelain | wc -l`), and
`refactor/vanilla-shor-program-layer` has **no upstream**.

### 1.3 The DSL exists twice, and the two halves disagree about their own file format

| | program rail | spec rail |
|---|---|---|
| parser | `FormalRV/QParamSpec/Parser.lean`, 2,283 lines | `FormalRV/QParamSpec/QParamParser.lean`, 965 lines |
| target | `Circ` + `GExpr`/`SProp` | `SExpr`/`SProp'` + `SpecFile` |
| commands | `prog_def` / `prog_env` / `spec_def` (`FromProg.lean:152,192,232`) | `qparmspec_def` / `qparmspec_defs` (`QParamFromProg.lean:65,109`) |
| reads | `Exercise/programs/*.prog` | **the same files**, and `FormalRV/QParamSpec/QParam/*.prog` |
| spec lines it can read | **`requires` only** (`Parser.lean:1278`) | all five |
| tokens | `<=`, `·`, ` mod ` | `≤`, `*`, `%` |
| checker | 30 refusals via `checkFile` | **none** — `blockOf`/`defenvOf` call `parseSpecFile` only (`QParamFromProg.lean:47-57`) |
| printer / round-trip | `Show.lean` + `roundTrips` (`:236`) | **none** |
| scope / free-variable check | `SProp.freeVars`, `SProp.arrSyms` (`Core/SpecAst.lean:214,223`) | **none** |

★ **The good news, and the reason this is a join and not a build:** the QParamSpec reader is *already
pointed at the shipped corpus* for 14 gadget units, and 43 obligations are already proved through it.

⚠ **The bad news is a genuine architectural violation, and the repo's own guard says so.**
`python scripts/check_spec_one_home.py` → `REFUSED`, naming a second `inductive SProp`
(`QParamExpr.lean:307`), a second `inductive CmpOp` (`:123`), a banned `inductive SExpr` (`:175`)
and a second spec parser (`QParamParser.lean:738`). Meanwhile `check_one_grammar.py`, which **is**
in CI, reports *"1 parser, 1 printer"* — its regex `def\s+\w*[Pp]arseFile\b` does not match
`def parseSpecFile`, so **the second parser walked straight through the guard that exists to stop
exactly this.**

⇒ **Decision the plan must make, and does (Phase 2): QParamSpec wins.** It is the richer language, it
is the one the design documents specify, and `Parser.lean` structurally *cannot* read four of the
five lines. The legacy `GExpr`/`SProp` spec half is retired into it, and
`check_spec_one_home.py`'s `HOME` table is re-pointed **in the same diff**.

### 1.4 The ledger — and the thing the ledger does not say

`python scripts/check_specs_parsed.py` (self-testing; a **text scan**, hence a floor, not a proof):

**Re-run 2026-08-21 against the `QParam*` filenames** (the rename did not break it — the detectors
match on content, not path):

* **43 obligations PROVED as a parse**, 8 generic composition rules, **2** stated-not-proved.
* **42 `GadgetSpec` obligation fields point at hand-written Lean** — DJ, Grover, Lookup, MeasAdder,
  Norm (the probe, not a lane) and Shor, **seven columns each, six files**.

⚠ **The earlier figure of 35 was an artefact of the clobbered `DJ.lean`** (§0): while the 58-line
demo was on disk the scanner found no fields in it, so DJ's seven were invisible. With the file
restored they are back on the LEAN list. **DJ's record has NOT migrated** — it has parsed obligation
*theorems* in `DJParsed.lean`, which is a different thing, and exactly the "parallel, not plugged in"
defect below.

⚠⚠ **BUT THE LEDGER ITSELF UNDER-REPORTS, AND THE BUG IS ONE CHARACTER.** `def_bodies()` at
`check_specs_parsed.py:84` compiles its regex with `re.S` but **not** `re.M`, so `^` can only match at
offset 0 — bodies collected go **0 → 537** with the flag added, and **15 rows flip from LEAN to
PARSED**. `:183`'s missing-columns union also over-counts. **Fix the generator before quoting any
number from it, including the numbers in this section.**

⚠⚠ **AND THE 43 ARE NOT PLUGGED IN.** Every `*_parsed_holds` theorem is **free-standing**; *not one
is a `GadgetSpec` field*. Step 4 of the recorded order of work — "delete the Lean-defined obligation
it replaces" — is owed for all of them. So the honest reading of the ledger is: **not one of the 42
record fields is a parse; 43 theorems sit beside the record proving that the parses would hold if
anyone wired them in.** Of the 42, seven are `Norm.lean`'s probe rather than a lane, leaving **35
lane fields** as the migration work (§Phase 5).

Columns that cannot be parsed today because the shipped file lacks the line:

| file | missing |
|---|---|
| `DJ.prog`, `Grover.prog` | (none) |
| `Lookup.prog` | `A`, `S` |
| `MeasAdder.prog` | `A`, `S` |
| `Shor.prog` | `A`, `R_count`, `R_depth`, `S` |

⚠⚠ **AND 10 OF THE 35 CAN NEVER BE PARSES UNDER THE CURRENT DESIGN.** `00_GRAMMAR.md:224` fixes the
surface at **five lines**; `N_moves` and `N_false_at` have no line among them. Adding one is a
spec-syntax change requiring the owner's explicit approval (`Core/SpecAst.lean:73-81`). The design's
answer is §8 — the system *generates* non-vacuity rather than the author writing it — so the `N`
columns are closed by **Phase 6, not Phase 4**. Any "all 35 columns are parses" goal is unreachable
as stated; see §6.

Blast radius of re-sourcing, by reference count: `shor_A` 6 · `groverW` 9 · `lookupA` 14 ·
`groverS` 15 · `groverRcount` 17 · `groverA` 17 · `groverRdepth` 22 · `lookupW` 27 · `shor_S` 28 ·
`shor_R_count` 33 · `measAdder_S` 45 · `shor_W` 52 · **`measAdder_W` 139**.

### 1.5 `GadgetSpec` is already the `Accepted` structure the proposal asks for

`FormalRV/QParamSpec/Norm.lean:66` — the circuit (`prog`), its call environment (`genv`), its array
environment (`aenv`) and its fuel are **fields**, so a spec cannot be about a circuit that is merely
mentioned nearby; and anti-vacuity is **mandatory**, not optional: `lowers` (∃ a lowering with
`0 < comOps C`), `loopsLive` (no zero-trip loop at a `W`-admitted point), `N_moves` (∃ a state it
moves), `N_false_at` (**a named configuration where the spec is false** — "a lane that cannot name
one has not written a spec").

⇒ The proposal's `structure Accepted (b : BoundBundle) : Prop` is a re-derivation of this record one
level up. **Extend it; do not write a second one.** ⚠ Its `R_count : CostExpr → Prop` field *type* is
what blocks migration: re-pointing is a simultaneous edit across five assemblers
(`Grover.lean:858`, `Lookup.lean:1285`, `MeasAdder.lean:1645`, `Shor.lean:1301`, restored `DJ.lean`),
not a lane edit.

### 1.6 The trust gate is transitive — and has four holes, and is not in CI

`#verify_clean` (`FormalRV/Verifier/ProofGate.lean:27`) is `collectAxioms`, so it **is** transitive
and **does** reject `sorryAx`, project `axiom`s and `native_decide`'s reduce-bool axiom. The
proposal's demand on that point is already satisfied. What it does **not** do — measured by probe:

1. **No `Prop` check.** `def just_a_number : Nat := 42` + `#verify_clean just_a_number` → ACCEPT.
2. **Accepts a declaration that failed to elaborate**, provided the erroring decl still lands in the
   environment.
3. **Cannot see vacuity.** `theorem vacuous : ∀ (h : False), 1 = 2 := fun h => h.elim` → ACCEPT.
   ⚠ This has *actually shipped as a paper headline* (recorded at `HEADLINES.lean:52-56`).
4. **Resolves through `export` aliases**, so the gate's text need not name the declaration checked.

And around it:

* **No CI step audits axioms at all.** `lean_action_ci.yml` has zero steps that count ACCEPTs, count
  sorries, or diff the axiom set. 577 `#print axioms` lines cannot fail a build. The whole trust
  boundary rides on `lake build`'s exit code.
* **33 modules carrying 221 gates are unreachable from `FormalRV.lean`** and are therefore never
  checked by CI.
* ⚠ **`ProofGate.lean` has reverse fan-in 1,906 modules (80.9%).** Adding even a `Prop`-type check
  triggers an ~81% rebuild. Budget it; do not slip it into another phase.
* ⚠ Accept counts scraped from build output are inflated ~14% by **756 stale traces in `.lake/build`
  holding 2,455 phantom ACCEPTs**, and a replayed build does not re-print cached info messages.
  Naive text censuses are wrong by ~8× (1,297 raw `native_decide` hits → 162 real; 1,084 raw `sorry`
  hits → **zero**). Strip comments and string literals before counting anything.

### 1.7 The architectural ratchets — and their current status

| script | refuses | in CI? | status today |
|---|---|---|---|
| `check_semantics_rails.py` | a new `Circ → <quantum>` rail off `SEMANTICS_ALLOWLIST.txt` (**may only shrink**; count separately budgeted) | ✅ | green |
| `check_one_grammar.py` | the deleted legacy program dialect; asserts one parser / one printer | ✅ | green — **but blind to `parseSpecFile`** |
| `check_prog_sole_source.py` | a hand-written Lean definition of any of the five programs | ✅ | green |
| `check_layering.py` | upward imports; `FormalRV/Resource/**` import allowlist (R3, hard) | ✅ | green |
| `check_closure.py`, `check_claims.py`, `check_system_ledger.py` | obligation/proof boundary, claims ledger, rival device models | ✅ | ⚠ `check_system_ledger.py` **fails today** (`FormalRV.System.SurfacePPMListing` is on neither list) |
| `check_spec_one_home.py` | a second `SProp`/`SExpr`/`CmpOp`/interpreter/parser/printer/reflection command | ❌ | ⚠ **REFUSES** (§1.3) |
| `check_specs_parsed.py` | Lean-side obligations | ❌ | dead regex at `:84` (missing `re.M`), over-counts missing columns at `:183`, `--strict` off |
| `check_spectem.py` (repo root) | — | ❌ | ⚠ **vacuously green** — hardcodes `…\FormalRV\QParamSpec`, which does not exist either — the corpus is `FormalRV/QParamSpec/QParam/` |

⚠ **Sixteen `Circ` semantics accumulated once, two of which are *proved* to disagree**
(`dSem` vs `Circ.denote`, `TwoSemanticsBridge.dSem_denote_diverge_at_cif`) — which is what made "the
program is correct" unfalsifiable, because there was always some rail on which it was. That history
is why the ratchets exist. **A refactor that adds `Syntax/`, `AST/`, `IR/`, `Semantics/`, `Checker/`
directories trips at least two of them, and it should.**

### 1.8 The documents the proposal asks for already exist

`FormalRV/QParamSpec/QParam/00_GRAMMAR.md` (690 lines) is the `DSL_GRAMMAR.md`: an exact numeric tower
(ℕ⊆ℤ⊆ℝ⊆ℂ; **no truncated subtraction, no silent floor division** — that decision killed six false
phase claims; `//` vs `/`, `isqrt` vs `sqrt`, `ι` not `i`), a **15-level sort-stratified** precedence
table (which fixed `a ⊕ b = c` parsing as `a ⊕ (b = c)`, and `¬ x = y` as `(¬x) = y`), bounded
quantifiers, Dirac kets, `⊗`, `Σ`/`Π`, arrays, amplitude families, a full **program sublanguage**
(§9) with gate alphabet and cost classes, and **twelve** system-generated non-vacuity obligations
(§8). The error inventory is `99_GAPS.md` — **167 gaps across 8 columns and 110 units** — plus
`99_GAPS_raw.md` (91 KB) and `98_AUDIT.md` (two adversarial passes: 15 invented specs, 12 provenance
failures, 36 syntax violations, 6 coverage gaps). **Extend these. Do not rewrite them.**

---

## §2 THE EXTERNAL PROPOSAL, ADJUDICATED

### 2.1 ADOPT — genuinely new here

| # | demand | why | phase |
|---|---|---|---|
| A1 | **a bundle STRUCTURE — one read, one parse, one value** | today `<lane>Req` and `<lane>Defs` are **two independent reads of the same path**, and nothing in the types stops `specOutcomes groverReq lookupDefs …`; the only defence is a per-lane `rfl` control. A structure makes mispairing **unrepresentable**. | 3 |
| A2 | the build system must see the DSL files | exactly the fix `ParserCheck.lean:57` already names; without it every `.prog` result can be a replay. ⚠ but see the cost in Phase 2 — it is not the cheap win it looks like | 2 |
| A3 | a bundle **manifest** with grammar version and entry declarations | not for splitting files (R1) but for the **layer axis** the owner asked for — nothing today can say "this PPM program realises that logical program" | 8 |
| A4 | levels of verification that are not interchangeable | ⚠ **as a ledger, not a type** — see R6. The generator exists and is one character from working | 0, 5 |
| A5 | a source-change regression test | the strongest available anti-vacuity control for a source binding. ⚠ The **naive** form is REFUTED here (Phase 2) and must not be written into CI as-is | 2 |

⚠ **`canonicalText` is NOT on this list, and the reason is worth stating.** A `prog_def` constant is
`Lean.addAndCompile (toExpr (parse fileBytes))` (`FromProg.lean:164-176`) — **the constant IS the
parse**, not a term compared against one. So `parse canonicalText = .ok ast` is true *by
construction* and proves nothing, and `canonicalText` is a second copy with nothing to be canonical
*against*. Embed it only as **provenance**, clearly labelled, and spend the effort on §2.4's step 3
instead.

### 2.2 ALREADY DONE — do not rebuild

Separate parser categories per surface · a small core AST with a canonical printer (`Show.lean` +
`roundTrips`) · **specs decode to a spec AST, never to arbitrary Lean `Prop`s** (the standing ruling:
spec is *data*, meaning is *one interpreter*) · measurement + feed-forward semantics (`c_eval` on
`BaseCom`; the problem is sixteen rails, not zero) · primitive rules proved before compositional use
(the `ZeroAt`/`PZ`/`KZ`/`FreshC` calculus) · **a compositional resource calculus**
(`SpecCost.intro/seq/unrollAsc/conseq/seqAdd/det`, `QParamCompose.lean`) rather than per-case
theorems · exact-vs-bounded claims already forced in practice (`shor_R_count` is a *sandwich*, not an
equality, for a structural reason) · a transitive axiom gate (§1.6) · an error inventory (§1.8).

### 2.3 REJECT — with the reason

| # | demand | verdict |
|---|---|---|
| R1 | split every example into `.qmodel`/`.qprog`/`.qspec`/`.qbundle` | **Reject the split; adopt the manifest.** `FromProg.lean:232` states the invariant the split destroys: a spec and the circuit it is about come from **one** `parseChecked` of **one** text, so they cannot drift. `00_GRAMMAR.md` §9.1 binds a `spec` to its unit **by name in the same file**; §8.8 generates callee-precondition obligations *across units in that file*. Splitting multiplies the staleness surface by four — and staleness is already the #1 defect (§1.2). The owner's requirement is "written in `.prog` files, not in Lean"; one file per compilation unit satisfies it. Add a `layer:` header and a manifest instead. |
| R2 | a 14-directory rewrite | **Reject — and there is a better way to buy its stated benefit for free.** A resolved AST *and* a typed IR are two more expression languages; `check_spec_one_home.py` refuses them and is already refusing (§1.3). A `Semantics/` directory is a seventeenth rail. A `Generated/` **source** directory inverts the provenance argument `ftq_vm/backend/roundtrip.py` rests on — keep generated text as *output* with a single authorised writer. ★ **If stratification is the goal, extend `check_layering.py`'s `TIER_PATTERNS` to cover `FormalRV/QParamSpec/**`** (today `TREE_PREFIXES` is `Contract` and `Shor.ProgramAdapters` only): same guarantee, CI-enforced, **zero rebuild, zero rename, no collision risk**. ⚠ Scope note for any future typing work: `SExpr` is **cheap** to touch (15 files, 17-module reverse closure); `GExpr` and `Circ` are **ruinous** (334 and 464 files; `GateLang`'s reverse closure is 569 modules). Any experiment belongs on the QParamSpec rail. |
| R6 | a six-level acceptance lattice `Parsed/Linked/WellTyped/SemanticallyVerified/ResourceVerified/FullyAccepted` **as a type** | **Reject the lattice; keep the ledger.** Three of its rungs already exist as **separate, mandatory, named `Prop`s with proved discriminating negative controls** (`lowers`, `loopsLive`, `N_false_at`) — separate-and-mandatory is strictly stronger than a linear order, because a lattice lets a lane sit at a rung and call it progress. Partial coverage is a **ledger** concern, and the ledger exists; it needs one regex flag (§1.4), not a new type. |
| R3 | "choose and document a classical-quantum semantics" | **Reject as stated** — choosing one *now* means writing a seventeenth. The correct move is the ratchet's: **shrink** `SEMANTICS_ALLOWLIST.txt`. |
| R4 | restart the vertical slice at primitives → `swapW` → AND-chain → `mcz` → oracle → diffusion → Grover | **Reject the ordering.** MeasAdder is closed, DJ has migrated, 43 obligations are already parses. The slice must start where the **binding** is weakest, not where the mathematics is easiest. Grover's residual blocker is that `mcz` has no matrix semantics and that `grvAmp` (a signed binomial sum) is not connected to `sin((2k+1)θ)²` — de Moivre's expansion is not in the tree. No amount of re-slicing produces a missing definition. |
| R5 | preserve the raw combined fixtures; never claim a migrated file is byte-identical | **Not applicable.** The `Pasted text (…).txt` files the proposal names **do not exist in this repository** (`find . -iname '*asted*text*'` → nothing). Its examples 1–4 are `20_Grover.prog`, `50_Shor.prog`, `30_MeasAdder.prog` and `60_GE2021.prog`, already split out, already audited, already gap-registered. |

### 2.4 ⚠⚠ THE ONE DEMAND THAT IS MEASURABLY IMPOSSIBLE

The proposal's non-negotiable invariant is a **kernel-checked**
`parse_ok : parse canonicalText = .ok ast`. **It cannot be discharged here, for two independent
reasons, both measured today.**

**(i) The parser is opaque to the kernel.** `Parser.parseFile` is a `partial def`
(`Parser.lean:1389`); there are **25 `partial def`s in `Parser.lean` and 9 in `QParamParser.lean`**.
A `partial def` compiles to an opaque constant with no equation lemmas and no delta-reduction. `rfl`
is not *slow* here — it is **impossible**. (The tree already knows this in the small: `nSeq` must not
be made `partial`, because `ProgramsQ.lean:53-57`'s five gadget-agreement theorems are `rfl` —
`Parser.lean:2268-2272`.)

**(ii) Even the easy direction does not scale.** The tractable reversal uses the printer that already
exists: `render ast = canonicalText`, a structural fold with no parsing. Measured, Lean 4.29.1,
`maxRecDepth 1000000`, `maxHeartbeats 2000000`, a left-nested `String.append` fold against a literal:

| rendered text | `by rfl` |
|---|---|
| 111 B | 7 s |
| 227 B | 10 s |
| 477 B | 23 s |
| 983 B | > 60 s (killed) |
| 2,023 B | **process abort** — `lean::stack_space_exception … at 'expression equality test'`, after 4 min |

`String.append` reduction in the kernel is quadratic. **`DJ.prog`, the smallest shipped program, is
5,800 B — 2.9× past the size that already aborts the process.** `70_Gidney2025.prog` is 57,786 B.
(This is the same wall the tree hits elsewhere: `String.startsWith` does not reduce in the kernel,
which is why `revMark` is a `List Char` — `GateLang.lean:786-793`.)

⇒ **What to do instead, stated honestly.**

1. **Name the parser and the file reader as TRUSTED, and say why.** The reflection command runs
   `parseChecked` on the exact bytes and refuses on error, and `Lean.addAndCompile (toExpr …)` makes
   the constant **be** that parse. One sentence in `TRUST_BOUNDARY.md`: *the file reader and the
   parser are trusted; the kernel checks everything downstream of the AST.*
2. **Point at the evidence that already exists for it.** `Show.roundTrips` re-parses the printer's
   own output on all five files at `ParserCheck.lean:150`. That is a real, running fidelity argument
   about the parser — and it is currently **blind to four of the five spec columns** (Phase 3 step 4).
   Widening it is the highest-value work in this whole area.
3. **Make the elaboration-time check unmissable** rather than pretending it is a kernel check —
   Lake input dependencies (Phase 2), the replay-proof `lake env lean` gates, and the source-change
   regression test (A5, and read its refutation in Phase 2 before writing it).
4. ⚠ **`canonicalText` and `digest` are PROVENANCE, not proof** (§2.1) — the constant already *is*
   the parse, so there is no second copy for them to be canonical against. Add them only if a human
   or a script will actually compare them, and label them as metadata in `SOURCE_BINDING.md`.
5. **Optional, ~1 hour, measure before promising:** a rolling-hash digest folded in the kernel over
   `String.toUTF8`. `Nat` arithmetic is GMP-accelerated where `String.append` is not, so
   `digest_ok : hash text = hashOfAst ast` *may* be tractable where text equality is not.
   **Measure at 5,800 B before it enters any plan.**

⚠ The proposal's own alternative — *"any generated AST must be rechecked against the embedded source
text"* — needs the same checker in the same place. It does not escape the trust boundary; it renames
it. The difference is that this repo **measured** the boundary instead of asserting it away.

### 2.5 WHAT THE PROPOSAL MISSED — the best effort-to-value work in the tree

The proposal asked for a great deal that exists. These are the things it did **not** ask for, that
are wrong, and that are cheap. Several are named, dated and unfixed *in the source itself*.

**The one place the proposal is right and the repo has a real hole.**
⚠ **The general `.ctrl` arm of `toBaseCom` has no adequacy theorem.** `GateLangLower.lean:162-177`
retracts two citations that never existed (a file that "has never existed", a declaration "declared
NOWHERE"). The obligation is `uc_eval (control c u) = P₀⊗I + P₁⊗uc_eval u` on the disjoint-support
fragment, then induction over `BaseCom` through `Com.control?`'s three arms — and
`measFree_of_control?` (`LoweringDomain.lean:690`) already supplies the meas-free side condition.
**Keep it at the `BaseCom` level; a `Circ`-level restatement would be a second rail.** This is the
highest-value semantic gap in the repo and it sits under `mcz`, Shor's `A2`, and `hN`.

**Live defects that make claims refusal-satisfiable.**
* `Layering.supportsOf = (opSupports …).getD []` (`Layering.lean:209`) ⇒ `toffoliDepth`,
  `maxLayerWidth` and `circDepth` all report **zero** on any program the walk refuses, so **every
  depth claim is refusal-satisfiable**. `grover_R_depth_clause_is_not_decoration`
  (`Grover.lean:3868`) is the pattern that closes it; every other depth column needs the same.
* `Circ.cost = (cost? …).getD {}` is the same shape in the cost rail.
* `specSat` (`QParamMeaning.lean:562-572`) — the only whole-program "⊨ spec" composite — **omits
  `outcomes` entirely** and its cost conjunct is `∀`-shaped, hence refusal-satisfiable. It has no
  lane instance. Fix `specSat`; do not add a rail.
* `SpecBlock.binders` has **exactly one consumer** (`SpecBlock.pre`), so a block's `∀` binders scope
  over **one of the five lines**. And `parseSpecBlock` throws only when `requires` is missing — the
  other four silently default, straight into the two vacuity traps of Phase 4.

**Two named, dated, unfixed cost errors the proposal walked past.**
* `xCtrlCost-undercounts-the-X-lineage` (`GateLang.lean:1663-1671`) — `.X`/`.CX`/`.CCX` share one
  function by offset, asserting the three lineages coincide. `.CX` and `.CCX` do; **`.X` does not.**
* `crzCost-undercounts-by-one-rotation` (`GateLang.lean:1721-1728`) — charges 2 rotations for a term
  that emits 3.
* ⚠ And the proposal's *own* cost question — "does a `CCX` double-count as 1 Toffoli **and** 7 T?" —
  is **the wrong question**: the fields are deliberately non-disjoint *views*, and "fixing" it would
  move every published number in GE2021, Gidney-2025 and Cain–Xu. Document the views; fix the two
  errors above instead.

**The cheapest high-value item in the whole tree: a scope check for QParamSpec.**
⚠ **No free-variable check exists on the QParamSpec rail.** The legacy rail has `SProp.freeVars` and
`SProp.arrSyms` (`Core/SpecAst.lean:214,223`) *precisely* to refuse a typo that silently reads as `0`
— QParamSpec has no equivalent, and `parseAtom` turns any undeclared name into `.app f ps`, which
`evalF` evaluates to **0**. Live consequences already measured: `10_DJ.prog`'s `popCountBelow(n,a)`
evaluates to 0 because `use 01_primer.prog` is **not file inclusion**; the `arrays` header is never
read, so an undeclared array read is silently 0; `SpecFile.params` and `SpecFile.defines` are
**write-only** fields no consumer reads. Fix: ~120 structural lines mirroring the legacy shape, run
from `parseSpecFile` against `dim :: params ++ amps ++ arrays ++ define names ++ block binders`,
against a **17-module** reverse closure. It closes an entire vacuity class and un-deadens `params`.

Fold into the same pass, ~15–20 lines each, all **tightenings** (hence permitted by the syntax
freeze): **arity** (the define table is already in hand), **duplicate gadget / duplicate spec unit**
(mirror the existing `specDuplicateUnit` clause), and a **gadget-cycle DFS** over `callSites`
(place it *after* the unknown-gadget and arity clauses so an unresolvable callee still diagnoses
correctly). And ⚠ **`checkFile` never runs on the `qparmspec_def` path at all** —
`blockOf`/`defenvOf` call `parseSpecFile` only (`QParamFromProg.lean:47-57`) — so **none** of the
30 typed refusals guard a spec constant today.

★ **Instead of the proposal's "explicit coercions in a typed IR"**: one **integrality check** over
any `SExpr` in a `requires` or `resource` position — refuse `sqrt`/`log2`/`exp`/`sin`/`cos`/`pi` and
exact division outside a `floor`/`isqrt`/`ilog2` wrapper. A syntactic walk over 33 constructors that
catches the whole class, with no IR change.

**Cheap wins, in ascending cost.**
1. **`evalFast_eq_eval` is unproved** (`CostSymFast.lean:232-251`: *"attempted but not landed"*), so
   `CostExpr.evalFast` is a **second, unverified cost evaluator** — exactly what the proposal's
   analyzer-soundness clause is about, and the file already contains the proof plan and states both
   hard pieces are proved. Best effort-to-value ratio in the tree. ⚠ `ring` is unavailable in that
   module (it imports only the language) — use `simp [Nat.succ_mul]` then `omega`.
2. **`ops` and `qubits` meaning functions** — one clause each in `specLayeringOK`
   (`(supportsOf …).length` and `(qubitWires …).eraseDups.length`) plus a `resKeyHasMeaning` flip
   (`QParamLayering.lean:74`). No shipped `.prog` writes either key, so nothing goes red.
   ⚠ **`width` is NOT cheap** and must not be done the same way: `Layering.maxLayerWidth` is
   *Toffoli-only* while §7's `width` is over **all** operations — binding them is a silent
   reinterpretation, and `QParamLayering.lean`'s own header says so. It needs a width histogram
   added to `ExH.schedAll`'s `Sched`.
3. **Lookup writes `toffdepth: 2^d - 1` and nothing consumes it** — `LookupParsed.lean:323-328`
   admits no `specLayeringOK lookupReq` obligation is even *stated*. A key with a meaning function
   but no instance is invisible to `resourceIsFullyMeant`. One theorem, mirroring `dj_R_depth`.
4. **Bounds in the `resource` line.** Shor's `R_count` is a **sandwich**, not an equality, for a
   structural reason — and the grammar can only write `=`. Widen the assoc-list value to
   `ResKey × CmpOp × SExpr` (defaulting to `.eq` so every existing line still parses) and reuse the
   **existing** `CmpOp.rel`. ⚠ Keep it `@[reducible]`: `omega` unfolds only reducible definitions,
   and that is what closes every parsed clause. **This must land before Phase 4 writes Shor's
   `resource` line**, or that line cannot be written truthfully.
5. **`FormalRV/Contract/` and `FormalRV/QParamSpec/QParam*` are two unconnected vocabularies over the
   same programs** — `Contract/Instances/CircIR.lean` instantiates the bit-value `denote` rail, not
   the QParamSpec rail. One bridge, not a new contract framework. ⚠ Note
   `ancillaRestored_densityRoles_vacuous` (`Contract/Instances/BaseComIR.lean:128`): on the density
   IR the workspace column is **vacuous**, because `densityRoles` is `WorkspaceRoles.empty`.

**One thing the proposal demands that would be actively harmful.**
⚠ **Do not add recursion to `Circ`.** Recursion here means unbounded self-reference; the repo's
deliberate answer is fuel-bounded inlining with the refusal visible in the `Option`. A new
constructor costs a ~40-minute rebuild of the Shor/Spec/Lang/Descent closure, **silently passes every
catch-all guard** (§5), and must be kept in sync across **three** inliners — `expand1`, `peval1`,
`instantiate` — whose `.call` arms already differ in fuel discipline and reverse/place ordering, and
where a live bug (`peval1` place-before-reverse) survived until 2026-08-17.

---

## §3 THE PLAN

Nine phases. Each is independently landable, each turns something red or green, each names its exit
test. **Do not start a phase until the previous one's exit test passes.**

**The critical path, at a glance.**

```
0  RECOVER            restore DJ.lean (3731 lines); fix include_str; one path convention;
   (blocking)         repair the two broken gate scripts; commit; push an upstream
1  ONE SPEC LANGUAGE  QParamSpec wins; add its missing scope check / printer / checkFile;
                      fix check_one_grammar's blind regex; both guards into CI
2  LAKE               .gitattributes eol=lf FIRST; split the library; inputFile targets
3  ONE READ           one resolver (38 sites); one bundle command; round-trip covers 5 lines;
                      TRUST_BOUNDARY.md + SOURCE_BINDING.md + RESOURCE_MODEL.md
4  EIGHT LINES        needs §2.5 item 4 (resource bounds) first
5  28 COLUMNS         the bulk; DJParsed is the template; repair specSat, discharge for DJ
6  NON-VACUITY        §8's twelve generated obligations; this is how the N columns close
7  TRUST GATE         batch every ProofGate edit — one ~81% rebuild
8  LAYER AXIS         PPM / System — a decision document before any code
```

⚠ Phases 0–3 are **repair and binding**; they are what the owner's requirement actually needs and
what the external proposal was reaching for. Phases 4–6 are the **spec migration**. Phases 7–8 are
**follow-on** and neither is a prerequisite for the others.

### Phase 0 — RECOVER AND STABILISE *(blocking; hours)*

1. ✅ **DONE 2026-08-21** — `FormalRV/QParamSpec/DJ.lean` restored (3,731 lines, renamespaced), demo
   re-homed to `DJDemo.lean`, duplicate import in `FormalRV/QParamSpec.lean` resolved. **Still owed:** the
   basename-collision audit over the rest of the `Exercise/` → `FormalRV/QParamSpec/` flattening (§0).
2. Fix the five `include_str` paths in `ParserCheck.lean:82-86` → `"../../Exercise/programs/…"`.
3. Fix the two path conventions so one rule holds (§1.2 item 2). Prefer: **both take a repo-root
   relative path**; delete the hardcoded `"Exercise/"` from `FromProg.lean:160,194,241` and update the
   9 `prog_def`/`prog_env`/`spec_def` call sites. ⚠ `check_prog_sole_source.py` reads these paths.
4. Repair `scripts/check_spectem.py` (dead hardcoded path) and `check_specs_parsed.py` (`re.M` at
   `:84`, the over-count at `:183`). ⚠ Do **not** turn `--strict` on yet — it would refuse 35 rows on
   day one, and a gate that fails on day one is a gate someone disables.
5. Ladder `FormalRV.System.SurfacePPMListing` onto `scripts/system_ledger.tsv` with a STATUS, or add
   it to the audited closure roots — `check_system_ledger.py` is CI step 4 and fails today.
6. Re-derive the build status **with no rename in flight** (§1.2 item 3 — the last red was a torn
   run). Record the job count and the verdict together.
7. **Re-run all five gate scripts against the `QParam*` filenames** and re-confirm the ledger
   (43 proved / 8 rules / 2 stated / 42 LEAN fields). ⚠ They scan `FormalRV/QParamSpec/*.lean`, so a
   rename can silently change what they see — a green after a rename is not evidence until re-run.
8. Commit as **one reviewable commit**. **Set an upstream and push.**

**Exit:** `wc -l FormalRV/QParamSpec/DJ.lean` = 3731 · all eight scripts run with self-tests firing ·
`lake env lean FormalRV/QParamSpec/ParserCheck.lean` and `… ProgramsQ.lean` exit 0 ·
`LEAN_NUM_THREADS=2 lake build FormalRV` exits 0 · `git status --porcelain` empty · `@{u}` resolves.

**Blast radius:** path repair and one restore. No logical change.

---

### Phase 1 — ONE SPEC LANGUAGE *(1–2 sessions)*

**Why now:** every later phase writes spec lines, and there are currently two languages that read the
same files with different token sets. Deferring this means porting twice.

1. **Rule: QParamSpec wins** (§1.3). Retire `GExpr`/`SProp`'s *spec* role into `SExpr`/`SProp'`; keep
   `GExpr` for **program** wire arithmetic, which is a different job.
2. Move `spec_def` onto `QParamParser`, or delete it in favour of `qparmspec_def`. Either way the
   `W` column's route changes; re-verify the 7 `W` parses.
3. Give QParamSpec what it lacks and the legacy rail has: a **free-variable/scope check** (the legacy
   `SProp.freeVars`/`arrSyms` exist precisely to refuse a typo that silently reads as `0`), a
   **printer + round-trip**, and **`checkFile` on the `qparmspec_def` path** — today *none* of the 30
   refusals guard a `qparmspec_def` constant (`QParamFromProg.lean:47-57`).
4. Delete or wire up the dead `checkBanned`/`bannedTokens` (`QParamParser.lean:472-479`) — ASCII
   `<=`, `>=`, `!=`, `->` are currently **not** refused despite the grammar banning them.
5. Fix `check_one_grammar.py`'s regex so it sees `parseSpecFile`, and re-point
   `check_spec_one_home.py`'s `HOME` table **in the same diff**. Add **both** to CI.

**Exit:** `check_spec_one_home.py` exits 0 with its 9 detectors firing · `check_one_grammar.py`
reports the real parser count · both in `lean_action_ci.yml` · a QParamSpec round-trip green on all 13
`.prog` files · a discriminating control showing a mistyped identifier is now **refused** rather than
read as `0`.

⚠ **Known live instances of exactly that defect**: `isIdent` admitting non-ASCII made `posStride·W`
lex as one identifier so a clause silently read `posBase + 0 ≤ ctrl`; `Ctx.rbase` defaults to `0`
when `qWidth` fails to parse, aliasing the record band onto the data band (it fired on `MeasAdder`'s
`3·n` with U+00B7); and `use 01_primer.prog` is **not** file inclusion, so `10_DJ.prog`'s
`popCountBelow(n,a)` currently evaluates to `0`.

---

### Phase 2 — LAKE SEES THE SOURCES *(1 session — but read the cost first)*

⚠⚠ **THIS IS NOT THE CHEAP WIN IT LOOKS LIKE, AND THE PROPOSAL DOES NOT MENTION THE COST.**
`extraDepTargets` is **library-wide**, and `lakefile.toml` declares exactly one
`[[lean_lib]] name = "FormalRV"` covering all 2,355 modules. **A one-character `.prog` edit would
then invalidate every olean in the project** — a ~40-minute rebuild — against today's targeted
`lake env lean` gate that costs seconds. Decide, and write down, which you are buying.

★ **The recommended shape: split the library first.** Declare a second `lean_lib` for the spec
suite (`FormalRV.QParamSpec.*`) and hang the `.prog` input dependencies on **that** one, so a `.prog` edit
invalidates ~66 modules instead of 2,355. ⚠ This interacts with `FormalRV.lean:1768` pulling the
suite onto the default build path, and with `check_layering.py`; do it as its own commit.

1. ⚠ **Hard prerequisite: canonicalise line endings first.** A content hash of the same logical file
   differs between a Windows checkout with `autocrlf=true` and Linux CI, so the facet would
   spuriously invalidate *or* spuriously match. Add `.gitattributes` with `*.prog text eol=lf` and
   `*.lean text eol=lf`, renormalise, and record it in `SOURCE_BINDING.md`.
2. `lakefile.toml` → `lakefile.lean`, preserving `moreLeanArgs = ["-M","8000"]` and the memory-safety
   comment verbatim; split the library per above.
3. Declare the 13 `.prog` files as `inputFile` targets of the spec library.
4. Raise `--tstack` via `weakLeanArgs` only where a gate needs it (`DumpListings.lean` already needs
   `--tstack=40000`). ⚠ This does **not** rescue §2.4.

**Exit — the source-change regression, run in BOTH directions.**
⚠⚠ **The naive form of this test is REFUTED here and must not be written into CI as-is.** Measured
and recorded at `lean_action_ci.yml:61-70`: edit `DJ.prog` so its oracle genuinely differs, and
`lake build FormalRV.QParamSpec.ParserCheck` **stays green at 11 jobs**. `include_str` does not fix it;
`touch` does not fix it (Lake hashes **content**, not mtimes). Until Phase 2 lands, the only sound
check is a **content** edit to the reading `.lean`. The exit test is therefore: *after* the facet,
a one-token `.prog` edit turns plain `lake build` red, and restoring it turns it green — **and the
old measurement is re-run to confirm the failure mode is actually gone**, not merely untested.

---

### Phase 3 — ONE READ, ONE PARSE, ONE VALUE *(1–2 sessions)*

**The real binding defect is not that the text is missing — it is that one file is read twice.**

1. **One path convention.** Add `def progRoot : System.FilePath` and one `resolveProgPath` in
   `FromProg.lean`, and route **all five** command elaborators through it (**38 call sites**,
   measured). This kills the split convention of §1.2 and the CWD-relative dependency in one edit.
   ⚠ `check_prog_sole_source.py` reads these paths.
2. **One bundle command.** `qparmspec_bundle grover from "programs/Grover.prog"` — **one**
   `readFile`, **one** `parseSpecFile`, emitting **one** structure `{ block, defs, qWidth, source }`.
   Today `<lane>Req` and `<lane>Defs` are two separate reads and nothing stops
   `specOutcomes groverReq lookupDefs …`; a structure makes that **unrepresentable** instead of
   merely controlled by a per-lane `rfl`. Add `source : String` populated by the elaborator and
   compare it by `rfl` in the lane pins — that turns a convention into a type-level fact.
   ⚠ `check_spec_one_home.py` refuses a reflection command outside `FromProg.lean`.
3. **Run `checkFile` on the `qparmspec_def` path** — today none of the 30 refusals guard a spec
   constant (§2.5).
4. **Close the round-trip's blind spot.** `Show.roundTrips` already runs on all five files
   (`ParserCheck.lean:150`) and is the repo's real evidence that the parser is faithful — but
   `SpecDecl` carries only `unit` + `requires` (`Core/SpecAst.lean:284-289`) and `renderSpec` prints
   only those, so **the round-trip is blind to four of the five spec columns.** Widening it is worth
   more than any amount of embedded text.
5. ⚠ Keep `Lean.addAndCompile`, never `addDecl` — `addDecl` installs for the kernel with no LCNF and
   every downstream `#eval`/`#guard` then fails with *"Failed to find LCNF signature"*.
   ⚠ Do not add a `syntax` atom carelessly: atoms enter the **global** token table (spelling
   `spec_def … unit …` once reserved `unit` as a keyword tree-wide).
   ⚠ The emitted constants carry **no equation lemmas** (`hints := .abbrev`); preserve the
   `*_is_the_parse` `rfl` drift-pins — there are **35** `*_is_the_*` theorems and wrapping the
   constant in a structure for its own sake breaks them.
6. **Optional provenance:** `canonicalText` / `digest` fields, clearly labelled as provenance, never
   as proof (§2.1).
7. Write `TRUST_BOUNDARY.md` — kernel soundness · **parser and file reader are TRUSTED**, with the
   §2.4 measurement as the reason and `Show.roundTrips` as the evidence · build freshness ·
   the four `#verify_clean` holes and the CI coverage gap (§1.6) · resource-model adequacy ·
   scientific validity of the probability claims — and `SOURCE_BINDING.md` (reads are CWD-relative;
   `addAndCompile` not `addDecl`; no equation lemmas; LF canonicalisation).
8. ⚠ **Do not add more `#print axioms`; remove the instruction that asks for them.** `README.md:178`
   currently directs readers to `#print axioms`, which **cannot fail a build**. `#verify_clean` is
   the gate; `#print axioms` is a decoration.

**The proposal's six documents, adjudicated.** This repo has **42 root `.md` files** and that is how
`ARCHITECTURE.md` went stale in the first place. Authoring a second copy of a stale document is the
failure mode, not the fix.

| doc | verdict |
|---|---|
| `TRUST_BOUNDARY.md` | ✅ **write it** — highest value of the six, and nothing today plays its role |
| `SOURCE_BINDING.md` | ✅ write it — short, and it is the answer to the owner's actual question |
| `RESOURCE_MODEL.md` | ✅ write it — highest information density; must record the **two silent-default rails** (`Circ.cost = (cost? …).getD {}`, `Layering.supportsOf = (opSupports …).getD []`) and the **lockstep rule**: `costN?`, `costSymN` and `opSupports` must move together or a theorem goes *false*, not merely unproved |
| `DSL_GRAMMAR.md` | ⚠ **rewrite `Exercise/LANGUAGE.md` instead** — a new file leaves the wrong one in place, and `LANGUAGE.md` is stale in at least six places (it documents `qubits`/`records` header lines the parser now **throws** on). The productions are enumerable straight from `Parser.lean`. The **spec** half is already `00_GRAMMAR.md`. |
| `ARCHITECTURE.md` | ⚠ **re-measure, do not re-author** — its numbers are already wrong (2,355 modules, not 1,601) |
| `EXAMPLE_STATUS.md` | ❌ **reject the document; fix the generator.** A hand-written status table in a repo whose standing rule is *"a claim nobody can check is not a claim"* goes stale on the first commit. `check_specs_parsed.py` + one regex flag + a CI gate **is** the deliverable. |

**Exit:** the 38 call sites go through one resolver; a mispaired `Req`/`Defs` no longer typechecks;
`checkFile` guards the spec path with a discriminating control; the round-trip covers all five spec
lines; `TRUST_BOUNDARY.md` and `SOURCE_BINDING.md` exist and state measured facts.

---

### Phase 4 — WRITE THE EIGHT MISSING SPEC LINES *(1 session; no proofs)*

Lookup `A`,`S`; MeasAdder `A`,`S`; Shor `A`,`R_count`,`R_depth`,`S` (§1.4).

⚠ **Prerequisite: §2.5 item 4 (bounds in the `resource` line) must land first.** Shor's `R_count` is
a **sandwich**, not an equality, and the grammar can currently only write `=`. Without the `CmpOp`
widening, Shor's `resource` line cannot be written truthfully — and writing it as an equality would
ship a false claim.

⚠⚠ **DO NOT PORT THE DESIGN CORPUS VERBATIM.** Two shipped-vs-corpus numeric disagreements are live
and *proved*: MeasAdder `clifford` reads **14n−6** shipped vs **12n−6** in
`FormalRV/QParamSpec/Corpus/MeasAdder/30_MeasAdder.prog:50`, and Grover's `clifford` reads **+6** shipped vs **+2** in
`20_Grover.prog:46` (a 4k gap). A verbatim port introduces a **false** line. The recorded instruction
*"VERBATIM, do not author new ones"* is unsafe as written and must be read against the shipped
proofs.

⚠ Two of `00_GRAMMAR.md` §10.4's forced grammar changes may bite here and must be **decided before
writing**: **strided bands** `q[b, e : s]` (MeasAdder is on a stride-3 frame; a contiguous
`q[e1,e2)` cannot name its registers) and **per-key conditional resource values** (`rzLadder` splits
`{clifford:n}`/`{t:n}`/`{rot:n}` by `j`; **both splits are theorems**, so a flat dictionary is *wrong*
at one branch). Either is a grammar change: parser, printer, `00_GRAMMAR.md` and
`check_one_grammar.py` in one diff, with owner approval (`Core/SpecAst.lean:73-81`).

⚠ **Never widen the grammar to make a program fit.** A line that cannot be written is a finding about
the program and goes in `99_GAPS.md`.

⚠ Two opposite vacuity traps, both live: an **omitted key** inside a `resource` block reads as a
claim of **zero**, while an **entirely absent `resource` line** is **vacuously true of every cost**
(`specCostOK` is a `∀` over `b.resource`). `Shor.prog` has no `resource` line at all — its column is
not merely open, it is unstatable. Likewise `Lookup.prog:102` writes `outcomes none`, so its `S`
column is a **vacuous parse**, not a discharged one, and the ledger prints `outcomes = yes` for it.

**Exit:** `check_specs_parsed.py` reports `missing columns: (none)` for all five; the round-trip stays
green; each new line carries a `*_resource_is_not_empty`-style pin.

---

### Phase 5 — RE-SOURCE THE 28 COLUMNS *(the bulk; several sessions)*

**The template exists and is proven**: `DJParsed.lean`. Its record: the migration bottoms out in
**one lemma per lane** — the spec language looks a variable up in ℂ and floors it, the lane looks the
same variable up in ℕ, and they agree (`djCtx_lookup`) — plus two shape-bridging lemmas that carry
the lane's **existing** proof across unchanged (`Meaning.prod_stabilises`, `padBand_stabilises`: a
parsed writer denotes **one** projector; a hand-written `A` column is a **conjunction** of per-band
stabilisations).

**Order by blast radius, smallest first** (§1.4): `shor_A`(6) → `groverW`(9) → `lookupA`(14) →
`groverS`(15) → `groverRcount`(17) → `groverA`(17) → `groverRdepth`(22) → `lookupW`(27) →
`shor_S`(28) → `shor_R_count`(33) → `measAdder_S`(45) → `shor_W`(52) → `measAdder_W`(139).

**Per column:** re-point the `GadgetSpec` field to the parse (**this is the step the 43 existing
proofs skipped** — §1.4); keep the old Lean `def` as a derived lemma so downstream references
survive; prove by reusing the lane's existing proof through the bridging lemmas; `#verify_clean`.

⚠ **Deleting the old `def` can silently WEAKEN the spec.** `DJParsed.lean:504-506` records that the
parsed `ensures` expresses two of `dj_A`'s three clauses (A3 is not statable), and `:246` records the
**opposite** for `dj_S` (the parse is *stronger*). Compare the two statements before deleting either.

⚠ **Mechanical traps that will cost a session each if rediscovered.** `qparmspec_def` constants carry
**no equation lemmas** (`addAndCompile` with `hints := .abbrev`), so `simp` cannot unfold them — every
column must first `rw` with an explicit `rfl` pin. `simp only [SExpr.evalF]` must **never** reach a
parsed resource goal (it unfolds `.sum` into a `List.foldl` before a popcount lemma can fire — the
whole reason `QParamEval.lean` exists). `CmpOp.rel` is `@[reducible]` **on purpose**, because
`omega` unfolds only reducible definitions. `∧` must stay **right**-associative or every five-way
`obtain ⟨h₁,…,h₅⟩` breaks. And `specCostOK` takes a **bare `Cost`**: a column without the
`∃ cost, Circ.cost? … = some cost` weld says *the block evaluates*, not *the gadget costs*
(`MeasAdderResource.measAdder_R_same_object_holds` is the weld pattern).

⚠ **Fuel is part of the meaning.** `SExpr.evalF`'s `.app` arm is the only fuel-consuming arm; every
consumer passes the literal `64`. Grover's `groverProb(n,k)` is sound only for `k ≤ 31`. A `∀n`
obligation written over a recursive `define` is **false past the fuel, silently, by bottoming out at
0**. Both `Lookup.prog:19-22` and `Grover.prog:21-22` use recursive `define`s. Also: `elab_seq` gives
both `⨾` branches the **same** fuel, so a mismatched fuel triple is unconnectable — this exact defect
made a composed column be about a hand-built circuit and deflated a ledger 53 → 43.

⚠ **Known blockers — do not spend a session rediscovering them.** `mcz` has no matrix semantics
(a missing *definition*). Grover's `S` needs de Moivre's expansion, which is not in the tree.
Lookup's `R_depth` `Ripple` claim is false past d=3, and no `specLayeringOK` obligation for its
parsed `toffdepth` is even stated. Shor's `hR` is **open, not false** — five refutations were
retracted, and retracting a refutation is not a proof; the guilty object is the **resource walk**
(`toBaseCom` accepts a controlled Toffoli while `cost?`/`costSym` refuse it), not the program.
`width`, `ops` and `qubits` have **no meaning function at all**, so writing one of those keys
manufactures a green obligation no program can fail — `ops` is the best next candidate, since
`Layering.opWires` already computes it.

★ **AND THE LANE-LEVEL CAPSTONE IS A REPAIR, NOT A NEW DEFINITION.** `specSat`
(`QParamMeaning.lean:562-572`) is the only whole-program "⊨ spec" composite in the tree, and it is
**stated with no lane instance**, covers **three of five** columns (no `outcomes`, no
`specLayeringOK`), and its cost conjunct is `∀`-shaped hence refusal-satisfiable. Repair it in three
steps — flip the cost conjunct to the lanes' own `∃`-weld shape, add the two missing conjuncts,
discharge it for **DJ first** (the only lane carrying all five surface lines) — instead of inventing
a `Verify.Accepted`.

**Exit, per column:** it leaves `check_specs_parsed.py`'s LEAN list and enters its PROVED list; the
field of the record is the parse; `#verify_clean` accepts; and the negative control fires — delete
the line from the `.prog`, make a **content** edit to the reading `.lean`, confirm red, restore.

---

### Phase 6 — GENERATED NON-VACUITY, AND THE `N` COLUMNS *(1–2 sessions)*

`00_GRAMMAR.md` §8 specifies **twelve** obligations the system generates and no author writes.
`GadgetSpec` already enforces four structurally (§1.5). The high-value remainder, each with a live
violation already named in the corpus:

* §8.8 **callee preconditions at every call site** — nothing generates this, and `50_Shor`'s
  `modMulConst` calls `cAddModN` with `cst = 0` against the callee's `0 < cst`.
* §8.9 **footprint ⊆ constrained** — the forgotten-ancilla detector.
* §8.10 **records are write-once**, and every slot an `outcomes` line reads is written by a `measure`.
* §8.11 every `∀`-bound variable occurs in `assumes` or `requires` — `70_Gidney2025`'s
  `ventCorrectAt` binds `∀ mr < 2^width`, constrains it nowhere, and asserts total probability 2 at
  width 1.
* §8.12 no content-free clause — `70_Gidney2025`'s `spec program` opens with five conjuncts about
  literal constants.

★ **This is also how the `N` columns close** (§1.4): they are unreachable as *surface lines* and
reachable as *generated obligations*. That is the design's answer, and it is the difference between
a specification language and a comment syntax.

**Exit:** each generated obligation ships with a **discriminating control** — a unit that fails it —
drawn from the ones `98_AUDIT.md` and `99_GAPS.md` already name.

---

### Phase 7 — THE TRUST GATE *(1 session, but an ~81% rebuild)*

Batch **all** `ProofGate.lean` changes into one commit (§1.6: 1,906-module reverse fan-in):

1. Reject a non-`Prop` target (~3 lines: `inferType`, `isProp`, throw). 2. Reject a target whose
elaboration errored. 3. Report the **resolved** name so `export` aliasing is visible. 4. Add a **CI
step that audits axioms** — count ACCEPTs, count sorries, diff the axiom set — scanning
`.lake/build/**/<mod>.trace` JSON `"log"` arrays filtered against the live source list, **not** build
stdout (§1.6). 5. Decide, and record, what happens to the 33 modules / 221 gates unreachable from
`FormalRV.lean` — they include the module `Gidney2025Core.lean:16` calls *"the paper-faithful
correctness capstone"*. 6. Fill the two per-paper `Verifier.lean` files that contain **zero**
`#verify_clean` (Babbush2026, Xu2024) while `README.md:139-141` asserts all seven have gates.
7. Add `FormalRV.Verifier.ProofGate` to `ARCHITECTURE.md` §4's **R9 freeze allowlist** — at 80.9%
reverse fan-in it is the single most rebuild-expensive file in the tree and it is currently absent,
so the repo's own guard rail will not warn the next agent. 8. **Delete the misleading instruction at
`README.md:178`** telling readers to use `#print axioms`; it cannot fail a build. Keep existing
`#print axioms` lines only where a human reads the output, **never as evidence in a claims table**.
9. Fix the five docstrings still naming `Lean.ofReduceBool` as `native_decide`'s axiom — in Lean
4.29.1 it is `<decl>._native.native_decide.ax_1_1`, so any taint-scanner written against the old
name silently finds nothing.

⚠ Vacuity (#3 in §1.6) is **not** fixable inside `#verify_clean` — `∀ (h : False), …` is genuinely
axiom-clean. That is what `GadgetSpec.N_false_at` and Phase 6 are for. Say so in
`TRUST_BOUNDARY.md` rather than pretending the gate covers it.

**Exit:** the four probes in §1.6 now fail; the axiom-audit step is in CI and fails on a planted
`sorry`; `#verify_clean`'s own self-tests still pass.

---

### Phase 8 — THE LAYER AXIS: PPM and System *(design only until Phases 5–6 land)*

⚠ **This phase is much further away than it looks, and the plan should say so rather than schedule
it optimistically.** Measured state:

* There is **no** on-disk PPM source and **no** `String → PPMProg`. The only surface is an in-Lean
  macro covering **5 of 8** `PPMStmt` constructors.
* **Four incompatible "PPM program" types coexist with no stated relation**: `PPMProg`,
  `PPMProgram`, `MagicPPMProgram`, `StabProgram`.
* `PPMProg` **cannot express a loop**, so a ground listing is O(program) text —
  `shor_lp_qpe_greedy.sysprog` is ~3 MB, and no certified loop is recovered at any tested size.
* `SysProg` has **no denotational or quantum semantics at all** — `Compile.lean`'s own header: *"what
  is not proved: that the schedule computes anything."* The System layer is resources and causality.
* The VM **cannot see Pauli data**: a commuting and an anticommuting width-2 layer emit the *same*
  `Trace` (`PPMBridge.lean` §5), so no `.sysprog` artifact can carry a PPM correctness claim.
* The System layer is **frozen under an errata policy**; changing `SysProg` invalidates 14
  `#verify_clean` theorems and 26 shipped listings.
* `scripts/EmitAdderPPM.lean` is **dead** (imports a module that does not exist), and
  `check_system_ledger.py` **fails today**.
* ⚠ `FormalRV/PPM/Syntax/Program.lean` is a **zero-import leaf** allowlisted at
  `check_layering.py:106` for `FormalRV/Resource/**`. Adding *any* import to it — a parser
  dependency, or `GExpr` for parametric wires — is a **hard R3 violation for every resource counter**.
* ⚠ `scripts/DumpListings.lean` is the **only authorised writer** of `ftq_vm/listings/*.sysprog`, and
  the Python reader is written against the printed form **on purpose**. Making a `.sysprog` a
  *source* inverts that provenance argument and collapses the two-implementation cross-check into one.

**So the first deliverable here is a decision document, not code:** which of the four PPM types is
*the* IR; which fragment of `Circ` the PPM surface covers and what it **refuses**; whether the PPM
`.prog` is a source or a rendering; and where a parser can live without tripping R3 or
`check_one_grammar.py`. Only then: a `layer:` header, the manifest (A3), and one refinement edge.

**Exit:** one PPM bundle whose `canonicalText` is a `.prog` file, whose entry unit refines a named
logical bundle, and one theorem relating the two that `#verify_clean` accepts.

---

## §4 STANDING RULES FOR THE EXECUTING AGENT

1. ⚠⚠ **THE CACHE REFLEX.** Until Phase 2 lands, a `.prog` edit changes nothing Lake tracks. After
   *any* `.prog` edit, make a **content** change (append then remove a comment) to the `.lean` that
   runs the reflection command before believing **any** build result, green or red. Three false
   results in one day, in both directions.
2. **A fast "N jobs" green is a replay, not a build.** Measure by Lake's job counter.
3. **The obligation must *be* the parse — and be the record's FIELD.** A free-standing
   `*_parsed_holds` theorem is not a migrated column (§1.4).
4. **Never widen the grammar to fit a program.** That is a finding for `99_GAPS.md`.
5. **Never add a second rail.** Run `check_spec_one_home.py` and `check_semantics_rails.py` first. To
   change a ratchet, amend it **in the same diff**, with the argument written down.
6. **Handoff `.md`s are claims, not facts.** Five "blockers" turned out to be stale documentation in
   a single day; and `LANGUAGE.md`, `ARCHITECTURE.md` and three docstrings in `costN?`/`Layering`
   are known stale right now.
7. **A control that asserts "refused" is not a control.** Every negative test must fail for the
   clause it names.
8. **No `sorry`, no new `axiom`, no `native_decide` in any final chain** — and remember
   `#verify_clean` does not check `Prop`-ness or vacuity (§1.6).
9. **Strip comments and string literals before any text census** — naive greps are ~8× wrong here.
10. **Report what was skipped.** A phase delivered in part is delivered in part, and the ledger says
    which columns moved.

---

## §5 WHAT THIS PLAN DELIBERATELY DOES NOT ATTEMPT

* A **kernel-checked text↔AST equality** — measured impossible at corpus scale (§2.4).
* A **directory restructuring of `FormalRV/`** — ~8,798 modules, live layering checks, no gain.
* A **new quantum semantics** — sixteen exist, two proved to disagree; the ratchet may only shrink.
* **Closing the open mathematics** of Grover (`mcz` semantics, de Moivre), Shor (`hR`, and the
  cost-walk/lowering-domain mismatch behind it), or Gidney-2025 (**no Born rail exists**, so no
  `Pr[…]` line is writable there). These are missing *definitions*; source binding does not produce
  one.
* **Turning `60_GE2021.prog` / `70_Gidney2025.prog` into executable programs** — spec-only today,
  carrying most of the 167 documented gaps, with four §10.4 grammar changes as prerequisites.
* **Adding a `Circ` constructor** — the tree has catch-all arms (`noCall`, `basisDefined`,
  `reverseOk`, `recReadOK` all end in `| _ => true`), so a new constructor **silently passes every
  guard**; and deleting one costs ~150 pattern arms across 97 files.

---

## §6 DEFINITION OF DONE

| # | criterion | check |
|---|---|---|
| 1 | The 3,731-line DJ file is restored and the tree is green and pushed | `wc -l` = 3731 · all gates 0 · `@{u}` resolves |
| 2 | One spec language, one parser, one printer, one home | `check_spec_one_home.py` exits 0, **in CI** |
| 3 | A one-token `.prog` edit turns `lake build` red | Phase 2 regression, both directions |
| 4 | The canonical source text is inside a Lean value, and the trust boundary states exactly what is kernel-checked and what is not | `TRUST_BOUNDARY.md`, `SOURCE_BINDING.md` |
| 5 | All five shipped `.prog` files carry every line their obligations need | `missing columns: (none)` ×5 |
| 6 | **All 25 statable columns are parses AND are the record's fields** — the 10 `N` columns close through Phase 6's generated obligations, not through surface lines | the LEAN list is empty; `GadgetSpec` fields name parses |
| 7 | **`specSat` is repaired and discharged for DJ** — its cost conjunct flipped from `∀`-shaped to the lanes' `∃`-weld, and `specOutcomes` + `specLayeringOK` conjuncts added so it covers **five** columns, not three — and `#verify_clean` accepts it | Phase 5; DJ first, because `DJ.prog` is the only lane with all five surface lines |
| 8 | Non-vacuity is generated, not written, and each generated obligation has a discriminating control | Phase 6 |
| 9 | CI audits axioms, not just exit codes | Phase 7 |
| 10 | Every "verified" claim names its level — parsing Shor is not verifying Shor | the **repaired ledger, in CI**, not a hand-written `EXAMPLE_STATUS.md` |

**Final report order:** the strongest theorem now bound to a source bundle and the exact file it is
bound to · files created/modified · commands run · axiom-audit results · per-lane per-column status ·
remaining obligations · source defects needing the owner's judgement.
