# AGENT PROMPT — execute `REFACTOR_PLAN_LOWER_LAYERS.md` (PPM / QEC / System)

You are executing an approved refactor of the **PPM, QEC and System layers** of FormalRV. Your plan
is [`REFACTOR_PLAN_LOWER_LAYERS.md`](REFACTOR_PLAN_LOWER_LAYERS.md).

⚠⚠ **ANOTHER AGENT IS WORKING IN THIS REPOSITORY AT THE SAME TIME**, on
[`REFACTOR_PLAN_SOURCE_BOUND_DSL.md`](REFACTOR_PLAN_SOURCE_BOUND_DSL.md) (the logical layer) under
[`PROMPT_SOURCE_BOUND_AGENT.md`](PROMPT_SOURCE_BOUND_AGENT.md). **Read §0 of this prompt before you
touch anything.** Concurrency has already cost this tree one 3,731-line file and one falsely-red
build in a single day.

## THE GOAL, IN ONE SENTENCE

At every layer below the logical one, the program and its specification live in an external,
**parametric**, human-readable source file; the Lean proof is **bound to that file**; and below PPM
the spec is **resource only**.

---

## §0 ⚠⚠ PARALLEL OPERATION — THE RULES THAT KEEP TWO AGENTS FROM DESTROYING EACH OTHER'S WORK

**File ownership. Do not edit outside your column without saying so first.**

| | Agent A (logical) | **YOU (lower layers)** |
|---|---|---|
| owns | `FormalRV/QParamSpec/**`, `Exercise/programs/*.prog`, `FormalRV/QParam/**` | `FormalRV/PPM/**`, `FormalRV/QEC/**`, `FormalRV/System/**`, `FormalRV/Descent/**`, `FormalRV/Codegen/**`, `ftq_vm/**` |
| new modules | under `FormalRV/QParamSpec/` | under `FormalRV/PPM/`, `FormalRV/QEC/`, `FormalRV/System/` |

**Contended — coordinate before ANY edit:** `FormalRV/QParamSpec/QParamExpr.lean` and
`QParamAst.lean` (the shared expression core and `ResKey` — you need them, Agent A owns them) ·
`scripts/check_*.py` · `lakefile.toml` · `.github/workflows/*.yml` · `FormalRV.lean` ·
`FormalRV/Shor/Program/GateLang.lean` (`Circ`, `GExpr`, `Cost` — a 569-module reverse closure;
**never** edit it without agreement) · `FormalRV/Contract/**`.

**Four hard rules, each earned by an incident this week:**

1. **NEVER run a build while the other agent is renaming or moving files.** The last red build in
   this tree was a *torn run* — a build reading files mid-rename. Announce before a long build;
   re-run rather than trust a red taken during churn.
2. **NEVER `git add -A` / `git commit -a`.** Stage explicitly, by path, within your column. A blind
   stage in this tree has already committed a 58-line demo over a 3,731-line proof file.
3. **Before any file move, run the basename-collision check.** Two files collapsing onto one path is
   how the loss happened:
   `comm -12 <(ls dirA | sort) <(ls dirB | sort)`
4. **Re-verify paths at the start of every session.** This tree has been renamed **three times in one
   day** (`Exercise/`→`Spec/`→`Qparam*`→`QParamSpec/`, and `Lang/`→`QParam/`). Any `file:line`
   citation older than your session is a hypothesis.

**Current layout, verified — confirm it is still true before you rely on it:**

```
FormalRV/QParamSpec/           the spec layer   (was FormalRV/Spec/)
FormalRV/QParamSpec/QParam*.lean   spec language modules (QParamAst, QParamExpr, QParamParser, …)
FormalRV/QParamSpec/QParam/    the .prog corpus + 00_GRAMMAR.md
FormalRV/QParam/               the Circ example/semantics layer (was FormalRV/Lang/)
namespace FormalRV.QParamSpec.QParamSpec ; commands qparmspec_def / qparmspec_defs
```

---

## READ FIRST — budget 90 minutes

1. `REFACTOR_PLAN_LOWER_LAYERS.md` — **all of it.** Especially §0 (why this is inverting renderers,
   not inventing languages), §2.6 (corrections — three overturn earlier text), §3.0 (the owner's
   four rulings), §3.6 (the design results, D1–D9), §5 (what is decided vs open).
2. `FormalRV/QParamSpec/QParam/00_GRAMMAR.md` — the language you are extending, not replacing.
3. **`Exercise/programs/DJ.prog` and `MeasAdder.prog`** — ★ **your model for what "clear and human
   readable" means.** Every source file you create must be readable in the same way: declared widths,
   named gadgets, mandatory `@` placement, loops that stay loops, a `spec` block per unit.
4. `FormalRV/QParamSpec/DJParsed.lean` — how an obligation *becomes* a parse.
5. `FormalRV/QEC/Parametric/Render.lean` + `RenderCheck.lean` — the printer to invert, and the two
   properties its checks already state (blindness detector; parameter-independence).

⚠ Every `.md` in this repo is a **claim**. Re-derive before relying on it. Both `99_GAPS.md` and the
plan itself have already been corrected against the code.

---

## MILESTONES

### N0 — GROUND TRUTH AND THE ONE STRUCTURAL DECISION *(first, and short)*

Re-verify the plan's §0 table against the current tree (paths move here). Then confront the finding
that determines whether N1 is even reachable:

⚠⚠ **THE CHAIN IS BROKEN AT PPM→QEC.** There is **no `PPMProg → QecProgS`** and **no
`PPMProg → QECProg`** anywhere in the tree. The shipped System listing descends from
`QEC.Kernel.ShorIndexed.shorI` — a **hand-written QEC-layer program** — not from any PPM program the
logical layer compiled to. So "carry an Exercise program down to QEC and System" **cannot be done
today** without building that arrow.

**Your first deliverable is a written decision between:**
* **(a)** build the `PPM → QEC` arrow, so one Exercise program descends the whole stack; or
* **(b)** demonstrate QEC and System on their own existing programs, and record the missing edge in
  `TRUST_BOUNDARY.md` as a named gap.

**(b) is the honest smaller first step and is recommended for N1.** Do not silently pick one — write
the decision down with its cost, and get it confirmed.

### N1 — A CLEAR, HUMAN-READABLE PROGRAM **WITH A SPEC** AT PPM, QEC AND SYSTEM

★ **This is the milestone the owner asked for. It is a readability-and-binding milestone, not a
mathematics milestone.** One small program per layer, in a source file a stranger can read, with a
spec attached and the Lean object bound to the text.

**Take `Exercise/programs/DJ.prog` as the model and, where possible, as the subject.** DJ is the
smallest lane, carries all five surface lines, and is `H`/`CX`/`measure` — inside `toPPMSymN`'s
coherent fragment. `MeasAdder.prog` is the natural second: it is the *measured* adder, which is what
the PPM layer exists for, and it is closed at the logical layer.

Work in this order (plan Phases L0–L4):

1. **L0 — `PPMSymN` gains `call`** (ruling R-1). Add the constructor reusing `MapExpr`, add its arms
   in `rots`/`elab`/`events`, and change `Circ.toPPMSymN`'s `.call` arm from `none` to
   structure-preserving. ⚠ `PPMProg`'s slot binding is **positional and global**, so gadget
   measurements renumber on inlining — **reuse `Circ`'s record-band discipline, do not invent a
   second.**
2. **L1 — the PPM surface.** A parser for `.ppm` targeting `PPMSymN`, reusing the `.prog` statement
   grammar and `GExpr` **unchanged** (rulings R-2, R-3) and swapping only the leaf alphabet.
   ★ **The printer already exists**: `PPMProg.render` (`PPM/Syntax/Notation.lean:121-140`) prints all
   8 constructors and has **zero consumers** — it is the write half of a round trip with no read
   half. Build the read half. **One edit first**: `s!"c{dst}"` → `s!"c[{dst}]"`, which breaks nothing.
   ⚠ `render` prints `.correct` and `.correctQ` **ambiguously** — fix the printer *before* inverting it.
3. **L2 — the PPM spec column.** `requires` + `resource` first (both reuse the spec half unchanged),
   then `assumes`/`ensures`. ⚠ **The PPM state sort is a STABILIZER assertion, not a ket** — and the
   reason is provable, not stylistic: `progDenote` composes the non-unitary `projHalf`, so a branch
   output is sub-normalised and a ket *equality* is false by the branch scalar. A stabilizer claim
   `axisMat d P · ψ = ±ψ` is scale-invariant. One new **sort**, not a new language.
4. **L3 — the System surface.** Parse `SysProg.pretty`'s output; it serves both the parametric and
   ground forms (they differ only in the argument passed). ⚠ Split into **L3a** (spelling + the
   arithmetic change + errata entry) and **L3b** (parser + a new `resource:` line). See "The R-3
   sting" below.
5. **L4 — the QEC surface.** ⚠ **Fix `GExpr.prettyP`'s precedence bug first** — it drops parentheses,
   so the printed text denotes a *different number* than the program computes, and a form with that
   bug cannot become a source. Then invert `Render.lean:142`, keeping `RenderCheck`'s blindness and
   parameter-independence tests as the acceptance gates.

**Done when:** for each of PPM, QEC and System there is a source file a stranger can read, with a
`spec` block, whose Lean object is **the parse of that file**; a `roundTrips`-style
`parse ∘ render = id` check passes; each has at least one **proved** resource obligation with a
discriminating negative control; and the N0 decision is recorded.

### N2 — CONSOLIDATE UNTIL IT CARRIES PARAMETRIC SHOR

Widen from the demonstrator to the real target: **parametric Shor as it appears in Gidney–Ekerå 2021,
Gidney 2025, and Cain–Xu 2026** (`FormalRV/Audit/GidneyEkera2021/`, `FormalRV/Audit/Gidney2025/`,
`FormalRV/Audit/CainXu2026/` — "QianXu" refers to Cain–Xu; there is no `QianXu` in-tree).

This means, in order: the anchor theorems (L5), the per-layer resource key sets with their
`resourceIsFullyMeant` gate, the manifest with a `layer:` header and refinement edges (L6), and only
then the papers' own programs.

⚠ **Known before you start, so you do not rediscover them:**
* The four `ge2021_coherent_*.sysprog` listings (**19.5 MB**) are **untracked and not gitignored**,
  while five pytest regressions depend on them. A fresh clone cannot run them.
* `scripts/EmitGidneyPrograms.lean` is **behind two breaking `GateLang` changes**, so the Gidney
  `PROGRAM_*_EXACT.txt` dumps **cannot be regenerated**. Do not bind anything to them.
* G25 has **no PPM program for its actual body** — only 2 of ~50 gadgets are reversible leaves. A
  G25 PPM resource spec today covers 2 of 50.
* GE2021's PPM→surgery theorems are about the **wrong program**: instantiated at `shorArith`
  (vanilla Shor), not at the GE2021 program.
* `scripts/check_system_ledger.py` **fails today** and is CI step 4.

**Done when:** the per-layer resource vocabularies exist with meaning functions and the
`resourceIsFullyMeant` gate; at least one anchor theorem per layer edge; the manifest expresses "this
PPM program realises that logical program"; and a written, honest statement of how far the parametric
Shor chain actually reaches.

---

## THE DECIDED RULINGS — do not re-open (plan §3.0)

* **R-1 Gadgets at PPM: yes.** `PPMSymN` gains `call`.
* **R-2 As few languages as possible.** `IdxExpr` merges into `GExpr`. No new expression language
  without explicit approval.
* **R-3 Never `..`.** The conditional language and `@map` are unified with the top layer:
  `for lo ≤ v < hi:`, `if p:`/`else:`, `when c[k]:`, `@ shift(m):`.
* **R-4 PPM keeps `assumes`/`ensures`** — with a stabilizer state sort (see L2).

### ⚠⚠ The R-3 sting — the one place a ruling collides with an existing contract

Banning `..<` is bounded (11 listings, 30 occurrences, `parse_listing.py:14,138`) but **not
cosmetic**. `parse_listing.py:126` states the Python side mirrors `IdxExpr.eval` *"exactly, including
the silent 0 for an unbound name and truncated subtraction"* — precisely the two defect classes
`00_GRAMMAR.md` §1 eliminated from the top-layer language. **Adopting the top-layer language changes
what an unbound name and a subtraction MEAN at the System layer.**

That is the right change, but it is a coordinated **Lean-printer + Python-parser + regenerated-artifact**
commit on a layer **frozen under an errata policy**, and it must land atomically with the VM's
differential harnesses re-run **at their documented case counts** (lowering them removes the coverage
that found the last three engine disagreements). **Get this confirmed before starting L3a.**

---

## LAWS AND TRAPS — each one measured

1. ⚠⚠ **The cache reflex.** Until the Lake work lands, editing a source file changes **nothing Lake
   tracks**. After any such edit, make a **content** change to the `.lean` that reads it before
   believing any build result, green or red.
2. **A fast "N jobs" green is a replay, not a build.**
3. ⚠ **Adding ANY import to `FormalRV/PPM/Syntax/Program.lean` is a HARD R3 layering violation** — it
   is a zero-import leaf allowlisted for every counter under `FormalRV/Resource/**`. Your surface is
   a **new module importing the leaf**, never an edit to it. Same trap at
   `FormalRV/System/Core/Architecture.lean` and `FormalRV/QEC/Circuit/PhysCircuit.lean`.
4. ⚠ **A new `Circ → PPM`-shaped declaration FAILS CI.** `check_semantics_rails.py` names
   `PPMProg`, `PPMSym`, `PPMSymN`, `Rot`, `QecProgS`, `LProg` as rival target IRs. Amend the
   allowlist **in the same diff**, with the argument — never route around the detector by renaming.
5. ⚠ **Adding a k-binding constructor to `PPMStmt` makes `Descent/PPMBorn.lean:255` FALSE.** Your
   `call` goes on `PPMSymN` (in `Descent/`), not on `PPMStmt`.
6. ⚠ **A resource spec whose RHS is not computed from the layer ABOVE is satisfied by a compiler that
   emits nothing** — `erasing_compiler_is_not_anchored` (`Contract/Transfer.lean:1096`), machine-checked.
7. ⚠ **Resources do NOT descend along a semantic refinement** —
   `cost_does_not_descend_along_refines` (`:519`), machine-checked **false**. Resources ride the
   **compiler function**. And compiler soundness is **not** a biconditional (`~:1040`).
8. ⚠ **`Anchored` forces one resource type across source and target**, so a per-layer vocabulary is
   not expressible with it. Use `AnchoredVia (φ : P_src → P_tgt)` (plan §2.6 C2).
9. ⚠ **Silent-default vacuity is everywhere below the logical layer**: `groundPPM`/`paramPPM` end in
   `.getD []` / `| none => []`, and `[]` is a well-formed PPM program that schedules, serialises,
   emits a valid listing and makes **every count zero**. `Circ.toPPMNE?` (`Descent/PPMNonVacuous.lean`)
   is the written fix that nothing uses yet.
10. ⚠ **`useT`/`useCCZ` denote the IDENTITY matrix**, so magic injection is semantically inert on the
    live IR — no theorem can tie "costs N magic states" to "implements U". Magic is a **resource**
    key by construction.
11. ⚠ **Two PPM keys arrive compromised**: `countMagicT` **under-counts** (a depth-≥4 rotation
    consumes further magic with no `.useT`), and `countMagicCCZ` has **no source anchor** — nothing
    compiles to `.useCCZ`, so `magicCCZ: 0` is satisfied by every compiled program. Ship both as
    bounds (`≥`) or not at all.
12. ⚠ **QEC's `surgeries`/`progMerges`/`progRounds` are proved unsound on triangular nests**, and the
    committed listing consumes them. Bind to `QEC/Kernel/Resource`'s exact-sum rail, and reuse the
    `Column` record (`ShorD25.lean:360`) — already a proved resource meta-rule set.
13. **Never widen the grammar to fit a program.** That is a finding for the gap register.
14. **A control that asserts "refused" is not a control.** It must name the constructor or exhibit
    the accepted sibling.
15. **No `sorry`, no new `axiom`, no `native_decide` in a final chain.** ⚠ 139 of 276 QEC files use
    `native_decide` today — do not inherit the habit.
16. ⚠ **Do not make a ground `.sysprog` a source.** A file is a SOURCE iff the Lean object is obtained
    *from* it by parsing. Making an OUTPUT *parseable* is fine and does not collapse the ftq_vm
    independence argument; what would collapse it is (i) a hand edit to the artifact that changes the
    Lean program, or (ii) a Lean resource number computed from a parse. **Forbid exactly those two.**

---

## HOW TO VERIFY ANYTHING

```bash
python scripts/check_layering.py          # R1-R3 hard rules — your most likely tripwire
python scripts/check_semantics_rails.py   # no new Circ → quantum/target rail
python scripts/check_system_ledger.py     # currently FAILS; CI step 4
python scripts/check_one_grammar.py       # one program grammar
python scripts/check_specs_parsed.py      # the logical ledger (Agent A's, but read it)
lake env lean FormalRV/QParamSpec/ParserCheck.lean   # cache-proof
pytest ftq_vm/backend/tests               # the VM harnesses
LEAN_NUM_THREADS=2 lake build FormalRV    # ~8,676 jobs; announce first (see §0 rule 1)
```

---

## WORKING DISCIPLINE

* **One reviewable commit per phase**, staged by path, inside your column.
* **Announce before**: a long build · any file move · any edit to a contended file · any ratchet
  amendment.
* **Ask before**: changing `SysProg`'s syntax (errata event) · editing `GateLang.lean` · adding a
  `Circ` or `PPMStmt` constructor · adding a grammar production · anything that moves a published
  number.
* **When the plan and the code disagree, the code wins** — and say so. The plan has been corrected
  three times this way; that is the process working, not a failure.

## REPORT, IN THIS ORDER

The N0 decision and its rationale · the strongest source-bound object now existing at each layer, and
the exact file · files created/modified · commands run with output · which gates changed state ·
what you skipped and why · anything needing the owner's judgement.
