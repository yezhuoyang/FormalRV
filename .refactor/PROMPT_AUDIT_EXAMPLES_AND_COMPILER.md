# NEXT SESSION — HUNT BUGS IN THE EXAMPLES AND IN THE OCaml COMPILER

**You are not building. You are BREAKING.** Your job is to find as many real defects as you can in
(a) every example under `FormalRV/Examples/`, and (b) the OCaml compiler chain
`.qppm → .qec → .sysprog`. A finding you cannot demonstrate is not a finding.

**Read in this order:** this file → `MEMORY.md`'s standing rules → `FormalRV/Examples/README.md` →
`compiler/README.md`. Do not report anything until you have reproduced it.

---

## 0. ⛔ READ THIS BEFORE YOU TOUCH ANYTHING

**ANOTHER SESSION EDITS THIS TREE WHILE YOU WORK.** Measured, repeatedly, on 2026-09-01/02: a file
changed 14 seconds between two of my reads; `Audit/Gidney2025/Resource/Loop3.lean` was rewritten
(330 lines) mid-session; `QParamSpec/SpecTripleCallFrame.lean` appeared at 05:08. **Before blaming
your own change, run `git log -3` and `ls -l --time-style=+%m-%d_%H:%M <file>`.** If a file's mtime
is newer than your last edit, it is not yours.

**THE TREE HAS LARGE UNCOMMITTED WORK, INCLUDING MINE.** `git status` is not a clean baseline.

**THESE FAILURES ARE PRE-EXISTING — DO NOT "FIX" THEM AND DO NOT COUNT THEM AS FINDINGS:**

| failure | evidence it predates you |
|---|---|
| `QParamSpec/ParserCheck.lean:178` — `Shor.prog: text round-trip FAILED` | `Shor.prog` and `Parser.lean` both carry uncommitted edits present at session start; neither is mine |
| `scripts/check_spec_one_home.py` exits 1 (`inductive SExpr`/`SProp`/`CmpOp`, `def parseSpecBlock`) | all four exist **at HEAD** — verified with `git show HEAD:<file>` |
| `Audit/Gidney2025/Resource/Tail.lean` type mismatches | the other session's in-flight `Loop3.lean` signature change |
| `Textbook/tools/extract.py` — 26 `✗` | all on files outside the moved set (`FormalRV/Shor/Program/GateLang.lean` does not exist) |

A bare `lake build` reports ~214 pre-existing errors. **Build named targets, never the whole lib.**

---

## 1. THE DESIGN PRINCIPLES YOU ARE AUDITING AGAINST

These are the owner's, stated verbatim across several sessions. **A violation of any of them is a
first-class finding, even if everything compiles.**

### P1 — EVERY RESOURCE IS DECLARED, SYNTACTICALLY, IN THE PROGRAM

A program/gadget declares its totals in a bracket, exactly as `.prog` does:

```
program groverProgram[q: rec + n, c: n]          -- .prog
```

At the system layer the same must hold: total **data** qubits, total **ancilla** qubits, total
**classical bits** (there may be two classical registers). The declaration is a **bound**, and it
exists so that (i) every index access can be checked in range, and (ii) the SSA rule is checkable.

⚠⚠ **THE TRAP THAT ALREADY BIT ONCE.** A declaration computed by walking the body
(`gtotals = totals_of body`) is **unfalsifiable** — it cannot disagree with the body because it is
the body. The declaration must come from the **allocator cursors**, and `check_declared` must be
able to REFUSE. Verify that it still can: feed it a program whose access exceeds its bracket and
confirm it fails.

### P2 — THE ONLY REUSABLE RESOURCE IS A DATA QUBIT

Everything else is VM-provided and **must follow SSA**: allocated once, written once, never reused.
Ancillas, classical bits, syndrome slots, seam bits — all SSA. Data qubits, and only data qubits,
may be written repeatedly.

### P3 — NAMES FOLLOW THE NORM; NO ARBITRARY NAMES

| layer | allowed register names |
|---|---|
| `.qec` | `LogicData<i>`, `LogicalAncilla`, `LogicDataMerged<n>`, `c`, `syndrome` |
| `.sysprog` | `data`, `ancilla`, `c`, `syndrome` |

⚠ **`ancilla_patch` was a real violation that shipped** — the fix was not a rename but a **cursor
merge**, because otherwise `ancilla[7]` would have denoted two different qubits. When you find a
stray name, ask whether it is only a name or a second allocator.

⚠ **TWO KINDS OF ANCILLA COEXIST AT `.qec` AND MUST NOT BE CONFLATED.** `LogicalAncilla` is a
LOGICAL helper patch (T-injection) and **its QEC code type must be declared** just like
`LogicData`'s; physical ancillas serve lattice surgery and syndrome storage. Lowering
`LogicalAncilla[0,1)` to actual physical ancillas is the `.qec → .sysprog` obligation.

### P4 — INDICES ARE 0-BASED AND CONSECUTIVE, PER UNIT

Classical bits are 0-based **per unit**, consecutive, start at 0, never reused. PPM carries a second
such set. Ancillas always start `|0⟩`. Every VM-scheduled band starts at index 0.

### P5 — SYNTAX CONVENTIONS THE OWNER FIXED BY HAND

* No `consumes …` postfix anywhere. It was deleted; it must not come back.
* **The arrow always points right**: `c[0:3] -> decode_syndrome`, never `<- c[0:3]`.
* Parametric range shorthand is required where it applies: `data[dbase : dbase + 4]`, not four
  separate operands.
* `@ map` is **postfix on a call**; a `@ shift(b):` *block* is ill-formed and the parser refuses it.
* A caller **cites** its callee — never inlines, never unrolls it.
* `.qec`/`.prog`/`.qppm` text is **first class**; Lean never renders it.

---

## 2. WHERE EVERYTHING IS (post-reorganisation, 2026-09-02)

```
FormalRV/Examples/<Example>/        one folder per example — 17 folders, 103 modules
    <nn>_<Name>.prog .qppm .qec .sysprog      the artifacts
    *.lean                                     that example's proofs
FormalRV/Examples.lean               the aggregator — MUST list every module (no lakefile glob)
FormalRV/Examples/README.md          the artifact equation, the record-base defect, what is open
FormalRV/QParamSpec/                 GENERAL ONLY now (35 files); Basis/ 23, Core/ 8
FormalRV/QParamSpec/Basis/           CostAlgebra, AncillaFreshness, BasisAct, ZeroAtCalculus, Rail…
FormalRV/Audit/                      ⛔ NOT YOURS. Do not restructure it. Reading is fine.
compiler/lib/*.ml                    gexpr code qppm_ast qppm_parse rules1 rules2
                                     qec_ast qec_print sys_ast ssa_check surgery prog progc ppmc
compiler/bin/main.ml                 the CLI
compiler/examples/                   01_memory, 02_tinject, 03_loop_call, jointZZ (+ generated)
```

Artifact census: 34 `.prog`, 32 `.qppm`, 34 `.qec`, 11 `.sysprog`.

**The chain.** `.qppm --R1--> .qec --R2--> .sysprog`, rule tables `rules1.ml` / `rules2.ml`.
The compiler is **code-aware**: it must know the QEC code (Surface, LP) *before* compiling.

**The six checkers** live in `ssa_check.ml`: `check` (`.qec` bands), `check_ancillas`,
`check_schedule`, `check_bits` (classical SSA), `check_requests` (virtual-resource SSA, data exempt
**by name**), `check_declared` (index bounds).

---

## 3. HOW TO LOOK — THIS REPO'S GREEN SIGNAL LIES

Every line here is a defect this repo actually shipped. Treat each as a search strategy.

1. **A tally is not a text, and a self-test can test a fiction.** A checker that reports `OK` may be
   scanning an empty set. **On 2026-09-02 five guard scripts were one directory rename away from
   exactly that**, one of them a hard CI gate. Make every checker prove its coverage before you
   believe its verdict.
2. **When you build both the producer and its checker, the checker is the more likely bug.** It has
   happened here: the emitter was right and the checker was broken.
3. **Adversarial controls or it did not happen.** For every checker, construct a program it *should*
   refuse and confirm it does. A guard with no negative control is decoration. Look hard at
   `check_requests` — a dead guard (`cnt.allocs > cnt.requests` where one constructor incremented
   both) already had to be replaced once.
4. **Byte-identical output only covers what it depends on.** `--check` passing does not mean the
   rail is right; it means one rail is stable.
5. **A grep cannot see a type-directed `⟨…⟩`,** and a line-based `.prog` sweep reads `define`
   continuations as calls.
6. **An unreachable `.lean` is never compiled.** `lakefile.toml` has no glob. Compute reachability
   from `FormalRV.lean`; do not trust importer counts (`scripts/` is not a `lean_lib`).
7. **Compile the test cases and check them NUMERICALLY on small cases.** A `.qppm` that type-checks
   and denotes the wrong channel is the failure mode that matters.
8. **OCaml evaluates `a::b`, `[a;b]`, `a@b` RIGHT-TO-LEFT** — with a mutating cursor that reverses
   your allocation order. This shipped twice. Grep `rules1.ml`/`rules2.ml` for list construction
   around any `ref`.
9. **`git log -3` before blaming your own change.**

---

## 4. WHAT TO ATTACK — ranked by where defects have actually lived

### A. The emitter/checker seam (highest yield historically)

* Re-derive each of the six checkers' **negative control** and run it.
* `check_requests` exempts data **by name**. What happens to a register that is *named* `data` but
  allocated by the VM? Or a data register under a different name?
* `check_declared` reads bounds from cursors. Find a program where a cursor advances without the
  bracket following, or vice versa.
* `request_ancilla count=n` once marked only its base — invisible until patches became ranges.
  Look for the same shape in every other multi-slot request.

### B. `LogicalAncilla → physical ancilla` lowering

This was the newest work and the least exercised. For each `.qec` that declares `LogicalAncilla`:
does its QEC **code type** get declared? Does the lowering allocate the right number of physical
ancillas for that code? Does it collide with the surgery chain's ancillas?

### C. T-injection

The injection must land on a **declared logical helper patch** and be verified **with respect to
the specified code** — not on an arbitrary qubit set. `FormalRV/Compile/SurgeryVerified.lean`
carries `tInject`, `verifyGenuineX`, `jointOnEveryBlock` and three escalating controls
(`built_zero`, `built_junk`, `built_dropPort`). ⚠ Its §4 was **once vacuous** and the repo's own
`canonicalX_targets_is_vacuous` proves the old predicate said nothing. Check the current one is not
vacuous the same way: build a wrong gadget *through the builder* and confirm refusal.

### D. Every `.qppm` compiles under every code

Recompile all 32 `.qppm` under Surface **and** LP. Compare against the shipped `.qec`/`.sysprog`
byte for byte. Any file that no longer round-trips is either a stale artifact or a live bug — the
repo has shipped **both**, and two paper `.qppm`s were stale by exactly two gadgets each.

### E. Naming and SSA sweep across all artifacts

Mechanical, but do it properly: for every `.qec` and `.sysprog`, enumerate **every register token**
and refuse anything outside the P3 table. Then, for every VM band, confirm indices are 0-based,
consecutive, and written once. Report the count of tokens examined — a sweep that examined nothing
is the failure mode in §3.1.

### F. The examples' own specs

`FormalRV/Examples/README.md` §"still outstanding" names three units the artifact sweep did not
close (`60_GE2021`, `70_Gidney2025`, `ex_Lookup`). Confirm they are still exactly those three and
that nothing silently joined them.

---

## 5. EVIDENCE STANDARD

A finding must carry: **file:line**, the **literal source text**, and a **demonstration** — a build
error, a `#eval`/`lean_run_code` reproduction, a checker run that refuses, or a compiled artifact
that differs. "This looks wrong" is not a finding. Rank by severity and say plainly which are
CONFIRMED and which are PLAUSIBLE.

⚠ **A recorded refusal is a hypothesis** — 6 of 10 in this repo were wrong when the statement was
actually grepped. If a comment says something is impossible, check it yourself.

**Prefer few real findings to many plausible ones.** If you use subagents, have them try to
*refute* each finding from the source before you report it; several of my "obvious" hazards were
correctly refuted that way, and the one that mattered most was one I had not thought of at all.

---

## 6. THE ONE I ALREADY KNOW ABOUT, SO YOU DO NOT SPEND A DAY ON IT

`Grover.lean`'s and `DJ.lean`'s `recProj` are **two different definitions** (4-arg with an oracle
marker vs 3-arg). The record-band/readout rail is stated over Grover's. Unifying them is a design
decision, not a refactor — the owner has not made it. Note it if you touch it; do not "fix" it.
