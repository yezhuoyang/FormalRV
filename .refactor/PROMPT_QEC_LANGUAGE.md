# NEXT SESSION — consolidate `QParamQEC` / `QParamSpecQEC`, and compile every `PPM/Examples` artifact

**Your job in one line: make every `.qppm` in `FormalRV/PPM/Examples` compile to a `.qec` that
PARSES, over surface *and* LP codes — with the gadget structure intact.**

★★ THE MILESTONE IS THE FOURTEEN ARTIFACTS, NOT THE MACHINERY. The lowering, the index algebra and
the cost columns are built and green. What is missing is that **5 of 14 lower, 0 of 14 round-trip,
and the compiled output inlines every gadget**. Fixing those three things is the whole job.

⚠⚠ **READ §1 AND §2 BEFORE WRITING ANY LEAN.** §1 is an owner ruling that inverts how artifacts are
produced. §2 is a defect that is mid-fix and will bite you in the first hour if you do not know it.

---

## 0. RUN THESE FIRST — state as of 2026-08-24, end of session

```
lake build FormalRV.QParamQEC.FilePins FormalRV.QParamQEC.OfGExprPins \
           FormalRV.QParamSpecQEC.Pins FormalRV.QParamQEC.Lower FormalRV.QParamQEC.Render
lake env lean --run scripts/ProbeLowerAll.lean      # the corpus census — 14 files
lake env lean --run scripts/EmitQecFromQppm.lean    # the compiler — writes QEC/Exercises/*.qec
```

⚠ **NEVER `lake build … | tail`** — the pipeline reports *tail's* exit code. A task notification
said "exit code 0" this session for a build that was `LAKE_EXIT=1` with 50 errors. Redirect to a
file, echo `$?` on its own, and read the COUNTS.

⚠ **`lake build FormalRV.QEC` FAILS, AND NOT BECAUSE OF THIS WORK.**
`Descent/{PushEmbed,CallInv}.lean` — 47 errors from `GExpr.ifLt` (added `edf17cd6`, 2026-08-22)
never getting its match arms, plus `CallInv` referencing identifiers the `Circ.inv` deletion
removed. Both files are clean in git and mention none of the QEC types. Another session's
territory. Build QEC modules **by name**.

**The census, re-measured on every run of `ProbeLowerAll`:**

```
14 .qppm  →  5 lower  |  4 are LIBRARIES (no program block)  |  2 truly recursive  |  3 ordering bug
```

| lowers | nodes | | refused |
|---|---|---|---|
| `10_DJ` | 276 | | `40_Lookup`, `ex_Lookup` — `unaryQROMSegCoh` is SELF-RECURSIVE. Correct refusal. |
| `ex_DJ` | 276 | | `ex_Grover`, `60_GE2021`, `70_Gidney2025` — see §3. **Not** really cyclic. |
| `20_Grover` | 4580 | | |
| `30_MeasAdder` | 2818 | | |
| `ex_MeasAdder` | 2818 | | |

⚠⚠ **`01_primer`, `cuccaro`, `gidney`, `modmult` REPORT `OK nodes=1`, AND THAT IS `.skip`.**
They are LIBRARIES — `QParamPPM/File.lean:384-387` names exactly these four as having no
`program` block. `.nop` lowers to `.skip` and the probe printed OK. **Fix the census to refuse
`nodes ≤ 1` as a non-result before you trust any number from it.** A success criterion of "did not
error" is how this rail keeps producing vacuous greens.

---

## 1. ⚠⚠⚠ THE OWNER'S TWO RULINGS — THEY DECIDE THE ARCHITECTURE

### 1a. THE `.qec` FILE IS FIRST CLASS. Lean only PARSES it.

> *"Defining program in Lean and rendered in .qec file is the wrong way to go. Instead, you should
> directly write .qec file, and only parse it by Lean. .qec file is the first class citizen."*

A `.qec` produced by printing a Lean term is a REPORT ABOUT that term — the term becomes the truth
and every property proved holds of it rather than of the artifact anyone reads. That inverts the
arrow `qec_def` exists for. `QParamQEC/Render.lean` is therefore **demoted to a round-trip check**
(`parse ∘ render = id` on an already-parsed file), and its header says so.

⚠ A COMPILER `.qppm → .qec` is still legitimate — it emits TEXT from another artifact, not from a
hand-built Lean term. `scripts/EmitQecFromQppm.lean` is that compiler.

### 1b. GADGET STRUCTURE MUST SURVIVE. Do not inline.

> *"please don't inline the gadget calling … these 2 gadgets should still exist, compiled
> separately to .qec!!!!"*

**Measured: `10_DJ.qppm` has 12 `gadget` blocks; the emitted `10_DJ.qec` has 0.** See §2.

### 1c. The other four rulings, all already applied

* **No `syscall` keyword, no factory.** `magic |T> xN -> anc[lo,hi)`. Where the state came from is
  the system VM's problem.
* **Every ancilla is allocated by a syscall first** — hence the scoped `alloc anc[lo,hi):` form.
* **Naive sequential qubit map.** `q[i]` is the *i*-th logical qubit `codes:` lays out. A gadget has
  **no map of its own**; a called gadget follows the program's.
* **Simplicity: justify every primitive as non-derivable.** `if` and `ppmrotQEC` are PRODUCTIONS,
  not primitives. `condMerge` and `mergeBatch` ARE primitives (proved non-derivable — see §5).

---

## 2. ⚠⚠⚠ THE LIVE DEFECT — gadget inlining, mid-fix

`QParamQEC/File.lean.callProg` encodes `g(e₁,…,e_k)` as `k` nested ONE-TRIP `forRange`s binding the
formals, under `k` more that snapshot the arguments. **I argued this was not inlining because it
needs no fuel. That was wrong** — splicing the body at the call site IS inlining, and the callee's
name does not survive. It is the same defect `Descent/CoherentPPM.lean:1060` records at PPM.

**THE FIX, owner-approved and IN FLIGHT (workflow `wf_33afa8bf-8de`):**

```lean
QECProg | call (name : String) (args : List IdxExpr)      -- APPENDED AT THE END
```

* ⚠ **The BODY is not in the node.** The gadget environment travels beside the program, as
  `PPMGadgetEnv` does at PPM. A body in the node re-inlines it.
* ⚠⚠ **`ShorD25.Column` has fields `val`/`seq_add`/`loop_exact` AND NOTHING ELSE**, so a new arm
  leaves every instance silently unconstrained. **Add `call_exact` and make every instance discharge
  it.** Do not add the constructor without the law — that objection is real, it is just answerable.
* ⚠⚠ **Every walk with a catch-all `| _ =>` arm needs an EXPLICIT `call` arm.** A catch-all costs a
  call ZERO, silently.
* `QecFile` gains `gadgets` — `Gadget` is already DEFINED in `File.lean` and never stored, which is
  *why* the emitter had nowhere to put them.
* `callProg` is NOT deleted. It stays the COST identity (pinned, capture control included); it stops
  being how a call is REPRESENTED.

**ACCEPTANCE: `10_DJ.qec` must contain gadget blocks, with `probe()` and `kickbackCX(ctl, tgt)`
recognisable. Zero gadget blocks is the current state and is the failure.**

---

## 3. THE FOUR THINGS BLOCKING THE MILESTONE, IN ORDER OF CHEAPNESS

| # | blocker | what it is | cost |
|---|---|---|---|
| 1 | **gadget ordering** | `lowerToFix` requires gadgets lowerable in DECLARATION order and reports failure as "the call graph is CYCLIC". `ex_Grover`'s graph is **acyclic** (`program → groverIterate → {groverOracle, groverDiffusion} → mcz → {andChain, andChainRev}`); `mcz` is merely declared *after* its callers. **Use a topological order.** Keeps genuine self-recursion refused by name. | small — takes 5 → 8 |
| 2 | **the renderer** | `10_DJ.qec` emits `for 0 <= i < n` with **no trailing colon and no indented body**; `alloc ?band[2,0,1)` (a placeholder for an unnameable `RegionE`); `Q[ancPatch0][0]` (a FREE identifier); and `extract rounds=3` / `decode rounds=3` with their `-> c[lo,hi)` ranges **dropped entirely**. Nothing round-trips. | medium |
| 3 | **the statement reader** | `File.lean` has the lexical layer, `AddrE`/`RangeE`, and the derived `if`/`call` — all green and pinned — but **no `parseStmt`/`parseBlock`/`parseQecFile`**. Workflow `wf_a26b428a-247` was building it; check its journal before restarting. | large |
| 4 | **libraries** | 4 of 14 have no `program` block. Decide: emit a gadget-only `.qec` (a library), or skip and say so. Do NOT let them report OK. | small |

⚠ `BlockFamily.count : Nat` — a code-block count is a NUMERAL in the declaration type, so the
`codes:` line is emitted at a chosen parameter point while the program stays parametric. Making it
symbolic means `count : IdxExpr`, which touches many consumers. Recorded, not hidden.

---

## 4. WHAT IS BUILT AND GREEN — reuse, do not redo

| fact | where |
|---|---|
| `QECProg` + **fifteen** proved cost columns, exact `sumOver`/`maxOver` loop arms | `QEC/Kernel/Resource.lean`, `Gadgets.lean`, `DecodeColumn.lean`, `Semantics/SpaceColumn.lean` |
| `ltI`/`leI`/`eqI` **ARE** `<`/`≤`/`=` — exhaustive over an 8×8 window, with the negative control that a bare difference is not a bracket (`for 0<=k<7-3` charges 4; `if 3<7` charges 1) | `QParamQEC/FilePins.lean` |
| `cost (if g: A) = g * cost A`, EXACT; with `else`, exactly one branch runs | `FilePins.lean` |
| a call costs its body with formals bound; **capture structurally impossible**, proved by reading the GROUNDED patch list back (`[[9,1]]` vs `[[1,1]]`) | `FilePins.lean` |
| `ofGPred_is_guard` — a translated guard is **≤ 1 at every environment** (matters: `iteProg` uses it as a LOOP BOUND) | `OfGExprPins.lean` |
| `GExpr → IdxExpr` with 77 `#guard`s and 11 negative controls; `div`/`mod`/`idx`/`testBit` all translate and **evaluate to the same `Nat`** | `OfGExpr.lean`, `OfGExprPins.lean` |
| `qec_resource_def` — the file's `resource` line IS the parse, both operands from the same bytes | `QParamSpecQEC/Spec.lean` §4 |

**The `.qec` language lives in `QParamQEC/` and `QParamSpecQEC/`, nowhere else** (owner's rule).
`IdxExpr`'s FILE is `QParamQEC/IdxExpr.lean`; its NAMESPACE is still `FormalRV.QEC.Parametric` —
see §5 for why that cannot move.

---

## 5. MEASUREMENTS THAT DECIDE DESIGN QUESTIONS — do not re-derive

* **122 of 880** Pauli-product measurements in the corpus are **MIXED-AXIS** (30 of 151 in DJ alone).
  `LFactor` carries `kind` PER FACTOR; `commonAxis` was a surface artifact. **Deleting it removes a
  check and makes the language simpler AND more expressive.** The old emitter wrote
  `# MIXED-AXIS, NOT EXPRESSIBLE` and then STRIPPED the comment on the way to disk.
* **8,473 of 8,512 GExpr nodes (99.54%)** already have an `IdxExpr` image. The blockers were **39**:
  `idx` 25, `div` 7, `mod` 7. All now translate.
* ⚠⚠ **THAT CENSUS MISSED `testBit`, AND `bit i of a` IS THE DEUTSCH–JOZSA ORACLE.** It scanned
  INDEX POSITIONS; `testBit` is a PREDICATE CONSTRUCTOR, neither an index nor an operand. I reported
  `div`/`mod` as "confined to one file" on the strength of it and was wrong. **A census is only as
  wide as its notion of "position."**
* **`tSynth`/`synthAnc`/`synthBits`/`synthEps` are defined NOWHERE** in the corpus — free array
  parameters, because a synthesizer's T-count depends on its error budget. **DATA, not a formula.**
  ⚠ `LowerRotN.rotAncN`'s `e−2` is the EXACT adaptive cascade only; it is not the closed form.
* **`condMerge` and `mergeBatch` are NOT derivable.** `condMerge`'s selector is a runtime syndrome
  bit and the derived `if` reads only parameters; and it costs 1 seam, not 2. `mergeBatch` is 1 seam
  / N products vs N seams / N products.
* **`request`/`release` are NOT `alloc`/`free`.** `Kern` has `live : List Region` (a stack) and
  `grant : Option Region` (**at most one**); `canRequest` demands `grant.isNone`; `canMerge` demands
  the corridor `touches` every patch; `KernOK.seam` demands an open seam have a grant. A patch must
  be DISJOINT from everything, a corridor must ADJOIN — opposite requirements on the same `RegionE`.
* ⚠⚠ **THE `IdxExpr` NAMESPACE CANNOT MOVE, AND THE FAILURE IS SILENT.** Dozens of files write
  `(lo hi : IdxExpr)` while opening only `FormalRV.QEC.Parametric`. With the name gone Lean does NOT
  error — `autoBound` makes it an IMPLICIT UNIVERSE VARIABLE and the failure surfaces far away as
  *"field projection operates on types of the form `C ...`"* (`RoutingContract.lean:145`). An
  `export` does not rescue it: it aliases the TYPE but not its CONSTRUCTORS (`SurgeryCorrect:227`).

---

## 6. THE ACCEPTANCE TESTS — concrete, and already half-checked

1. **`10_DJ.qec` contains gadget blocks.** 12 in the source, 0 today. §2.
2. **Every emitted `.qec` parses back**, i.e. `qec_def` binds it. Zero do today (§3.2).
3. **⭐ MeasAdder reproduces its flat predecessor at the old parameter point.**
   `30_MeasAdder.qppm`'s own spec says `magicT: (n-1)·14+7`. At `n = 2` that is **21**, and the
   deleted flat `30_MeasAdder.qec` counted exactly 21 (`#guard (costOf measAdderBody).magic == 21`,
   verified green this session). Three layers — the `.qppm` symbolic formula, the flat tree-walk,
   the parametric loop-law count — agreeing on one number, none transcribed from another. **This is
   the test that says the lowering is right.**
4. **A file must be seen to be REFUSED.** `FormalRV/QEC/Examples/19_wrong_resource_control.qec`
   declares `extracts: 5` against a loop that extracts `r` times. It must go RED.

---

## 7. ⚠ TRAPS PAID FOR THIS SESSION — DO NOT RE-PAY

* ⚠⚠⚠ **THE SHARED GIT INDEX BITES BOTH WAYS.** `git add` + `git commit` picked up 4 files another
  session had staged; later, MY staged deletions were swept into *their* commit `a0d17120`. Use
  `git add -N <paths>` then `git commit -F msg -- <paths>`. ⚠ That form **refuses pathspecs absent
  from the working tree**, so it cannot commit deletions — handle those separately.
* ⚠⚠ **A COUNT CANNOT SEE A MIS-BINDING.** My first capture control used `progMerges`, which returns
  1 whether or not formals are captured — it would have passed on a broken `callProg`. Replaced with
  a walk that reads the GROUNDED patch list back out, pinned at BOTH `[[9,1]]` and `[[1,1]]`.
* ⚠⚠ **`parseResource` HAD ZERO CALLERS.** `Pins.lean` hand-transcribed the numbers it was checking
  against, so perturbing a `.qec`'s `resource` line changed NOTHING. Fixed by `qec_resource_def`;
  the perturb→red→restore→green control is recorded at the foot of `Pins.lean`.
* ⚠ **AN ORPHANED `/-- … -/` IS A PARSE ERROR.** `#guard` is not a declaration — use `/-! … -/`.
  Hit **three times** this session.
* ⚠ **`open X in` scopes to ONE declaration.** A command elaborator after it loses `toExpr`,
  `mkConst`, `throwUnsupportedSyntax`. Use a file-level `open`, as `FromQec.lean` does.
* ⚠ **Another session regenerates `PPM/Examples/*.qppm` continuously** (two "regenerate" commits in
  one day; 10 of 12 dirty at once). Anything you lower is a snapshot. `git log -3` before blaming
  yourself.

---

## 8. THE STANDARD

> **The obligation must BE the parse. A checker never seen to refuse checks nothing.**

Two audits that cost minutes and caught real defects this session:

1. **Ask what your green gate COMPARES.** `specQECCostOK` compared a counted cost against a
   hand-typed list. `01`–`08` carry no `resource` block at all, so all eight satisfy it *vacuously*
   — which is why `09` was given one and why `resourceKeysPresent` must be quoted beside every
   result.
2. **Ask what "OK" means in your census.** Four libraries reported OK for a program that does not
   exist.

★ **And when the number that should stop you looks like a win, stop anyway.** 706 source lines → 123
compiled, and twelve gadgets → zero. I read both as compression. They were the same defect.
