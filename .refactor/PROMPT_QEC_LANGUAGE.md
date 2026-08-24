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

**The census, re-measured on every run of `ProbeLowerAll` — ✅ FIXED, it now partitions:**

```
5 lowered | 4 libraries | 0 VACUOUS | 5 refused | 0 unparsed  =  14 / 14
```

| lowers | nodes | | libraries — ALL their gadgets lower |
|---|---|---|---|
| `10_DJ` | 276 | | `01_primer` 12/12 · `cuccaro` 23/23 |
| `ex_DJ` | 276 | | `gidney` 15/15 · `modmult` 28/28 |
| `20_Grover` | 4580 | | |
| `30_MeasAdder` | 2818 | | |
| `ex_MeasAdder` | 2818 | | |

✅ The old census printed `OK nodes=1` for the four LIBRARIES — no `program` block, `.nop` lowers
to `.skip`. It now detects a library STRUCTURALLY (`prog matches .nop`, which is what
`QParamPPM/File.lean:404` leaves), reports `VACUOUS` as a FAILURE if a real program lowers to
`nodes ≤ 1`, lowers a library's GADGETS (its actual content), and asserts the partition ADDS UP.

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

### 2a. ✅ **DONE — `QECProg.call` SHIPPED (`845c14f9`).**

**Owner:** *"Don't inline call! This makes the proof non-parametricable!"*  Measured, one point:
`30_MeasAdder` 2818 → **1** node (the whole program is `gidneyAddMeasured(n, 3*n)`), `20_Grover`
4580 → 74, `modmult` 67760 → 2459.

★★ **THE `Column` OBSTACLE WAS SIDESTEPPED, NOT SOLVED THE HARD WAY.**  `.call` is how a call is
REPRESENTED; `callProg` is what it MEANS to a cost column and is kept; `File.lean` §15
`resolveIn`/`resolveEnv`/`resolveProg` is the one function between them.  **No cost column gained a
gadget-environment parameter and `ShorD25.Column` gained no field.**  Resolution needs no fuel — a
body resolves against gadgets declared BEFORE it, which is the reader's C8 argument reused.

⚠⚠ 13 columns charge an unresolved call 0, so `QECProg.hasCall`/`callNames` ship WITH the
constructor, `checkClaims` REFUSES an unresolved program, and the parse resolves before counting.
★ `Decode.ffScan` goes the other way (`| .call _ _ => none`): a SAFETY predicate must decline to
certify.  Control: `13_gadget_call.qec` ships claiming `merges: n` → ACCEPTED; perturbed to
`merges: 0` → REFUSED, which is exactly what a zero-cost call would have passed.  7/7.

### 2b. THE WORK LIST AS IT WAS ESTIMATED — kept for the parts still true

Workflow `wf_33afa8bf-8de` produced an exhaustive map; the four claims below were re-checked
against the tree by hand after the reader landed, and all four hold.

* ⚠⚠ **THERE ARE TWO INLINERS, NOT ONE.** `Lower.lean:690` is the known one. `File.lean:926` —
  `.ok (callProg ln g.gad.formals args g.gad.body, …)` — is the READER doing the same thing. Fix
  only the lowering and `renderFile ∘ parseQecFile` stops being idempotent: the printer emits
  `name(args)`, the reader splices the body straight back in.
* ✅ **`QecSource` ALREADY CARRIES `gadgets : List Gadget`** (`File.lean:1423`, populated from
  `S.gads.map GadgetR.gad`). `QecFile` is the PROJECTION and drops it — so step "`QecFile` gains
  `gadgets`" is one field plus one line in the projection, not new plumbing.
* ✅ **`QParamSpecQEC/` NEEDS ZERO WORK.** Both `Spec.lean` and `Pins.lean` contain **0**
  occurrences of `QECProg`; they run on the flat `QecBody := List QECStmt` rail. Likewise
  `FormalRV/System/` has no `QECProg` matcher — its `.forRange`s are `QecProgS`/`SysProg`.
* **32 functions match on `QECProg` and each needs an explicit `call` arm** — 10 in
  `Kernel/Resource.lean`, 12 elsewhere in `Kernel/`, 4 in `Semantics/`, 4 in `QParamQEC/`, 2 in
  `Kernel/Syntax.lean`. **5 theorems gain a case**: `Exec.exec_preserves`, `Bridge.exec_cycle`,
  `Syscall.exec_follows_scan`, `Residency.progLedger_wf`, `Residency.noAlloc_ledger_id`.
  ★ Give `.call` `nodes = 1` (like `.stmt`) — it has no sub-`QECProg`, so `Render`'s three
  `termination_by 2 * QECProg.nodes` measures stay fine.
* ⚠⚠ **`ShorD25.Column` IS THE HARD PART, AND IT IS A DESIGN QUESTION, NOT TYPING.** Its `val` is
  `(String → Nat) → QECProg → Nat` — **no gadget environment**. A `.call` node whose body is
  deliberately NOT in the node therefore cannot be costed by a `Column` at all. Either `val` gains
  a gadget env (touching every instance and `modExp_column`/the IQFT ladder), or `call_exact` is
  stated against a RESOLVER. Decide this before writing the constructor; adding the arm first and
  the law afterwards is how every instance ends up silently unconstrained.

---

## 3. THE FOUR THINGS BLOCKING THE MILESTONE, IN ORDER OF CHEAPNESS

⚠⚠⚠ **BLOCKER #1 AS WRITTEN BELOW WAS A MISDIAGNOSIS — IT IS STRUCK OUT. DO NOT WORK ON IT.**
`lowerToFix` ALREADY iterates `lowerPass` to a fixpoint, skipping gadgets that fail — that IS a
topological order. A topological rewrite would have taken 5 → **5**, not 5 → 8. The "CYCLIC"
message names the first gadget in DECLARATION order, which is usually a VICTIM, not a cause.
`scripts/ProbeGadgetBlockers.lean` asks each unreached gadget what it says against the FULL table
and partitions `blocked-on-call` from `ROOT`. The real roots:

| file | ROOT | kind |
|---|---|---|
| `ex_Grover` | `mcz` calls **`!rev!andChain`** — UNDECLARED | name resolution — reversal rides on the NAME and the QEC lowering never resolves the marker. ⚠ NOT just a prefix strip: a reversed QEC surgery program is a DIFFERENT program and `QECProg` has no reversal. |
| `40_Lookup`, `ex_Lookup` | `unaryQROMSegCoh` self-recursive | correct refusal |
| `60_GE2021` | the same `unaryQROMSegCoh` | correct refusal — **not** ordering |
| `70_Gidney2025` | **SEVEN** roots, all `PPMSymN.embed (@ shift(…))` | §L. Needs a `.qppm`-level rewrite of the offset into a formal. |

| # | blocker | what it is | cost |
|---|---|---|---|
| 1 | ~~gadget ordering~~ | **DOES NOT EXIST — see the table above.** | zero |
| 2 | **the renderer** | ✅ the block bug is FIXED (`findClose` matched `blk` against the wrong arm, so every `for`/`if` printed flat, colon-less, body at the caller's indent). ⚠ STILL OPEN: `alloc ?band[2,0,1)`, the free identifier `Q[ancPatch0][0]`, and `extract`/`decode` missing their addresses and `-> c[lo,hi)` ranges. **Those are not renderer bugs** — see §3b. | see §3b |
| 3 | ~~the statement reader~~ | ✅ **BUILT AND COMMITTED** (`2cb30ba7`). `parseQecFile`, 1182 lines: §12 leaf statements dispatch-ordered, §13 block reader returning its remainder, §9 obligations deferred to the witness points, §14b the `resource` obligation. | done |
| 4 | **libraries** | ✅ the census no longer lets them report OK. Still open: whether to EMIT a gadget-only `.qec`. | small |

### 3b. ⚠⚠ ROUND-TRIP IS BLOCKED ON `QECStmt`, NOT ON THE PRINTER — MEASURED

`scripts/ProbeQecRoundTrip.lean` runs parse → render → parse over the ten hand-written Examples:
**parsed 6/9 (+19 refused as designed), reparse 0, fixpoint 0.** Every reparse failure is a field
the NODE does not carry, and `Render.lean`'s own header (`:33-45`) lists all five:

| source | the node | not carried |
|---|---|---|
| `extract T[0][0] rounds=3 -> c[0,48)` | `.extract (rounds)` | the address AND the syndrome range |
| `decode rounds=3 c[0,48)` | `.decode (rounds)` | the syndrome range |
| `mergedSurface[[18,1,3]] T = merge … with anc[0,5)` | `.mergeOp (tgt)` | block name, `[[n,k,d]]`, ancilla range |
| `magic \|T> x1 -> anc[0,1)` | `.magic (kind) (count)` | the DESTINATION |
| `g(e₁,…,e_k)` | nested one-trip `forRange`s | the gadget's NAME |

⇒ **Acceptance #2 is unreachable without changing `QECStmt`.** `.extract` alone has **128**
consumer sites. Emitting the missing tokens from a term that holds only `3` would manufacture an
address and a bit range — the plausible-number defect class, inside an artifact meant to be
audited. `Render.lean` refuses to, deliberately. Do not "fix the renderer" here.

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
4. **A file must be seen to be REFUSED.** ✅ **CLOSED — AND IT HAD NEVER ACTUALLY FIRED.**
   `19_wrong_resource_control.qec` declares `extracts: 5` against a loop that extracts `r` times.
   It WAS going red — for writing `decodes: r`, which `parseClaims` could not read, because a
   `resource` value had to be a NUMERAL. **A control refused for the wrong reason is
   indistinguishable from one that works.** Three things had to change:
   `claims : List (String × IdxExpr)`; `File.lean` §14b `checkClaims` (the claim is COUNTED off the
   program at every witness point, both operands from the same bytes, an unknown key REFUSED);
   and **`progExtracts`, which did not exist** — `merges`/`decodes`/`allocs`/`magic` all had
   columns, and `extracts`, the one number this file is built around, was the one nothing counted.
   `scripts/ProbeResourceControl.lean` pins it BOTH ways, 5/5: 19 refused *and the message names
   `extracts`*; 19 with `extracts: r` **ACCEPTED**; 11 green; 11 with `extracts: 999` RED.

5. ⚠⚠ **BIND `10`–`19`.** `qec_def` covers `01`–`08` (`ExampleCorpus.lean`) and `09`
   (`FromQecPins`, `QParamSpecQEC/Pins`). **The ten parametric Examples are bound by NOTHING** —
   they were never parsed by anything until `File.parseQecFile` existed, and they still are not.
   ★ Two readers are live: `Parser.parseProgram` (what `qec_def` calls → flat `QecBody`) and
   `File.parseQecFile` (→ a real `QECProg`). `QParamSpecQEC/{Spec,Pins}.lean` contain **ZERO**
   `QECProg` references, which is why a `call` constructor needs no work there.
   Still refused, and each needs a decision rather than a patch: `15_if_guard` (header `c: 96`,
   body reaches 48 — an `if/else` writes both branches but the extent check takes the max),
   `17_ppmrot`, `18_multi_code_ldpc` (`c[0,150)` vs 3 rounds × 44 checks = 132; the check is `!=`,
   and equality is arguably right, since a record slot is sized to what is written).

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
