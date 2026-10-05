# EXERCISE CONSOLIDATION PLAN — 2026-08-17

**Scope.** Close the five Exercises, and make the five programs actually *use* the language design
(`g[w]` widths, `@map` placement, `c:k` classical widths) instead of merely having the elaborator
support them. Everything below was measured on this tree today; where a shipped document disagrees,
the measurement is cited and the document is named as stale.

---

## PART 0 — WHAT IS TRUE TODAY (measured, not inherited)

### 0.1 The build is GREEN, and it is a REAL build

    lake build Exercise    →  EXIT 0,  "Build completed successfully (3695 jobs)"
                              1370 `✓ verifier ACCEPTS`,  0 `error:`,  0 `declaration uses 'sorry'`,
                              0 verifier REJECTs.        wall clock ≈ 14 min (not a replay)

`FormalRV/QParamSpec/SPECS.md` §D and D12 say the opposite — *"all six `FormalRV.QParamSpec.*` modules are EXIT 1
today"*, blamed on `CostSym.lean` / `FormalRV/QParam/Elab.lean`. **That is stale.** The frozen-tree
breakage it describes is fixed. §D must be re-taken before anyone plans around it.

All 16 occurrences of the token `sorry` under `FormalRV/QParamSpec/` are in prose. There are no real ones.

Size: **1900 theorems · 1235 `#verify_clean` · 300 `#guard` · 42k lines.**

### 0.2 ⚠⚠⚠ BLOCKER — THE ENTIRE SUITE HAS NEVER BEEN COMMITTED, ON ANY REF

Verified three independent ways:

    git ls-tree -r HEAD --name-only -- Exercise FormalRV.QParamSpec.lean   →  0 files
    git log --all --oneline        -- Exercise FormalRV.QParamSpec.lean    →  EMPTY (all local + origin/*)
    git rev-parse --abbrev-ref @{u}                             →  no upstream configured

* **63 paths are staged-only** (`git diff --cached`) — present in the index, in no commit.
* **2 paths are fully untracked**: `FormalRV/QParamSpec/Core/Ledger.lean`, `FormalRV/QParamSpec/MeasAdderAncilla.lean`.
* `FormalRV.QParamSpec.lean` in the **index does not import either of them**; the worktree copy imports both
  (`:69`, `:138`). So even `git commit` as things stand produces a tree that does not build.
* `MeasAdderAncilla.lean` is where `measAdderSpecProved : GadgetSpec` lives — **the "MeasAdder is
  10 of 10" headline is carried entirely by an untracked file.**
* `Ledger.lean` is imported by five spec columns (`Grover`, `GroverAncilla`, `LookupStructure`,
  `MeasAdderResource`, `ShorStructure`).
* At `HEAD`: `lakefile.toml` has `defaultTargets = ["FormalRV"]` (no `Exercise`);
  `.github/workflows/lean_action_ci.yml` has no Exercise step; `scripts/check_qprog_sole_source.py`
  does not exist. All three exist only in the worktree.

⇒ **Every green signal in this suite is a statement about one working directory that no reviewer,
no CI run and no other machine can reconstruct.** This is the third instance of the documented
untracked-artifact class in this repo (cf. commit `b942a102`). Nothing else on this plan matters
until it is fixed.

### 0.3 Where the five Exercises actually stand

Read off the **record**, not the prose: an exercise is closed when `GadgetSpec` is an inhabited
term with no remaining hypotheses.

| # | Exercise | Assembler / record | Open hypotheses | At |
|---|---|---|---|---|
| 1 | **Deutsch–Jozsa** | `djSpecProved : GadgetSpec` — **INHABITED, hypothesis-free** | **0 — CLOSED** | `Spec/DJ.lean:3378` |
| 2 | **Grover** | `groverSpec_modulo_R_symbolic (hRsym)` | **1** — `grover_R_count_symbolic` | `Spec/GroverSClose.lean:255` |
| 3 | **MeasAdder** | `measAdderSpecProved : GadgetSpec` — **INHABITED, hypothesis-free** | **0 — CLOSED** ⚠ untracked file | `Spec/MeasAdderAncilla.lean:467` |
| 4 | **Lookup** | `lookupSpec_fourSlotsFilled d tbl hS hR hRdepth` | **3** — `S_holds` ∀, `R_holds`, `R_depth_holds` | `Spec/LookupStructure.lean:727` |
| 5 | **Shor** | `shorSpec_structuralSlotsFilled hBridge hA hR hRd hN` | **5**, one **provably FALSE** | `Spec/ShorStructure.lean:1044` |

`FormalRV/QParamSpec/SPECS.md` §A is stale in the **pessimistic** direction on three rows: it lists Grover's
`S` as *"the suite's last open line"* (discharged — `grover_S_holds`, `GroverSClose.lean:244`),
MeasAdder as 8/10 (now 10/10), and Lookup's `S` as `⚠REFUTED` (repaired by the
`unaryQROM → unaryQROMCoh` repoint; `lookup_S_holds_at_demo` is proved at the demo point).

**Cross-cutting defect, all five:** `GadgetSpec` (`Spec/Norm.lean:721`) has **no `R_space` field**,
while the norm's `R` format is `count | depth | space`. DJ, Grover, Lookup and Shor carry the space
line in prose only; MeasAdder smuggles it into the `R_depth` slot as a named conjunct
(`MeasAdder.lean:957`). Per `SPEC_NORM.md` a missing line is a defect, and this one is in the
**record**, so it propagates to every lane.

**Cross-cutting vacuity, all five:** `GadgetSpec.loopsLive` cannot fire. Its subject is
`elabAt … prog`, elaboration unrolls every `forRange`, so `loopsRun` hits its `_ => true`
catch-all. DJ and Shor patch around it with an extra source-level field; Lookup deliberately does
not (adding one would guard nothing); MeasAdder has no analogue. The non-vacuous reading is on the
loops-symbolic `pevalAt` object, where `loopsRun` is *false* at `n = 2`.

### 0.4 What each open line needs

| line | needs | difficulty |
|---|---|---|
| `grover_R_count_symbolic` | widen `costSymN` **and** `costN?` **and** `Layering.opSupports` **and** `revCostOk` to `.inv`, in lockstep. Widening one side alone makes `costSymN_sound` **FALSE**, not unproved. 7 statements move; `revCostOk` lives in `ExF_CallInvPrim.lean`. A compile-measured trial shows the paired widening keeps soundness and yields `groverCost n k s` at all 1280 points of a `2≤n≤6, k≤3, s<64` sweep. | frozen-layer change, owner's call |
| `lookup_S_holds` ∀ | `Circ.instantiate` cannot unroll `unaryQROMSegCoh` at symbolic `d`. The ∀-everything channel theorem **already exists** as `GE2021/QROM/CoherentReader.qromXCoh_channel_parametric`; the missing piece is a bridge from `elabAt`'s output to that recursion. The syntactic half of the same induction exists (`LookupStructure.lean:282 segCall_OKb`). | hard, but the target is named |
| `lookup_R_holds` | ⚠ **RE-RATED 2026-08-17 — "moderate" WAS WRONG.** It is TWO independent inductions. **(i)** At a CONCRETE `d` the `some ce` half computes (probed: `isSome = true` at `d = 2`), but `lookupRcount d tbl ce` is ∀ `W` SYMBOLIC, and the four shipped `#guard`s only check concrete `W` (1, 3, 5, 3). The missing lemma is the leaf: `CostExpr.sum` over `j ∈ [0,W)` of `[bit (W−1−j) of x]` = `wordPop W x`, i.e. a REINDEXING `j ↦ W−1−j` over `List.range W` under a `foldl`. **(ii)** At SYMBOLIC `d` the term is **STUCK** — probed both ways, `rfl` proves neither `isSome = true` nor `= false`, because `pevalAt`'s fuel is `6·d + 10` and cannot reduce on a variable. So `lookup_R_count_at_every_d` needs an INDUCTION OVER THE ELABORATOR'S FUEL RECURSION, not evaluation. | **hard × 2** |
| `lookup_R_depth_holds` | `Layering.opSupports` has no symbolic form; the line goes through `elabAt`, which `Norm.lean:38` forbids the `R` column. Candidate repair (repoint at `pevalAt`) is unverified. | hard |
| `shor_R_holds` | **FALSE**, not open: `xCtrlCost 3 = none` and the modexp cell is `ctrl j (embed m (call modMulMCP …))` over a `CCX`-full body. The program route is closed off — `ShorSlots.lean:229` proves the cell is the frozen `shorProgram`'s own, character for character. Repair = widen `xCtrlCost`'s **domain** in the frozen layer (needs an H-under-control arm, an Rz-under-≥2-controls arm, and a chosen CCX decomposition first). Flips ≥9 statements. | blocked in the frozen tree |
| `ShorRailBridge` | the sole antecedent of `shor_S_holds`. Says the canonical path's Born read-off dominates `denoteProbU`'s success probability. `denoteProbU` bypasses `toBaseCom` entirely — **it is a second rail**, connected by no theorem. Everything else §I V0 needs is already discharged from `W` inside `shor_S_holds_of_railBridge`. | hard |
| `shor_A_holds` (A1) | the arithmetic workspace `[m+bits, m+4·bits+3)` returns to `|0⟩`. The census pins the **outer extent**, not the `m + bits` boundary A1 cuts at. Weakest-evidenced line in the suite. | moderate |

---

## PART 1 — THE SYNTAX GAP (this is the owner's point, and it is worse than "not used yet")

### 1.1 There are **TWO** surfaces, and the programs are written in the wrong one

```
  TODAY
  ─────
  Exercise/programs/*.qprog ──Parser.lean──▶ Circ            ← LEGACY 18-constructor concrete syntax
  hand-written Lean AST     ──Core/Elab────▶ Circ            ← THE DESIGN.  No reader exists.
```

`FormalRV/QParamSpec/Parser.lean` builds `Circ` directly and contains **zero** references to `SCirc`,
`SGadgetDef` or `MapDef`. Its grammar is the inverse of the legacy `Circ` pretty-printer:

| `.qprog` accepts | emits | LANGUAGE.md says |
|---|---|---|
| `at offset e:` (`:177`) | `Circ.embed` | **DELETED** — subsumed by the wire map |
| `for i in 0 ..< n do` (`:203`) | `Circ.forRange` | `..<` **DELETED**; both bounds explicit |
| `forH k in …` (`:193`) | `Circ.forRangeH` | **DELETED** (proved same unitary *and* same cost) |
| `for v = hi-1 down to 0 do` (`:213`) | `Circ.forRangeDown` | derived, not a constructor |
| `if c[q]:` (`:172`) | `Circ.cif` | must be spelled `when s[k]:` — "6 and 7 must not share a keyword" |
| `measure(q) → c[i]` (`:221`) | `Circ.measure q i` | `measure q -> s[k]`, checked against `c:` |
| `name(args)` (`:247`) | `Circ.call nm args **MapExpr.idM**` | `g[w] @ m` |
| `prims` header (`:246`) | `Circ.prim` | **DELETED** — canonical lowering refuses it |

And the `.qprog` files **are** the programs — `FormalRV/QParamSpec/Programs.lean` declares all five with
`qprog_def`, and `scripts/check_qprog_sole_source.py` (a CI step) refuses a hand-written Lean term
creeping back in. ⇒ **the sole source of every program in the suite is written in the language the
design document deleted.**

### 1.2 Feature-by-feature: what the elaborator actually implements

| # | LANGUAGE.md feature | status | evidence |
|---|---|---|---|
| 1 | nine core constructors | ✅ **exactly 9** | `SCirc`, `Syntax.lean:309-338` |
| 2 | declared gadget width `g[w]` | ⚠ **PARTIAL** | `SGadgetDef.width` (`:577`) is used for the `injective`/`fits` obligations and as `ctx.width` — but `SCirc.callG` carries **no width at the call site**, so "width mismatch = parse error" (LANGUAGE.md:242, :398) is **unimplemented**. Only *parameter* arity is checked (`ElabErr.gadgetArity`). The wire-arity check `WF.callArityRefusals` (`WF.lean:800`) exists and `elabProgram` **never calls it**. |
| 3 | declared classical width `c:k` | ✅ implemented, ⚠ **opt-in and holed** | `Ctx.slotErr` (`Elab.lean:256`) fires at `.measure` and `.when_`; nine compiled `rfl` theorems in `Programs3.lean §12b/§12c`. **BUT** `Ctx.top` defaults `cw := none`, and `slotErr` at `none` **admits every slot** — only 4 of 75 `elabCirc` sites pass `some`. And a **symbolic** `cwidth` is never checked (`litWidth` → `none` → admit); `cwidthViolations` has the identical hole (`Syntax.lean:652`). |
| 4 | named wire maps `map f(a)(i) = …` | ⚠ AST only | `MapDef`/`SMapEnv`/`resolveMap` exist; `progMaps` = id/shift/pair/interleave. **No concrete syntax reads them.** `stride` is not registered. |
| 5 | call-site `@ m` placement | ✅ implemented | map stack `Ctx.maps`, folded at every leaf by `Ctx.wireOf`; composed onto held calls. Pinned by `Smoke.elab_hold_under_shift_is_placed` + two negative controls. |
| 6 | `@ (a ..< b)` sugar | ❌ **ABSENT** | `SMap` has exactly `named` / `inline`; nothing computes `w = b - a`. |
| 7 | `when` vs `if` separated | ✅ | distinct constructors, distinct printing, compile-time half genuinely *resolved* (`SPred.decide?` + soundness). |
| 8 | explicit `for lo <= i < hi` | ✅ | `SCirc.for_` → `Circ.forRange v lo hi` verbatim; `forLt` is derived sugar. |
| 9 | derived CX/CCX/CZ/mz/mzRecord/unless/forDown/inv | ✅ | `Syntax.lean:376-430` |
| 10 | injectivity / range **obligations** | ✅ emitted, ⚠ **one soundness hole** | `Obligation` + `Obligation.holds` + `CheckReport`. **`injectiveDischarge`/`fitsDischarge` claim in their own docstrings that both branches are proved sound in §7. Only the `.gen` branch is** (`injectiveDischarge_gen_sound`, `fitsDischarge_gen_sound`). **The `.table` branch has no soundness theorem and is LIVE** — `Smoke.swap_no_residual` removes an obligation on its strength. |

### 1.3 The placement field is exercised only at its identity

Census: **615 `idM` mentions, 22 non-identity `MapExpr` constructions**, and *not one of them is in
a shipped program* — the 22 are all in `Spec/Placement.lean` and `Core/Smoke.lean`, i.e. in the
files written to demonstrate the feature. `FormalRV/QParamSpec/Placement.lean:12-17` states this itself:

> **AND THE FIVE EXERCISE PROGRAMS NEVER USE IT.** … *a mandatory field exercised only at its
> identity is a field whose defects cannot surface, and the suite that is supposed to justify the
> language design was not testing the design.*

The five programs place gadgets by **passing wire indices as parameters** (`andChain n anc` — `anc`
*is* the placement). That is why `Spec/GroverIterate.lean` + `Spec/GroverMcz.lean` thread **68**
hand-rolled `hsep`/`hdim`/`hfit`/`hanc` side conditions between them: placement smuggled through a
parameter has to be re-proved collision-free at every lemma.

### 1.4 ⚠ What `@map` can and cannot buy — three compiled results, read them before budgeting

1. **The ceiling is 19 of 68, not 62 of 68** (`Core/DeclaredLayout.lean`). Split: 19
   placement-shaped (`hsep`, `hanc`) are dischargeable; 49 fit-shaped (`hdim`, `hfit`) are **not** —
   a fit condition relates the gadget to the *machine*, and 35 of them are `base + n ≤ dim` on
   `bandMat dim base n`, a matrix well-formedness condition mentioning no gadget at all.
   ⚠ **And the 19 is a prospective budget, never realized**: neither `DeclaredLayout.lean` nor
   `PlacementLimit.lean` is imported by any spec file, `GroverMcz`/`GroverIterate` still carry all
   68, `hanc_of_W` is literally `theorem hanc_of_W (n) (hn : 2 ≤ n) : 2 ≤ n := hn` (a tautology
   carrying ~3 of the 19), and the declared layout it analyses (`anc := n`) is **not** the layout
   the ported `andChainG` uses (which keeps `anc` as a parameter, `width := anc + (n-2)`).

2. **PORTS-EXACTLY cannot survive the port** (`Core/PlacementLimit.lean` §3). Under band-relative
   ancillas `andChain`'s second control is `anc + (j-1)`; the shipped circuit writes `(anc + j) - 1`
   (`Oracles.lean:56`). Over ℕ these are **different functions** — at `j = 0`, `anc` vs `anc-1` —
   and they agree only on the loop's actual range `j ≥ 1`. No sound normaliser may identify them
   (`normE` deliberately has no `a-b+b = a` rule; that law is false in ℕ). ⇒ the equality has to be
   re-derived **semantically**, on the loop range, and every acceptance theorem in
   `Core/Programs2,3` reproved as a semantic statement rather than `rfl`.

3. **The transport theorem exists for TRANSLATIONS ONLY** (`Spec/Placement.lean:107`,
   `shift_placed_lowers_at_shifted_offset`, resting on `EmbedIsAMap.place_toBaseCom`). For a
   `pair` / `table` / permutation map there is **no `toBaseCom` theorem** — and those are exactly
   the maps the placement field was introduced for. Also unproved: `place` commuting with `elabAt`,
   i.e. that a placed **call** (not a placed **body**) composes with a gadget contract.

**Net.** The design's payoff is real but it is *not* free and it is *not* the 62 the brief promised.
The honest shape is: declarations first (free), placement second (paid, piloted, measured).

---

## PART 2 — THE PLAN

Nine phases. Phases run in order; within a phase items are independent. Every phase ends in a
buildable tree and names its own acceptance test.

---

### ★ PHASE 0 — MAKE THE SUITE EXIST (blocking; nothing else counts until this lands)

| # | action | acceptance |
|---|---|---|
| 0.1 | `git add FormalRV/QParamSpec/Core/Ledger.lean FormalRV/QParamSpec/MeasAdderAncilla.lean FormalRV.QParamSpec.lean lakefile.toml .github/workflows/lean_action_ci.yml scripts/check_qprog_sole_source.py` | `git status --porcelain -- Exercise` is empty |
| 0.2 | commit **all 65 paths in one commit** | `git ls-tree -r HEAD -- Exercise \| wc -l` = 65 |
| 0.3 | verify the committed tree builds **from a clean worktree**, not from this directory | `git worktree add /tmp/x HEAD && cd /tmp/x && lake build Exercise` → EXIT 0 |
| 0.4 | push; set upstream | `git rev-parse --abbrev-ref @{u}` resolves |

⚠ 0.3 is the step that would have caught this class the previous two times. A build in the authoring
directory cannot distinguish "committed" from "present on disk".

**Effort: ~1 hour. Risk of skipping: total — 42k lines and 1900 theorems are one `rm -rf` from gone.**

---

### PHASE 1 — CI GATES THE SUITE (do not build on an ungated base)

| # | action | why |
|---|---|---|
| 1.1 | add `lake build Exercise` to `lean_action_ci.yml` | today CI builds only `FormalRV`; the two Exercise steps that exist (`ParserCheck`, `ProgramsQ`) do not import `Spec/` |
| 1.2 | add a step that **fails on a `#verify_clean` REJECT** | 1235 `#verify_clean` are currently checked only as a side effect of `lake build`, which does not re-emit cached messages on a replay |
| 1.3 | extend `scripts/checks/check_semantics_rails.py`'s `SCAN_DIRS` (`:65`) from `["FormalRV"]` to include `Exercise` | the one-semantics guard has never scanned the directory that defines a whole new elaboration column |
| 1.4 | add a `sorry`/`decide`/`native_decide`-in-theorem lint over `FormalRV/QParamSpec/` | there is **one live violation**: `Spec/Lookup.lean:1159` uses `decide` inside `lookupProg_is_lookupProgOLD_with_the_coherent_release`, while the suite's own ban is written out at `MeasAdderResource.lean:595` and asserted satisfied in 12 docstrings |
| 1.5 | fix 1.4's finding | replace with `Circ`-level `rfl` on a closed `Bool`, the pattern `Placement.lean:91` already uses |

**Acceptance:** a deliberately broken `FormalRV/QParamSpec/DJ.lean` turns CI red. Test it — a gate never
observed failing is not a gate.

**Effort: ~half a day.**

---

### PHASE 2 — ★★★ ONE SURFACE: retarget the parser at `SCirc`, and rename `.qprog → .prog`

This is the structural item. Today the suite has two concrete languages and a rule
(`one-canonical-proof-path-no-second-rail`) that forbids exactly that.

```
  TARGET
  ──────
  Exercise/programs/*.prog
        │  FormalRV/QParamSpec/Parser.lean          (retargeted)
        ▼
  SCirc + SGadgetEnv + SMapEnv
        │  FormalRV/QParamSpec/Core/Elab.lean       (unchanged — widths, cwidths, maps, obligations)
        ▼
  Circ  ──toBaseCom──▶ BaseCom ──c_eval──▶ density semantics
                      └──costSym / opSupports──▶ resource
```

| # | deliverable | note |
|---|---|---|
| 2.1 | `FormalRV/QParamSpec/Parser.lean` → `Except String (SGadgetEnv × SMapEnv × SCirc × Option GExpr)` | the `Option GExpr` is the top-level `c:` declaration |
| 2.2 | grammar for the **declaration** forms: `gadget g[q: W, c: K](p₁,…):` and `map f(a)(i) = e` | `SGadgetDef.width`/`.cwidth` and `MapDef` already exist; this is a reader, not a design change |
| 2.3 | grammar for the **call** form `g[w] @ m` and the sugar `@ (a ..< b)` | item 6 of §1.2 — currently absent from the AST too, so `SMap` gains a width or `callG` gains one |
| 2.4 | `when s[k]:` / `measure q -> s[k]` / `for lo <= i < hi:` / `for lo < i < hi:` | replaces `if c[q]:` / `measure(q) → c[i]` / `..<` |
| 2.5 | **delete** the legacy productions: `at offset`, `forH`, `for v = hi-1 down to 0`, `prims` | each is a deleted construct per LANGUAGE.md §2 |
| 2.6 | `qprog_def` (`FromQProg.lean`) reflects the parse and applies `elabCirc` | the constant becomes `elabCirc genv menv width prog cw`, i.e. the file still **is** the program |
| 2.7 | rename `Exercise/programs/*.qprog` → `*.prog`; update `Emit.lean`, `ParserCheck.lean`, `ProgramsQ.lean`, `check_qprog_sole_source.py`, CI | owner asked for `.prog`; cosmetic but do it in the same commit as 2.1 so nothing is half-renamed |
| 2.8 | round-trip: `SCirc.prettyAt (parse t) = t` per file | `Syntax.lean:544` already has the printer; `ParserCheck.lean` already has the harness shape |
| 2.9 | move the `.prog` files into `lakefile.lean` as `inputFile` targets | ⚠ **this is the permanent fix for the staleness trap**. Measured and recorded at `ParserCheck.lean`: `include_str` does **not** register a build dependency — editing `DJ.qprog` leaves `lake build` green. CI currently works around it with `lake env lean`. TOML cannot express it; the lakefile must become `.lean`. |

**★ THE ACCEPTANCE TEST, AND IT IS ALREADY WRITTEN.** `Programs3.lean §12c` proves
`dj_is_the_frozen_circuit_declared` and `grover_is_the_frozen_circuit_declared` — the elaborate is
**identical with and without the `c:` declaration**. Phase 2 must extend that to all five:

    theorem <p>_prog_file_is_the_program :
      elabCirc <genv> <menv> <width> (parse "programs/<P>.prog") = .ok FormalRV.QParamSpec.Programs.<p>  := rfl

⇒ **Phase 2 changes no circuit and therefore invalidates no spec proof.** That is the whole reason
it comes before Phase 4.

⚠ Two `#rfl` risks to check early, both already documented: `refF`/`refC`/`desugarD`
(`Programs2.lean:161`, `Programs3.lean:116/143`) are a **third gadget-expansion rail** with no
soundness theorem, referenced only in those two files; and `desugarD`'s `CX → ctrl (X)` rewrite is
**not free on the canonical rail** — `toBaseCom` gives `CX a b` a dedicated `Com.embedU (CNOT a b)`
arm while `ctrl a (X b)` goes through the general `.ctrl` arm, and nothing identifies them. If the
five acceptance theorems above land as raw `rfl` against `FormalRV.QParamSpec.Programs.<p>` (not against
`refF …`), both risks disappear. **Aim for that; if a program will not close without `refF`, that
is a finding, not a detail.**

**Effort: 3–5 days. Zero spec re-proof.**

---

### PHASE 3 — CLOSE THE ELABORATOR'S OWN HOLES (cheap, and two of them are soundness)

These are prerequisites for trusting anything Phase 5 concludes.

| # | hole | fix | severity |
|---|---|---|---|
| 3.1 | `.table` branch of `injectiveDischarge` / `fitsDischarge` is **unproved** while both docstrings claim it is proved in §7, and it is **live** (`Smoke.swap_no_residual` drops an obligation on its strength) | prove `injectiveDischarge_table_sound` / `fitsDischarge_table_sound`, or make the branch return `none` until proved | **blocker** |
| 3.2 | symbolic `cwidth` is never checked — `litWidth e = none` ⇒ `slotErr` admits every slot; `cwidthViolations` has the same hole | emit a residual `Obligation` instead of admitting | major |
| 3.3 | top-level classical declaration is **off by default** (`Ctx.top` `cw := none`; 4 of 75 `elabCirc` sites pass `some`) | make `cw` mandatory at `elabProgram`, `none` an explicit `Option` the caller must write | major |
| 3.4 | "call arity — width mismatch = parse error" is unimplemented; `WF.callArityRefusals` exists but is never called from `elabProgram` | give `callG` a width and wire `callArityRefusals` into `elabProgram` | major |
| 3.5 | `Core/WireCensus.lean` is 43 `#guard`s / **0 theorems**, and its traversals are `partial def` (no equation lemmas, un-reasonable-about in the kernel) — yet `FormalRV.QParamSpec.lean:55-61` cites it as the licence for the whole `Disjoint` procedure | either make the walk structural (`Core/Ledger.lean` already derives one traversal from a unit + binary compose — reuse it) or demote the citation | major |

**Effort: 3–4 days. 3.1 first — it is the only one that can make a *discharged* obligation wrong.**

---

### PHASE 4 — REWRITE THE FIVE `.prog` FILES IN THE DECLARED SURFACE (the free half)

Everything here is **circuit-identical**, proved by the Phase-2 acceptance theorem. This is what the
owner asked for, and it costs no spec re-proof.

Per file: add `[q: W, c: K]` to every gadget; replace `if c[q]:` by `when s[k]:`; replace `..<` by
explicit bounds; replace `forH` and `for v = hi-1 down to 0` by their derived forms; delete
`at offset` in favour of `@ shift(e)` **where the callee is inlined** (`Programs3 §4c` already shows
`embed` *is* the wire map in that case).

    # BEFORE — Exercise/programs/Grover.qprog
    gadget andChain(n, anc):
      CCX(0, 1, anc)
      for j in 1 ..< n-2 do
        CCX(j+1, anc+j-1, anc+j)

    # AFTER — Exercise/programs/GroverLegacy.prog          (same circuit; the width is now declared)
    gadget andChain[q: anc + n - 2](n, anc):
      CCX(0, 1, anc)
      for 1 <= j < n-2:
        CCX(j+1, anc+j-1, anc+j)

Note what is *not* changed: `anc` stays a parameter and the arithmetic stays `anc+j-1`. Moving the
ancillas inside the width is Phase 6, and it is not free.

⚠ **`measAdder`'s eleven gadgets live in the FROZEN `FormalRV/Shor/Program/GidneyPrograms.lean`**,
shared with the Shor / GE2021 / Gidney columns. `MeasAdderLegacy.prog` inlines them and `ProgramsQ.qprog_env`
checks each block against the canonical entry. Keep that gate: the `.prog` file may gain
declarations, but its **bodies** must still match the frozen library, or the exercise stops being
about the shipped adder.

**Acceptance:** all five Phase-2 `rfl` theorems still close; `lake build Exercise` still 3695 jobs
green; `#verify_clean` count unchanged.

**Effort: 2–3 days.**

---

### PHASE 5 — REPAIR THE NORM (`Spec/Norm.lean`), then re-close the five records

The record has two structural defects that no lane can fix from inside its own column.

| # | repair | consequence |
|---|---|---|
| 5.1 | **add an `R_space` field** to `GadgetSpec` (plus `R_space_holds`) | the norm's `count \| depth \| space` becomes visible in the *type*. MeasAdder's smuggled conjunct (`MeasAdder.lean:957`) unpacks into its own slot; the other four gain a real obligation where they had prose. The split is free: `Circ.qubitWires` / `qubitFootprint` and `Circ.measSlots` already exist and already answer it. |
| 5.2 | **fix `loopsLive`** — restate it on the loops-symbolic `pevalAt` object rather than `elabAt` | the field starts firing. It is currently `true` for free on every program at every env, including the zero-trip points it exists to exclude. `MeasAdder.lean:1127` already `#guard`s that the honest reading is FALSE at `n = 2`, which is the calibration. |
| 5.3 | re-close all five records against the repaired norm | DJ and MeasAdder are the ones that must not regress — they are the two inhabited terms |

⚠ 5.1 and 5.2 **will redden the tree**. That is the point: a field that cannot fire is a field that
certifies nothing, and the suite currently has one of each.

**Effort: 1 week, most of it re-closing DJ and MeasAdder.**

---

### PHASE 6 — `@map` PLACEMENT — ⚠⚠ **ADJUDICATED 2026-08-17: BLOCKED IN THE FROZEN TREE**

**Enforcement LANDED** (`4eb35d83`): a gadget call without `@` is a parse error, `id`/`shift` are
ordinary declared maps and not primitives, and the ledger is pinned. **Migration is BLOCKED**, and
each of the three placement shapes is blocked by a different, named thing. This is not a cost
estimate — it is what the source says.

| shape | example | status |
|---|---|---|
| `shift` at a NONZERO offset | Shor's `@ shift(m):` modexp block | ✅ **the only shape that works AND is proved** (`EmbedMap.place_toBaseCom` at `MapTranslatesBy`; `Spec/Placement.lean:107`). Already used at both sites where it applies. |
| `shift` at offset ZERO | `nparH(m) @ shift(0)` | ⚪ **moves no number.** `normE` folds `0 + #i` to `#i`, which *is* `MapExpr.idM` — a placement at offset 0 is the identity, correctly. |
| `table` / permutation | `swapW() @ pair(i, n-1-i)` | ❌ **no transport theorem, and it is not a generalisation.** `MapTranslatesBy` (`EmbedIsAMap.lean:185`) is *translation by `d : VarEnv → Nat`*, and `translates_gen` (:201) **proves a `table` can never satisfy it** — it refuses a non-closed wire at `q := var "z"`. `place_toBaseCom`'s conclusion is `c.toBaseCom … off = b.toBaseCom … (off + d env)`, which has no analogue for a permutation: you would need a **wire-renaming operation on `BaseCom`**, which does not exist. |
| two-band (inputs + ancillas) | `andChain[q: 2n-2](n) @ ???` | ❌ **not expressible.** The map needs `i ↦ if i < n then i else anc + (i-n)`, and `GExpr` has no conditional. `Core/PlacementLimit.lean` §1 compiles the refutation of the arithmetic encoding: `band_does_not_fold_at_a_loop_index` — the indicator survives at every symbolic index. Needs a **piecewise `MapExpr` constructor**, a change to frozen `GateLang.lean`. |

⇒ **The Grover pilot (the 68 side conditions) is refuted, not merely expensive.** Its gadget is the
two-band case. Two frozen-tree items unblock the two ❌ rows, and they are the honest Phase 6:

  **6a.** a piecewise constructor for `MapExpr` + its `apply`/`comp`/`place` arms (`GateLang.lean`).
  **6b.** wire renaming on `BaseCom` + `place_toBaseCom` generalised from `MapTranslatesBy` to an
          arbitrary injective wire function (`EmbedIsAMap.lean`).

Both are ADDITIVE (new constructors/theorems, no existing term changes), so neither breaks a proof
on the way in. Only after both does migrating a program body become a decision about cost rather
than about possibility.

⚠ **AND DO NOT MIGRATE SHOR'S MODEXP CELL TO A CALL PLACEMENT TO MOVE THE LEDGER.**
`Circ.embed m (call "modMulMCP" … idM)` ⟶ `call "modMulMCP" … (shift m)` is provable
(`place_shift_is_wireShift`) and would take Shor's legacy `embed` count to 0 — but `ShorSlots.lean`
proves that cell is the frozen `shorProgram`'s own **character for character**, and that is the
paper-faithfulness evidence `never-prove-a-paper-unfaithful-program` rests on. Not worth two
ledger points.

### PHASE 6b — WHAT LANDED INSTEAD: the `q:` declaration now DECIDES

Wire bounds are obligations `wire < W` under the loop binders in scope. `Parser.wireExprsB` now
carries the binders (a walk that drops them can never discharge `base+i < base+n`), and
`dischargeAffine` / `dischargeSlack` decide the affine shapes, backed by `affine_lt` and
`slack_lt`.

    decided / residual     before        after
    DJ                      0 / 14       10 /  4
    Grover                  0 / 34       11 / 23
    MeasAdder              20 / 56       26 / 50
    Lookup                  0 / 65        0 / 65     ← correctly 0; see below
    Shor                    0 /158        7 /151
    TOTAL                  20 /327       54 /293

⚠ **LOOKUP'S ZERO IS CORRECT AND SHOULD NOT BE "FIXED".** Its gadgets are genuinely multi-band
(`addrBase`, `ancBase`, `posBase` are unrelated), so `ancBase+(d-1) < posBase + posStride·W` is a
real obligation the declared width does not imply. A checker that "discharged" it would be wrong.

⚠ **AND THE SOUNDNESS IS PARTIAL, BY CONSTRUCTION.** `affine_lt` proves the arithmetic; what is
NOT proved is that `affineIn` reads the syntax correctly. Named target for the next lane:
`affineIn_eval`. Until then the discharge is sound arithmetic over an unverified reading —
better than an unexamined `decide`, weaker than a discharged obligation, and labelled as such in
the source.

### PHASE 7 — CLOSE THE THREE OPEN EXERCISES

Ordered by ratio of payoff to cost.

| # | target | route | cost |
|---|---|---|---|
| 7.1 | **Lookup `R_holds`** | relate the produced `CostExpr` to `lookupCost`; 12 `#guard`s already pin the numbers, so the shape of the theorem is known | moderate — **do first** |
| 7.2 | **Lookup `S_holds` ∀** | bridge `elabAt`'s output to `GE2021/QROM/CoherentReader.qromXCoh_channel_parametric` (which is already ∀-depth / ∀-layout / ∀-superposition for this exact gadget). `LookupStructure.lean:282 segCall_OKb` is the syntactic half of the same induction and already exists. | hard, but both endpoints exist |
| 7.3 | **Lookup `R_depth_holds`** | repoint at `Circ.pevalAt` (candidate repair, unverified) or give `Layering.opSupports` a symbolic form | hard |
| 7.4 | **Grover `R_count_symbolic`** | the four-way lockstep widening of `costN?` / `costSymN` / `opSupports` / `revCostOk` to `.inv`. **Frozen-layer change, 7 statements move, owner's decision.** A compile-measured trial says it works. `revCostOk` lives in `ExF_CallInvPrim.lean` — confirm that file builds before committing to this. | frozen-layer |
| 7.5 | **Shor `A1`** | pin the `m + bits` boundary the census does not pin (it pins only the outer extent). This is the suite's weakest-evidenced line — if `modMulMCP` leaves the residue outside its first `bits` wires, `A1` is FALSE and no guard would detect it. **Probe before proving.** | moderate |
| 7.6 | **Shor `ShorRailBridge`** | the real content is `denoteU_eq_circUnitary` — the second rail `denoteProbU` must be merged onto `toBaseCom`. `DEMOLITION.md` M6 already scopes it: restate `denoteU` on `circUnitary?`, transport 24 theorems, drop 4 allowlist lines. | hard, and it retires a rail |
| 7.7 | **Shor `R_holds`** | **FALSE.** Needs `xCtrlCost`'s domain widened in the frozen layer, which first needs an H-under-control arm, an Rz-under-≥2-controls arm, and a chosen CCX decomposition. Until then Shor's record is uninhabitable **and that is the honest status** — do not repair it by narrowing `shor_W`. | blocked; owner's call |

⚠ **Do not re-open Lookup or Shor "looking for a proof" without reading their refutations first.**
Two of the suite's most valuable results are refutations (`lookup_S_false_at_demo` on the superseded
program; `ShorNF4.no_shorSpec_can_be_assembled`), and both were arrived at spec-first.

---

### PHASE 8 — DOCUMENT TRUTH-UP

| # | action |
|---|---|
| 8.1 | rewrite `SPECS.md` §A (three rows stale-pessimistic) and §D (build status flatly wrong) |
| 8.2 | `LANGUAGE.md`: mark §1's `.qprog` gap **CLOSED** after Phase 2; mark items 2/4/6 of §1.2 above as the honest implementation status until Phase 3 lands |
| 8.3 | `SYNTAX_PROPOSAL_2026-08-15.md` §1's *"That is the 62"* → **19**, citing `DeclaredLayout.lean` |
| 8.4 | delete `Emit.lean`'s generator direction, or state plainly that `.prog` is the source and `Emit` is a one-way bootstrap that must not be re-run |

---

## PART 3 — ORDERING, AND THE ONE THING TO DO TODAY

```
0 COMMIT ──▶ 1 CI ──▶ 2 ONE SURFACE ──▶ 3 ELAB HOLES ──▶ 4 REWRITE .prog ──▶ 5 NORM ──▶ 7 CLOSE
                                                              │
                                                              └─▶ 6 @map PILOT (gated on measurement)
```

Phases 0–4 change **no circuit** and therefore invalidate **no proof**. They deliver exactly what the
owner asked for — declared widths, declared classical registers, call-site placement syntax, one
surface, `.prog` as the sole source — and they are ~2 weeks.

Phase 6 is the only part that costs proofs, and it is gated on a measurement that has never been
taken.

**Today: Phase 0.** Forty-two thousand lines and nineteen hundred theorems are currently in one
untracked working directory with no upstream.
