# Handoff — refactoring the Gidney–Ekerå 2021 proof onto the Contract hierarchy

Written 2026-07-27, at the end of a long session. Read this before touching anything.

---

## 0. THE ONE RULE THAT MATTERS

**Everything already exists. Your job is to TRANSPLANT proofs onto a better design, not to
invent them.**

This is not encouragement — it is the single most expensive lesson of the last session, learned
four separate times, each time by predicting instead of grepping:

| I predicted | Reality |
|---|---|
| `gRunwayAdd` ∀-parameter "needs a `cAdderG` + index-congruence lemma + a frame induction" | `runwayAddK` + `segReg_runwayAddK_eq` were already proved and LIVE. The `toGate` equality was **exact**, closed by `decide`. |
| The segment-major QROM read "has no repo counterpart" | `unaryQROMAt`'s word target is an **arbitrary `pos : Nat → Nat`**, so segment-major came free. The depth induction was already there. |
| The joint non-vacuity witness "must be built" | Already existed, proof-level, all 37 hypotheses discharged, at `N = 3599`. I nearly built a duplicate. |
| `phaseupPP`'s phase effect "has no proof of any kind, genuinely new construction" | `maskedPhaseFlips` **is** `czRow`, already proved with `czRow_diagonal`. The blocker is **one missing match arm** in `Circ.toBaseCom`. |

**So: before you price any task, grep. Before you prove anything, grep. When you catch yourself
writing "this needs new mathematics", treat it as a claim requiring evidence.**

Corollary that also bit me: I wrote three near-identical 18-constructor inductions
(`applyNat_eq_toGate`, `denote_eq_applyNat`, `denote_eq_toEGate`) instead of factoring the first
into a schema and instantiating it. Refactoring discipline applies to your own output too.

---

## 1. THE GOAL

Refactor the **existing** GE2021 (arXiv:1905.09749) correctness proof onto a clean, layered,
spec-driven design, ending at an end-to-end Shor/EH correctness theorem **on the AST program**
(`ge2021FullShor : Circ`), with:

* proof obligations **predefined and fixed** (`FormalRV/Contract/Obligation.lean`);
* **separate** obligations — well-typedness / ancilla cleanliness / semantic correctness / cost —
  so different agents can own them independently, never mixed;
* reusable abstraction layers, ordered by import depth.

---

## 2. THE HIERARCHY (this is the design; `FormalRV/Contract/README.md` is authoritative)

A module may import only from **strictly below**. A certificate module's tier is set by **which
obligation it discharges, not by which gadget it is about**. The tiers are **named for what a
module must know** — the name is the admission rule, so you can place a new module by reading its
statement rather than consulting a table.

| tier | contents | may import | must know |
|---|---|---|---|
| **OBLIGATION** | `Contract/Obligation.lean` — obligations as data | `Mathlib.Order.Basic` only | nothing |
| **TRANSFER** | `Contract/Transfer.lean` — lemmas about obligations | OBLIGATION | nothing about any IR |
| **SYNTAX** | the syntactic columns: layout, space, **cost** | TRANSFER + IR *syntax* | `wires`/`wireBound`/`hasCall`/`cost?` — **no semantics** |
| **SEMANTICS** | the interpretations: `Interp` per IR | ≤ SYNTAX + that IR's semantics | one IR's action |
| **TRANSLATION** | cross-IR bridges | ≤ SEMANTICS + two IRs | two IRs' actions |
| **CERTIFICATE** | per-gadget certificates, **one module per obligation** | only what its own category needs | the gadget |
| **COMPOSITION** | capstones, witnesses, assembly | anything below | the paper |

The SYNTAX admission rule is mechanical, and decides the next IR's split too: *a declaration is
SYNTAX iff its statement mentions neither `Interp`, nor a state space, nor any
`run`/`applyNat`/`denote`.*

Two **structural invariants** that must never break. **Both are now enforced in CI** — you no
longer have to remember to run them:

```
scripts/check_closure.py   # STRUCTURAL: Obligation.lean has 0 theorem/example/`:= by`
                           # POLICIES:   Obligation imports no FormalRV; Transfer only Obligation
```

**The hierarchy itself is machine-checked too**, by `scripts/check_layering.py` R10/R11:

* **R10** — no **upward** import inside the tree (`Contract/**`, `Shor/ProgramAdapters/**`).
  Note it is `rank(tier u) ≥ rank(tier v)`, not "strictly below": same-tier edges are legitimate
  (`Adder/Functional` needs `Adder/Anchor`) and cycles are already impossible in Lean. "No edge
  points up" is the part that carries the design and the only part a checker can enforce without
  lying.
* **R11** — OBLIGATION imports no `FormalRV`; TRANSFER only the obligations; **SYNTAX only IR
  syntax + the proof gate**, never a semantics module.
* Tiers come from `TIER_PATTERNS` (fnmatch, first match wins), so `*.Layout` is SYNTAX **in any
  gadget folder** and `*.Functional` is CERTIFICATE in any — this is what makes "the tier is the
  obligation, not the gadget" a fact rather than an intention.
* The script **self-tests its own rules** (20 checks) before looking at the repo: each rule must
  fire on a synthetic violation *and* stay silent on the legal shape it permits. A checker nobody
  falsifies is a comment with a shebang.

**Why SYNTAX exists**: `CostBound`/`LayoutSafe`/`SpaceBound` are properties of the emitted *term*.
Splitting `SeqOp` out of `Sequential` (so `Additive` is over the constructor, not an interpretation)
is what moved cost out of SEMANTICS and into SYNTAX. Evidence it worked: the runway **cost** column now imports
`GE2021Paper + ProofGate` and **does not import `Contract` at all**; the QROM **layout** column
imports `Mathlib.Order.Basic + ProofGate` and **zero FormalRV mathematics**.

---

## 3. STATE — verified, building green

`LEAN_NUM_THREADS=2 lake build FormalRV.Shor.ProgramAdapters` → **3804 jobs, 260 `#verify_clean`**.
No `sorry`, no `native_decide` anywhere in the new tree.

**Contract layer** — `Obligation` / `Transfer` / `Instances/{GateIR,CircSyntax,CircIR,EGateIR}`.
* `Instances/CircSyntax.lean` is the `Circ` **SYNTAX** tier (layout / space / cost columns, no
  `Interp`; FormalRV closure **4 modules**); `CircIR.lean` is the **SEMANTICS** tier. Same
  namespace, so the split is invisible to consumers.
* `SeqOp` split out of `Sequential`; `Additive` restated over it (cost is interpretation-free).
* `SimulatesVia π φ₁ φ₂ Pre i₁ i₂` — generalises `SameAction` across **different state types**
  (`SameAction` is `π = id`, proved). Needed because `denoteInterp` is over
  `(Nat→Bool)×(Nat→Bool)` and `EGateIR.interp` over `(Nat→Bool)`. A pair-lifted EGate interp was
  **refuted on the real target**: `Circ.mz` writes the classical register, so whole-state agreement
  is false.
* `CircIR` also carries `denoteInterp` (the `Circ.denote` semantics — the honest home for anything
  reading a table or measuring) linked to `applyNat` by `denote_eq_applyNat`, so it is one
  vocabulary and not a fork.
* `EGateIR` supplies the first non-vacuous `ResetSafe` (`mz_resetSafe`) — the role slot the README
  had recorded as deliberately empty.

**Bridges (TRANSLATION)** — `ProgramAdapters/CircGateBridge.lean` (`applyNat_eq_toGate`, 18-arm induction,
honest `ctrlFree` hypothesis + fixed-body loop rules), `CircEGateBridge.lean` (`denote_eq_toEGate`
on the `mzOnly` measured fragment), `EGateFlatten.lean` (atom flattener — the general tool, since
`Circ` and repo terms differ by `seq`-association and `Gate.I` padding *everywhere*),
`CircCostLoops.lean` (generic `Circ`/`Cost` loop algebra).

**Certificates (CERTIFICATE)** — now split by obligation under `ProgramAdapters/GE2021/{Adder,QROM,...}/`
with `Functional.lean` / `Workspace.lean` / `Layout.lean` / `Witness.lean` and a shared `Anchor.lean`
carrying the literal-gadget binding.
* Cuccaro adder: `FunctionalCorrect` + `RestoresBorrowed` + `PreservesInvariant`, ∀ width/base/state,
  transported from `AdderContract`. Layout (`confined`) ∀ parameters.
* Carry-runway adder: ∀-parameter `toGate` = `runwayAddKAt (pieceLen-1) q pieceCount`, `Represents`,
  piece value via the **existing** `segReg_runwayAddK_eq`, confinement, exact cost.
* QROM: ∀-`d`/∀-layout read/frame/anc-cleared at EGate level (instantiating `unaryQROMAt_*`), plus
  an action transport onto the shipped program **at one configuration**.

**Capstone (COMPOSITION)** — `Audit/.../GE2021CapstoneBundles.lean`: the 37 flat hypotheses hoisted into 10
category bundles, `EHNoWrap` standalone at top level, **non-weakening machine-checked** by
`nonweakening_signature_identical : @…_of_bundled = @… := rfl` (forces unification of the two
55-binder telescopes). Axioms identical to the original.
`GE2021JointWitness.lean`: **the capstone is NOT vacuous** — one concrete non-degenerate config
satisfying every bundle simultaneously, plus `no_false_from_bundles_at_witness`.

---

## 3b. ⚠ AUDIT 2026-07-27 — THE CONFIGURATION WAS DEGENERATE, AND THE QROM COLUMN WAS AIMED
## AT THE WRONG CONFIGURATION

A 29-agent adversarial survey of §4 found that **the end-to-end goal is not reachable by finishing
§4**, plus three object defects. Two are now FIXED; read this before trusting anything in §3.

**FIXED — `fullEnvG` was degenerate.** `Ninv = 4111` is the inverse of `N = 15` mod `2^5`, but the
env declares `bits = 6`. Two independent failures followed: `15·4111 ≡ 33 (mod 64)`, so the
multiply was not invertible at all; and `mulInPlaceConst`'s uncompute constant
`(2^bits − cinv) mod 2^bits` uses **truncated** Nat subtraction, so `2^6 − 4111 = 0` and the
uncompute stage became a controlled-add of **zero** — an identity leaving `accBase` holding
`N·reg` as entangled garbage. Now `Ninv = 47`, with **10 new `#guard`s on the env's arithmetic**.
⚠ **All 83 pre-existing guards passed with BOTH values.** They measure shape (scope, typing, gate
counts, write sets); not one measured arithmetic. `wellScoped` says names are BOUND, never that the
bound values are consistent — and `GExpr.eval` resolves an unbound name to `0`.

**FIXED — the instantiated program was unnameable.** `instG`/`instFullG` were `private`, which is
why no theorem anywhere mentioned `ge2021FullShor`. Now `ge2021FullShorInst` is public, defined
without `instG`'s `dbg_trace` branch.

**FIXED — the QROM column was certified at the wrong configuration.** `Shipped/`'s `cfg3` is
`segEnv`; the program actually calls (`GE2021Paper.lean:139-142`, `:197-224`)
`d := w, W, posBase := q+2, posStride := 2, segLen := gSep, segStride := 2·pieceLen+1, base := 0`,
i.e. at `fullEnvG`/`k=0`: `d=3 W=5 addrBase=19 ancBase=22 posBase=2 posStride=2 segLen=3
segStride=9 ctrl=900`. **Four of twelve parameters differ from `cfg3`.** New `QROM/Live/`
{`Config`,`Functional`,`Workspace`} discharges `LowersToReader` there (43-atom flattening, `decide`)
and instantiates the ∀-parameter consumers, so `FunctionalCorrect` + `RestoresBorrowed` +
`ResetSafe` now hold **at the call site**, not at a sibling. `live_ne_cfg3` pins that it is a
genuinely different configuration.

**STILL OPEN — two blockers needing new mathematics, NEITHER of which is in §4:**
1. **No semantics for the measured/feed-forward fragment.** `gExpWindowMeasure` uses
   `Circ.mzRecord`, and `CircEGateBridge.mzOnly_rejects_mzRecord:505` is an *in-kernel refutation*
   that it is inside either bridge. Both bridges are qubit-marginal by construction, and
   `CircEGateRail`'s header records two REFUTED attempts to strengthen this to `SameAction`. The
   semi-classical QFT — what makes this phase estimation rather than a permutation circuit — has no
   semantic home at the `Circ` level.
2. **Phaseup phase theory**: the two-index CZ grid lemma, the GF(2) zeta/EXOR identity (exists only
   as `def roundTrips : Bool` behind `#guard`s), and `powerProduct` correctness (0 theorems).

**STILL OPEN — D2**: `powerProductRelease` is `Circ.mz` (Z-basis) on wires holding nonlinear
functions of a superposed address; Gidney's release needs an X-basis measure + phase fixup. Any
`phaseupPP` claim that swallows the release is an overclaim.

**Coverage reality**: 3 of ~25 chain gadgets, all **leaves**, none composite. The 12-gadget
coset-prep arm has zero coverage. Cost 1/25. Finishing §4 does not change this.

## 3c. LEAF + COMPOSITE CERTIFICATES (2026-07-28) — what is proved, and the two structural facts

**Certified, one obligation per module, no `sorry`** (`ProgramAdapters/GE2021/Unlookup/`):

| gadget | cost | wiring |
|---|---|---|
| `powerProduct` | `2^k − k − 1` ∀ k | `confinedIn` ∀ params (needs `1 ≤ k`) |
| `powerProductRelease` | `0` ∀ k | `confinedIn` ∀ k incl. `k = 0` |
| `maskedPhaseFlips` | `0` ∀ widths, ∀ tables | `confinedIn` ∀ params |
| QROM reader (live cfg) | `2^d − 1` (transplanted) | functional + workspace |
| **`ge2021Unlookup` (COMPOSITE)** | **`phaseupToff w` ∀ w** | — |

`unlkExpanded_toff_eq_phaseupToff` proves `GE2021Paper.phaseupToff`, which was previously a
`#guard` at EIGHT tuples (`GE2021Paper.lean:617`). `rwPredicted` decomposes exactly into the three
stages, two of which are now proved and one of which (`gRunwayAdd_toff`) already existed.

### ★ FACT 1 — the composite idiom is `expand` + `rfl`, NOT `instantiate`

`Circ.expand` substitutes EXPRESSIONS and evaluates nothing, so it yields ONE fixed AST and the
anchor closes by `rfl` (`Runway/Base.lean:92` established this; `unlkExpanded_eq` follows it).
For that to work a gadget body must take **`GExpr` parameters** (`cAdderB nE qE`), not hard-coded
`.var "k"` — a body with fixed variable names cannot be instantiated at a call site and needs a
substitution bridge that is otherwise unnecessary.

⚠ COST generalises freely this way (gate class ignores wire expressions, hence `fun _ => rfl`);
LAYOUT does NOT — an arbitrary parameter expression may mention the loop binder, so weakening is
not free and the footprint theorems stay at the bare-variable instantiation.

### ★ FACT 2 — `gLaRunwayAt` cannot be fully expanded, and that is not a defect

Measured: `(Circ.expand env f (.call "gLaRunwayAt" …)).hasCall = true` at EVERY fuel, because
`unaryQROMSeg` is SELF-RECURSIVE and `expand` has no environment to resolve its base-case `ite`.
So at symbolic parameters `Circ.cost?` of the lookup-add is `none`, and the QROM stage is a named
residual. That is precisely why the repo's own `rwToff` (`GE2021Paper.lean:594`) goes through
`instG` and its guard is per-tuple.

Consequences for the next assembly:
* The `gLaRunwayAt` anchor is `seq qromPart (seq rwAdder unlkAt …)` — three parts, QROM left as a
  call — and the composite cost theorem should take the QROM stage's count as a HYPOTHESIS. That is
  the modular shape anyway: one named residual, discharged separately.
* `unlkExpanded` is currently defined at BARE vars, but `gLaRunwayAt` calls the unlookup with
  COMPOUND arguments (`posBase = q+2`, `segStride = 2·pieceLen+1`, …). It needs the same `GExpr`
  parameterisation the bodies got, i.e. `unlkAt (W posBase … : GExpr)`, before it can be plugged in.

### Reusable layer built for this (`Contract/Instances/CircSyntax.lean`, 42 lemmas)

eval normalisation (12) · substitution bridge (3) · `instantiate` unfolding (10) · `confinedIn` (17).
⚠ The `instantiate`/`eval_subst` groups are correct but were built for the WRONG road — `expand` +
`rfl` is the composition idiom. They remain useful only where `instantiate` is genuinely involved.

### Traps that cost real time (each hit more than once)

1. `Cost_add_def` rewrites `acc + f j` INSIDE a fold's lambda, so any explicit fold left in the goal
   becomes unmatchable. **Obtain composite sub-costs opaquely** (`obtain ⟨P, hP⟩ : ∃ P, … = some P`)
   before any such simp.
2. **Never `simp` an eval you intend to match against a hypothesis.** `simp only [GExpr.eval]`
   sometimes leaves `.var` folded and sometimes unfolds it to a `List.find?`; `show` the folded form
   instead. Hit in three separate proofs.
3. Goal environments appear in BOTH normalised (`("i", 1+j)`) and unnormalised
   (`("i", (GExpr.lit 1).eval env aenv + j)`) form. Put `eval_lit` (and `Nat.zero_add`) FIRST in
   every simp set — it normalises the environment inside the list.
4. A `set`-bound variable blocks `subst`; extract Nat-subtraction case splits to a standalone lemma.

## 4. WHAT IS LEFT, with recipes

Ordered. Each starts with **grep, not design**.

**(a) `Circ.instantiate` induction on `d`** — completes the QROM from one config to ∀-`d`.
Recipe already measured: prove
`eflat (toEGate env arrs (Circ.instantiate gidneyGadgets arrs fuel env (callSeg d …)))
 = eflat (unaryQROMAt (posSeg …) W T' addrBase ancBase d ctrl base)`
by induction on `d`, stated **`∀ fuel, 6*d+5 ≤ fuel → …`** (quantifying over sufficient fuel avoids
needing a fuel-stability lemma: recursive calls land at `F−4` and `F−6`). Node arm = `List.append`
associativity; leaf arm = a `List.range` induction (both sides emit **descending** `j`).
⚠ A `decide` cannot close this: `EGate.applyNat` in closure form is **exponential** on a single wire
query. Materialise state as `Array Bool` for any `#eval`.

**(b) `phaseupPP`'s phase effect — ONE MATCH ARM.**
`Circ.toBaseCom` (`GateLangLower.lean:64`) *is* phase-carrying, but its `.ctrl` arm (:85-91) routes
the body through `toGate?`, which is `none` on `.Rz`. Since `Circ.CZ a b = .ctrl a (.Rz b 0)`,
`maskedPhaseFlips`/`phaseupPP` lower to `none`. **Add the arm** `.ctrl c (.Rz q k) ↦ Com.embedU
(controlled-Rz)`. Then reuse: `maskedPhaseFlips` **is** `czRow` (`SplitPhaseFixup.lean:384`), and
`czRow_diagonal` (:437) is the phase theorem; its `parent < base` hypothesis is the layout fact
`ppLow + 2^kL ≤ ppHigh`, already supplied by `GE2021Paper.lean:212`.
⚠ `Arithmetic/Phaseup/PhaseupResource.lean` prices the OLD select-swap
(`4(2^w1−1)+2(2^w2−1)`), **not** `phaseupPP`'s `2(2^(n/2)−n/2−1)`. Do not cite it.

**(c) SYNTAX-tier Fourier layer** (`gExpWindowPrep`/`gExpWindowMeasure`) and **(d) the `Circ` → `P_phys`
weld.** The reuse survey covering these completed; its full output is at
`…/tasks/wbbo227py.output` (128 KB) with per-agent detail in the workflow journal. **Read it before
assuming either needs new construction** — given the record above, assume it does not.
For (d) specifically the question to answer first: `Circ → Gate` and `Circ → EGate` bridges now
exist; if a proven `Gate → BaseUCom` hop exists (`GateToUCom`, `MCPBridge`, `EGateToUnitaryBridge`),
**the weld may compose rather than need building.**

**(e) Debt.** Gate the six ungated bridge side-conditions (`cAdder_basisDefined/classicalFree/
ctrlFree`, `rwAdder6_*`) — left ungated so the transplant conserved the count exactly.

~~And make the hierarchy machine-checked.~~ **DONE** — see §2. Turning it on immediately found
**5 real violations**, baselined in `KNOWN_TIER_VIOLATIONS` with their repair, so they fail the
build the moment they get worse and print `[tighten]` the moment they get better.

**2 of the 5 are now CLOSED.** `Contract/Instances/CircIR.lean` fused the SYNTAX columns
(`confinedTo`/`typedWithin`/`width`/`cost?`) with the SEMANTICS `interp`, so a layout certificate
could not reach a column without importing an `Interp`. Split into
`Contract/Instances/CircSyntax.lean`; **both files share the namespace
`FormalRV.Contract.CircIR`**, so no consumer was renamed and importing `CircIR` still yields the
whole instance. Build green at 3804 jobs; both layout certificates still `#verify_clean`.

⚠ Measured honestly, because the obvious claim would have been wrong: the split takes a footprint
claim's **Contract-side** closure from 35 modules to **4**, but only **2 modules** leave
`Runway/Layout`'s *total* closure (412 → 410) — `GE2021Paper` already drags in the rest. The win
is structural, not weight: the claim is now provably independent of the semantics.

**3 remain**, one root cause: `Adder/Layout.lean` leans on its gadget **`Anchor`** (CERTIFICATE),
and through it on `Equiv` (TRANSLATION) and `AdderContract` (semantics). `Runway/Layout` needs no
anchor at all, which is the proof the shape is achievable — but the adder's version is blocked on
**restating the `cMajBody`/`cUmaBody` ASTs**, i.e. new text rather than a re-homing. That is a
deliberate stop: per §0, re-homing is cheap and restating is not, so it is recorded rather than
guessed at.

`Runway/Cost` is already a **clean SYNTAX** module (closure 408, **zero** from `Contract`), and
`QROM/Layout` is the cleanest witness in the repo — its entire `FormalRV` closure is
`Verifier.ProofGate`, one module. Both are pinned in `check_closure.py`, as is the new split from
both sides, so none of it can be undone three modules away.

---

## 5. TRAPS (each cost real time)

1. **`#guard` is not a proof.** Lean's untrusted evaluator; creates no declaration; cannot be
   `#verify_clean`-gated. `Shor/Program/` has 148 of them and **zero theorems**.
2. **`GidneyWeld.flatC` is a `partial def`** ⇒ kernel-opaque, no equation lemmas. *Nothing* about
   it is provable by any tactic. Never route through it. `native_decide` would work but injects
   `Lean.ofReduceBool`, which `Verifier/ProofGate.lean` rejects.
3. **`Circ.expand` cannot resolve a recursive gadget** (`expand1` has no `ite` arm). Use
   `Circ.instantiate`. **Always ship a paired `hasCall = false`** — fuel exhaustion leaves a `.call`,
   which *both* `applyNat` and `denote` read as the **identity**, making your theorem a no-op.
4. **`cuccaroAdder : Adder`** is in `Arithmetic/Adder/Cuccaro.lean` (namespace `FormalRV.BQAlgo`),
   **not** in `AdderContract`'s closure. Without `import …AdderContractBackends`, `autoImplicit`
   binds it as a free variable and every proof fails with baffling defeq errors.
   **Set `set_option autoImplicit false` in every new file.**
5. **Untracked-but-imported files break CI.** `FormalRV.lean` is the build root; this has bitten the
   repo three times. `git add` every new file (do **not** commit).
6. **Never run two builds at once** — 8 GB/worker cap, this machine has OOM'd twice.
   `LEAN_NUM_THREADS=2 lake build <Mod>`; iterate with `lake env lean <scratch.lean>`.
7. **Docstrings lie.** `GE2021Paper.lean`'s header claimed `modExpAt` was value-correct via
   `ModExpAtEncodedMatchesResidue` (no instance) and cited `multiplyAddAt_value` (does not exist).
   Now retracted in-file. Confirm every object by grepping its declaration line.
8. **Liveness.** ~105 of 1617 modules are orphaned from `FormalRV.lean`. An orphaned proof is not
   reusable until re-added to the build. The runway *value* proofs in `RunwayFold`/`RunwayMulCorrect`/
   `RunwayNoOverflow`/`RunwayShift` are orphaned; `RunwayAdderFunctional/*` is LIVE.

---

## 6. METHOD

* **Numerical test first.** `#eval`/`Circ.runOn` before any proof. This twice collapsed a task
  priced at "a session of work", and once caught a proposed lemma that was outright **false**
  (normalising a loop's `lo` to `.lit 0` changes the binder — `lo_normalisation_is_false` in
  `CircGateBridge.lean` keeps that refuted).
* **Anti-vacuity is not optional.** For every certificate: exhibit `∃ c, Pre c`; prove the witness
  **non-degenerate** (gates actually emitted, ≥2 loop iterations, output ≠ 0 and ≠ either operand,
  control load-bearing); and keep ONE joint witness at the top — individual witnesses do not compose.
  A sibling paper in this repo shipped a flagship whose hypotheses were jointly contradictory
  (`False` derivable, kernel-clean) and `#verify_clean` could not see it.
* **Anti-lookalike.** `impl` must be the literal gadget reached through `GE2021Paper.env` /
  `gidneyGadgets` and the gadget's *string name* — never a local copy. Bind it with an `rfl` link so
  editing the program breaks the certificate.
* **Delegate with an output contract.** If using subagents: ≤3 free-text schema fields, and tell
  them to emit at ~70% of budget. One run did 45 tool calls and lost everything to a schema retry cap.
* **Audit what agents return.** Every audit this session caught something material — an untracked
  layer, an overclaimed scope, a missing `hasCall`.
