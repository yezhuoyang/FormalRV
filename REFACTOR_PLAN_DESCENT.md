# Layered parametric syntax — the plan for the first end-to-end pipeline

**Deliverable 1.** A review of the existing factored semantic-correctness proof of vanilla Shor
*above* the logic level.
**Deliverable 2.** A refactor of the lower stack (PPM / QEC / System) that produces the first
end-to-end pipeline — **semantic correctness first, resource verification second**.

**Architecture (owner's directive, 2026-07-28).** Define a **program syntax at every layer**, so the
program *spec* is separated from the resource and semantic-correctness *proofs*. The top layer
already has one (`Circ`); it lowers directly to a parametric PPM program; there is a further syntax
at the lowest level. **Assume the top-layer parametric program is verified**; at and below PPM prove
only (i) well-typedness and its preservation, (ii) resource, (iii) system invariants — **not**
denotational equality.

**Out of scope.** `FormalRV/Audit/Gidney*` (concurrent work).

Produced from two multi-agent audits (14 + 12 agents; 6.2M subagent tokens). Every load-bearing
claim below was re-read against source by hand. Claims that need a build are marked **UNVERIFIED**.

---

## Part 1 — Review: the semantic proof above the logic level

### What is genuinely there

The vanilla-Shor success chain is the strongest artefact in the repo and is substantially honest.

- **A real SQIR port with the axioms discharged** — the totient bound
  ([`TotientLowerBound.lean:295`](FormalRV/Shor/OrderFinding/TotientLowerBound.lean#L295)) and
  continued-fraction recovery
  ([`RFoundGenericAndAssembly.lean:199`](FormalRV/Shor/OrderFinding/RFoundGenericAndAssembly.lean#L199))
  are theorems, not assumptions.
- **Both historical stubs are fixed.** `control` is no longer a SKIP stub
  ([`UnitaryOps.lean:991`](FormalRV/Core/UnitaryOps.lean#L991),
  [`ControlledGates.lean:907`](FormalRV/QPE/ControlledGates.lean#L907)); `QFTinv` is the real
  arbitrary-`n` IQFT ([`IQFTRecursiveArbitrary.lean:619`](FormalRV/QFT/IQFTRecursiveArbitrary.lean#L619)),
  not an `npar_H` placeholder. Either would have made QPE vacuous.
- **The multiplier is constructive** — `modmult_MCP_gate` is an X/CX/CCX circuit lifted from Boolean
  `Gate.applyNat`. No oracle placeholder.
- **The factoring terminus is real at the probability level.** `factoringSuccessProb` scores measured
  outcomes through `factorIndicator ∘ OF_post`;
  [`VanillaFactoring.lean:191`](FormalRV/Shor/ProgramAdapters/VanillaFactoring.lean#L191) is
  hypothesis-free at an odd composite.
- **The factoring of the proof is good.** `ModMulImpl` / `MultiplyCircuitProperty` is one narrow
  oracle contract, and
  [`ProbabilityTransfer.lean:42`](FormalRV/Shor/OrderFinding/ProbabilityTransfer.lean#L42)
  `prob_of_success_congr_via_uc_eval` means **any denotation-preserving compilation inherits the
  bound for free** — one seam to hit, not a restatement of probability theory.

### What must be walked back

| # | Claim | Finding |
|---|---|---|
| 1 | `RunSpec`'s required `admissible`/`achievable` fields defeat vacuity | They exclude an **empty** precondition, not a **degenerate** one. The defect that shipped — `BasicSetting ∧ 2N ≤ 2^bits ⇒ 2^bits = 2N` — is satisfiable at `N=4` and would elaborate a `RunSpec` without complaint ([`Algorithm.lean:57`](FormalRV/Shor/Specification/Algorithm.lean#L57)). |
| 2 | `shorProgram_factors_15` factors 15 | Its second conjunct `∃ d, d ∣ 15 ∧ 1 < d ∧ d < 15` mentions neither the program, the measurement, nor `p`. The gcd witness in `evenPow_factor` is discarded by the existential. There is no `shorOutput : Nat → Nat`. |
| 3 | `Shor_correct_var` is the flagship | It is the *only* `#verify_clean`-gated headline in the chain, gated solely from `Audit/Peng2022/`. Every concrete `ModMulImpl` instance requires `2N ≤ 2^bits`, which against strict `BasicSetting` forces `N` a power of two — **no concrete oracle can witness it at odd `N`**. |
| 4 | The power-of-two degeneracy was repaired | Four live theorems still carry it, including **`Shor_correct_with_mcp_family`** ([`ModExpCorrectness.lean:533`](FormalRV/Arithmetic/ModExp/ModExpCorrectness.lean#L533)) — the newest instance, flagged nowhere. |
| 5 | `master_success_bound` is an FT error budget | `linarith` subtracting two free non-negative reals from the exact ideal-unitary bound. No noise, no AQFT truncation, no decoder. |
| 6 | ARCHITECTURE.md §3 describes the frozen boundary | It names `ShorLanguage/Syntax` and `Shor/Program/OrderFinding` (both **dead** — outside the build closure) plus four paths that **do not exist**. The promised "semantic `#guard` digest pinning `denote`/`ShorPre`/`ShorPost`" is three AST-byte identities; `ShorPre` is not a declaration. |
| 7 | `StandardShor` Step 4 "End to end" | `surfaceShorEndToEnd`, `surfaceFullStack`, `SurfaceShorFullStack`, `SurfaceShorFullSchedule`, `surface_shor_ppm_physically_realized` are named in live headers and READMEs and **exist nowhere**. |

Two corrections **in the repo's favour**: `libraryFaithful_at_witness15` *is* discharged and gated at
the witness-15 parameters, and the `Resource/` counters *are* gated (36 `#verify_clean`).

**What "assume L1 is verified" actually licenses.** One fact: at `witness15`, the frozen *term*
matches `matchShorProgram` ([`Denote.lean:137`](FormalRV/Shor/ProgramAdapters/Denote.lean#L137)) and
its Born-scored unitary denotation holds, with the three `prim` stages **interpreted by declaration**
and the oracle supplied as `astModMulFamily`. It does **not** license: the gadget bodies, other `N`,
any cost number, or anything about a program obtained by rewriting `shorProgram`.

---

## Part 2 — The layered-syntax architecture

```
 L1  Circ                          FormalRV/Shor/Program/GateLang.lean      EXISTS
     18 ctors, every numeric slot a GExpr; guards wellTypedWithin / wellScoped /
     basisDefined / reverseOk / costN?; symbolic cost CostExpr + costSymN_sound
        │  Circ.pevalAt   inline calls, fold known ite, LOOPS LEFT INTACT
        │  Circ.toPPMSym  Option; structure-preserving; forRange ↦ forRange, and the
        │                 affine pattern forRange v 0 n (embed (v*p) b), v ∉ fv(b) ↦ tile n p b
 L3s PPMSym                        FormalRV/Descent/PPM/Syntax.lean          NEW, FROZEN
     17 ctors; NO raw Nat except back-offsets; slots are RELATIVE (back-offset, not name);
     loops / ite / rep / tile are SLOT BARRIERS; wfSym is O(|AST|) and reps-independent;
     cost NExpr (has `mul`) + countSymW
        │  PPMSym.elab    env,aenv ⊢ ground; refuses `call`
 L3g PPMProg = List PPMStmt        FormalRV/PPM/Syntax/Program.lean   UNCHANGED — GROUND ORACLE
     PPMProg.wf / width / cwidth; Resource/PPMCount.*   (~40 live consumers keep working)
        │  lowerP         Option; forRange ↦ forSeq, rep ↦ rep, tile ↦ tile
 L4/5s Sched A                     FormalRV/Descent/Sched/Syntax.lean        NEW, FROZEN
     10 ctors over an ABSTRACT atom payload A; rep = seq-scaling, tile = par-scaling,
     both INDEX-FREE by construction; guards wfSym (Bool) + obls (finite Obl list);
     cost SCostExpr + SchedCost (seqC / parC / scaleSeq / scalePar)
        ├── A := QOp (patches, cycles) ──► List ResOp, scheduleValid       EXISTING
        └── A := DOp (sites, µs)       ──► CompressedSched → List SysCall  EXISTING
```

**Seven design decisions, each forced by something measured:**

1. **Three syntaxes, not two.** Each new tier sits *beside* an existing ground IR it elaborates
   into, rather than replacing it — so nothing already proved is invalidated and the ground walkers
   remain the oracle every soundness theorem is stated against.
2. **`Sched` is one polymorphic functor instantiated twice** (QEC demand / System supply), because
   `check_layering.py` R1 forbids QEC importing System; a payload-polymorphic type in a neutral
   folder is the only way to prove the algebra once.
3. **The parametric substrate is shared verbatim.** `GExpr`/`GPred`/`VarEnv`/`ArrEnv` extract into a
   zero-import `FormalRV/Core/Param.lean` (W0), so lowerings map index expressions by the identity
   and `wellScoped` at every tier quantifies over the same names.
4. **PPM deletes slot names entirely.** `CVar := Nat` is a global absolute address governed by
   `decide (dst = bound)`; symbolising it makes the guard an arithmetic proposition *per iteration*.
   Instead `measure` binds implicitly at the frontier and every reference is a **backward offset**,
   turning `c < bound` into the literal, symbol-free check `d < j`.
5. **Every binder is a slot barrier** — loop, `ite`, `rep`, `tile` — which is what makes `wfSym` both
   reps-independent and branch-independent. The critics **rejected** the initial "both `ite` branches
   must bind the same slot count" rule: it falsifies `cAddModN`
   ([`Gadgets.lean:118`](FormalRV/Shor/Program/Gadgets.lean#L118)), the mod-reduction core on the RSA
   critical path, whose then-branch is `skip` and whose else-branch binds ~14 slots per CCX.
6. **`rep` scales time and counts but not space; `tile` scales space and counts but not time.** That
   one line is the difference between a 1399-patch answer and the repo's recorded 1.14e9-wire answer.
7. **Every lowering is `Option`-valued with a decidable guard plus a proof the guard implies
   success**, because the repo has machine-checked evidence
   (`toEGate_forRange_call_is_identity`, `ctrlH_toBaseCom_bang_is_cskip`) that a *total* lowering
   silently becomes the identity off its fragment.

---

## Part 3 — The blocker: the frozen program is outside the fragment, and it always was

This is the finding that reorders everything, and it is **pre-existing** — it is not caused by the
descent.

[`ShorFull.lean:33`](FormalRV/Shor/Program/ShorFull.lean#L33), verbatim:

```lean
def shorProgram : Circ :=
  prim "npar_H" [var "m"]
    ⨾ forRange "j" (lit 0) (var "m")
        (ctrl (var "j") (Circ.embed (var "m") (call "modMulMCP" [...])))
    ⨾ prim "QFTinv" [var "m"]
    ⨾ prim "measure_phase" [var "m"]
```

Three of its four top-level nodes are `prim`; its only loop body is `ctrl (embed (call …))`. And
[`GateLang.lean:1085-1101`](FormalRV/Shor/Program/GateLang.lean#L1085-L1101):

```lean
| .prim _ _  => none
| .call _ _  => none
| .inv _     => none
| .ctrl _ b  => b.costN? (n + 1)
| .CCX _ _ _ => xCtrlCost (n + 2)      -- and xCtrlCost k = none for k ≥ 3
```

So **`Circ.cost? shorProgram = none` today, in two independent ways** — via the three `prim`s, and
via the loop alone (`modMulMCP` expands through MAJ/UMA to `CCX`; one `ctrl` makes that a
3-controlled X, which `xCtrlCost` and `Gate.ctrlBy` both refuse *by design*, "for a circuit nobody
can emit"). No descent can lower it, and no cost model can cost it, until this is addressed.

A third, independent defect: `GExpr.eval | .pow a b => a.eval ^ b.eval` is **literal**
exponentiation, and the frozen program's gadget arguments are `mod (pow (var "a") (pow (lit 2)
revIdx)) (var "N")`. At `m = 4096` that computes `a^(2^4095)` as a `Nat` before reducing. **The
frozen program's own arguments are not evaluable at RSA scale, at any tier, including L1.**

**Consequence for the plan.** The first milestone cannot be Shor, and pretending otherwise would
repeat the exact failure this review condemns. Three options exist and the choice is the owner's:

- **(a)** Ship a `ctrl`-elimination pass. It **cannot** be action-preserving without an ancilla, so
  it produces a *different circuit* than the one L1 verified. Honest only if it carries an
  explicitly undischarged action obligation.
- **(b)** Add a `prim` dispatch table (`npar_H`/`QFTinv`/`measure_phase` ↦ named PPMSym gadgets) —
  which is where the `RAngle` four-angle limit resurfaces, since `QFTinv` needs `Rz q k` at symbolic
  `k ≥ 3`.
- **(c)** Leave the frozen program permanently outside the descent fragment and say so.

There is no fourth answer that is not an overclaim.

---

## Part 4 — The obligation set

Every item carries `#verify_clean`; none may use `native_decide`, or `decide` on a symbolic term.

**Group 0 — anti-triviality. Not optional.** Without it the erasing lowering
`leafBlock := fun _ => .skip` satisfies *every other item on the list* (both sides zero, and `.skip`
is well-formed). The repo already shipped this shape: `compilePPM`
([`StimDriver.lean:60`](FormalRV/QEC/LogicalLayout/StimDriver.lean#L60)) emits a full board syndrome
cycle per statement and never reads a Pauli product, and `compilePPM_measCount` is a true closed form
**about an idle memory experiment**.

- **O0.1/O0.2 source anchors** — `(c.cost? env aenv).map Cost.t = some (ce.eval env aenv)`: the
  L3 T-count *is* the L1 T-count. Shape: `lowerEGate_magicT` lifted to symbols.
- **O0.3 coverage** — `c.leafCountSym ≤ p.stmtSym`, structural, kills erasure independently of counts.
- **O0.4 non-degenerate joint witness** — a `Prop`, not a `#guard`.
- **O0.5 negative witnesses** — `shorProgram_out_of_fragment`, `shorProgram_toPPMSym_none`,
  `backref_out_of_frame_rejected`, `tile_pitch_too_small_rejected`, `par_lane_collision_rejected`.
  Each guard must be *proved load-bearing*, and the counterexample that falsified the first schedule
  design stays in the tree so the fix stays fixed.

**Group 1 — well-typedness.** `wfSlots_mono` (first; every `seq` needs it) → `elabAt_preserves_wf`
(three-conjunct invariant generalised over `abs`) → **`elab_wf`: the first source-guard ⇒ target-guard
theorem at any tier boundary in this repo, and the first time `PPMProg.wf` is the conclusion of
anything** → `QubitOK` + `elab_isSome` (removes the vacuity: without it every conclusion rests on a
hypothesis that would need an ~8.4e6-step unroll at RSA scale) → slot accounting, loop descent,
cross-tier `toPPMSym_*`.

**Group 2 — resource.** `NExpr.eval_congr` first (the closed form rests on it), then the generic
`countSymW_sound` in `costSymN_sound`'s shape, with the closed form living **in the term**
(`NExpr.mul`, emitted by the smart constructor `sumOf`) so there is exactly one evaluator.

**Group 3 — invariants.** Decidable `Bool` structural column plus a **finite, parameter-independent**
list of scalar obligations: `seq` emits none (discharged once by the already-proven
`no_conflict_if_disjoint_time`); only `par` and `tile` emit any, so RSA scale emits the same handful
as `n=15`. Claims are **binder-aware and carry a lane band** — the naive lane-0-relative version is
unsound, because `ground` places tile copy `k` at lane `dl + k·pitch` while free loop variables
silently evaluate to 0 ([`GateLang.lean:56`](FormalRV/Shor/Program/GateLang.lean#L56)), so a `par` of
a tile against a sibling was certified from copy 0 alone.

---

## Part 5 — Build order

| id | item | effort | deps |
|---|---|---|---|
| **W0** | Extract `GExpr`/`GPred`/`VarEnv`/`ArrEnv` into zero-import `FormalRV/Core/Param.lean` | medium | — |
| **W1** | Stand up `FormalRV/Descent/` **with its layering + closure rules first**, so the invariant is armed before there is anything to break it | small | W0 |
| **W2** | Land the frozen `PPMSym` syntax module (definitions only, zero theorems) | medium | W1 |
| **W3** | `wfSlots_mono` → `elabAt_preserves_wf` → **`elab_wf`** | large | W2 |
| **W4** | `QubitOK` + `elab_isSome` — removes the vacuity | large | W3 |
| **W5** | PPM symbolic resource soundness | large | W4 |
| **W6** | `Circ → PPMSym` lowering, its guard, and **the source anchor** (after this, `leafBlock := .skip` is *refuted*, not accepted) | large | W5 |
| **W7** | PPM space column + inherited no-aliasing invariant | medium | W4 |
| **W8** | Land the frozen `Sched` syntax module | medium | W1 |
| **W9** | Schedule well-formedness + system invariants → `ground_scheduleValid` | large | W8 |
| **W10** | Schedule resource soundness (time/counts by equality, **space as a `Contract.SpaceBound`**) | large | W9 |
| **W11** | `PPMSym → Sched` lowering + second anchor, giving `L1 Cost.t = L3 magicTSym = L4 SchedCost.magic` | large | W10 |
| **W12** | **Milestone certificate** | medium | W11, W7 |
| **W13** | **Name and register the three L1 defects from Part 3. Do not paper over them.** | research | W6 |
| **W14** | Gating umbrella + falsification suite — **the first `#verify_clean` gates below PPM in the tree** | medium | W12 |

---

## Part 6 — The first milestone, and its honest scope

```lean
def toffLadder : Circ :=
  Circ.forRange "i" (.lit 0) (.var "n")
    (Circ.embed (.mul (.var "i") (.lit 3)) (Circ.CCX (.lit 0) (.lit 1) (.lit 2)))
```

An `n`-wide ladder of disjoint Toffolis, carried by proof from `Circ` to a lattice-surgery schedule
and a conflict-free reservation list, with a closed-form resource vector in `n` anchored back to L1:
`magicTSym` evaluates to `7 * n` as a **product emitted by the walker**, `Resource.countMagicT` agrees
on the ground program, and `(toffLadder.cost? env aenv).map Cost.t = some (7 * n)` ties it to the top
tier. `wfSym` is checked once on a ~20-node AST independent of `n`; six scalar obligations close by
`omega`, the same six at `n = 15` and `n = 2048`.

**Honest scope — a limitation list, not a summary.** This is a ladder of `n` disjoint three-qubit
Toffolis. It is **not** Shor, **not** a modular adder, **not** any gadget from `shorGadgets`, and
**not** `shorProgram`. It contains no `ite`, no `ctrl`, no `prim`, no carry chain, no
measurement-conditioned branch, and no `Rz q k` with `k ≥ 3`. `shorProgram.ppmReady = false` and
`shorProgram.toPPMSym = none` ship as **proved negative witnesses**. No theorem in this milestone
relates any lowered program's *action* to its source's. `sites = 3n` is an upper bound, not an
equality.

What it does establish, and nothing beyond: **the four-tier descent composes, its guards are
decidable and parameter-independent, its cost is a closed form with one evaluator, its invariants are
inherited from existing proved machinery, and its resource number cannot be produced by an erasing
lowering.**

---

## Part 7 — Risks, and the decisions that are the owner's

**Risks.** (1) *Erasure* is the one that matters — if the Group-0 anchors slip past W6 the whole
effort is a certificate about nothing. (2) The frozen program is out of the fragment (Part 3), and
the danger is that someone lands a `ctrl`-elimination pass *quietly* to make the pipeline "work end
to end", after which the descent silently certifies a circuit L1 never covered. (3) `NExpr.eval_congr`
has a track record of not landing — its L1 twin `CostExpr.eval_congr` is complete but sits in the
**dead** `CostSymFast.lean:155` with its assembly an unfinished TODO. (4) `elabAt_preserves_wf` is a
17-constructor induction with Option-monadic case splits and nested fold inductions — exactly the
shape that OOMs at `LEAN_NUM_THREADS=2`; factoring into per-constructor lemmas is the mitigation, not
a style preference. (5) Space is only a **bound**, and this repo's history is a history of a number
outliving its qualifier. (6) `CompressedSchedule`'s repeat reuse **does not apply to magic-consuming
blocks** (`repeat_boundary_clean` requires zero `RequestMagicState`, and every Shor block consumes
magic) — a pre-existing gap the System-side instantiation inherits and must not cite as "applies
verbatim". (7) Nothing in either syntax module has been elaborated; expect termination obligations on
`elabAt` and `deriving DecidableEq` friction. **UNVERIFIED.**

**Decisions needed.**

1. **The `ctrl`-elimination pass** (Part 3) — (a) ship it with an explicitly undischarged action
   obligation, (b) add a `prim` dispatch table too, or (c) leave `shorProgram` permanently outside
   the fragment and say so. No fourth answer avoids an overclaim.
2. **Should `GExpr` gain a `powMod` former?** Without it, RSA-scale cost evaluation of the frozen
   program is non-terminating at *every* tier including L1. Adding it touches `Core/Param.lean` and
   every `GExpr` consumer's exhaustiveness; the alternative is an `idx`-table of per-step constants.
3. **Depth.** Neither tier claims it, and depth is the one resource that will not become closed-form
   by additivity. Shipping a `seqDepth := length` placeholder would be exactly the misleading code
   the standing rule says to delete. Leave it unclaimed, or fund it as its own item?
4. **Keep or delete `CycleSchedule`** once `Sched QOp` subsumes it? Measured: six call sites outside
   its own file, all two-line demos, zero System consumers. The plan keeps it (it carries a proved
   `duration`/`par_le_seq` algebra); deletion is defensible under "delete misleading code".
5. **Stop at the QEC demand tier, or descend into System supply?** The latter inherits four
   documented open System gaps, each with a standing regression theorem proving the strict bundle
   accepts a physically-invalid schedule.
