# PROMPT FOR THE NEXT AGENT — finish the Exercises, one path, one semantics, classical register enforced

## MISSION, IN PRIORITY ORDER

1. **Finish the five Exercises.** They are the deliverable.
2. **Consolidate ONE canonical proof path and ONE semantics.** When an Exercise needs something the
   framework "lacks", that is evidence about the framework: fix it there, once, and let all five
   consume it. Never solve it five times.
3. **Land the language fix: a DECLARED CLASSICAL REGISTER, and ENFORCE it** across all five
   parametric programs.

⚠ Read `.refactor/HANDOFF_2026-08-15b.md` and `.refactor/SYNTAX_PROPOSAL_2026-08-15.md`. **Both are
CLAIMS.** This project's recorded failure mode is documents asserting more than the tree contains.
Verify before relying on anything.

## VERIFIED STATE (every number from `lake build`, not from an agent report)

`lake build Exercise` → **EXIT=0**, zero `error:`, zero `****FAIL****`, **523 `#verify_clean` ACCEPTs**:
DJ 129 · Grover 211 · GroverDepth 45 · GroverDiffusion 31 · Lookup 19 · GroverMcz 11 · Shor 10 ·
MeasAdder 9 · GroverIterate 8 · GroverClosedForm 8 · Placement 5 · Norm 37.

**Grover is 4 of 6** — `W`, `R_count`, `N`, `R_depth` closed; `S` and `A` open.
⚠ `grover_R_count_symbolic` is still FALSE at `rknown := []`, so `groverSpec` cannot be APPLIED even
at 4/6. Fix = widen `costSymN` to `.inv` (its content is `cost_reverse`, already proved); it must
land together with the `elab_inv`/`reverseOk` repair because it falsifies three residual-documenting
claims that must be rewritten in the same pass.

## NON-NEGOTIABLE RULES

* **ONE CANONICAL PATH.** Correctness: `Circ --elabAt--> ground Circ --toBaseCom--> BaseCom
  --c_eval--> Superoperator`. Resource: `Circ --pevalAt--> Circ --costSym/costSymN--> CostExpr`.
  Never add a semantics, evaluator, scheduler, depth function or spec system. Missing ⇒ MERGE INTO
  the canonical path. ★ Test every new declaration: *"delete the `c_eval`/`costN?` side — does this
  still mean anything?"* If yes it is a second semantics; reject it.
  You MAY define `(Nat → Bool) → …` label functions as the RIGHT-hand sides of `c_eval` equations —
  that is the sanctioned state-spec pattern (`FormalRV/QParamSpec/GroverMcz.lean`).
* **`FormalRV/` IS FROZEN.** Do not touch `Circ`, `toBaseCom`, `Circ.call`. It is shared with
  Shor/GE2021/Gidney/PPM; a change there breaks the repository. All language work lives in
  `FormalRV/QParamSpec/Core/`.
* **SPEC NORM W → S → A → R → N**, priority-ordered, every line present, all ∀-parametric. `A` never
  folded into `S`. `N` must name a config where the spec is FALSE.
* **NEVER WEAKEN A SPEC.** A theorem BESIDE the unweakened obligation is fine; editing the obligation
  to fit the proof is not. STRENGTHENING is the one permitted direction.
* No `sorry`; no `decide`/`native_decide` in theorems; `rfl` on a closed computable term is fine.
* **PROVE PARAMETRICALLY.** `#guard` is instantiation and is NEVER the claim.

## ⚠⚠ TOOLING — THE SIGNALS LIE

1. `lean_multi_attempt` FALSE-GREENS: it overwrites source lines instead of inserting and silently
   fills goals with `sorryAx`. **Every LSP run must carry `theorem SENTINEL : (1:Nat) = 2 := rfl` in
   the same compilation unit; confirm it ERRORED.** Only `lake build` / `lake env lean` is truth.
2. The LSP serves STALE imports — phantom "unknown identifier" + `sorryAx` REJECTs while the build is
   EXIT=0. Fix: a blank line in the `import` block.
3. A fast green is a CACHE REPLAY. Wall clock is the tell.
4. **Agent reports are unreliable.** Build before merging, and re-verify the headline yourself: the
   decisive check is that `example : <the shipped Prop> := <delivered theorem>` type-checks.
5. Fast iteration: scratch file importing the module, `lake env lean scratch_x.lean` (~25 s). A full
   `lake build FormalRV.QParamSpec.Grover` is ~3 min.

## THE LANGUAGE WORK — AND THE REAL BLOCKER, WHICH IS NOT WHERE IT LOOKS

The design (owner's, and correct): **gadgets declare their register structure — qubit width,
CLASSICAL width, and named bands — and callers supply placement via `@map`.** The point is to make
formalization EASIER and wrong parametric programs unwritable, not to add ceremony.

### What is already there (do not rebuild it)
* `FormalRV/QParamSpec/Core/Syntax.lean`: `SGadgetDef.width : GExpr`; `SCirc.measure (q) (s : String)` — the
  classical record is a **NAME**; `SCirc.when_ (s : String)`; `SCirc.callG (g) (args) (m : SMap)`.
* `LANGUAGE.md:21-22,58` already specifies `measure q -> s` / `when s: b` with `s` a separate symbol.
* `FormalRV/QParamSpec/Core/Programs3.lean` ports all five programs onto the surface AND proves each elaborates
  to the frozen circuit ON THE NOSE (`elabCirc … = .ok FormalRV.QParamSpec.Programs.<p>`). **Those PORTS-EXACTLY
  theorems are the acceptance criterion. Never weaken one.**
* `FormalRV/QParamSpec/Core/Disjoint.lean` already DECIDES affine disjointness (`:257`, `:367`);
  `WireCensus.lean` already walks all 251 wire expressions.

### ★★★ THE BLOCKER, MEASURED AND CORRECTED — START HERE
The placement refactor fails, and **not for the reason it first appears**:
* The two-band map EXISTS — `MapExpr.gen` takes an arbitrary `GExpr` and `GExpr.sub` is truncated, so
  `i ↦ i + [i ≥ n]·(anc − n)` with `[i ≥ n] = (i − (n−1)) − (i − n)` is a closed form, verified by
  `rfl` at three points (`n=5, anc=8 ↦ [0,1,2,3,4,8,9,10]`).
* **`inlineS` applies a `gen` map by `GExpr.subst`, which does NO arithmetic.** The elaborated wire is
  the unreduced `0+(0-(n-1)-(0-n))·(anc-n)` where the frozen circuit has `0`. Values agree; SYNTAX
  does not; the `rfl` acceptance theorem fails.
* ⇒ **THE FIX IS A NORMALISER in the elaborator (constant folding / affine normalisation of wire
  expressions)** — not a new `MapExpr` constructor, and not named bands. ⚠ Named bands with per-band
  shifts hit the SAME wall (`subst` of `#i ↦ b+i` at a literal gives `b+0`, not `b`).
* ⚠ SECOND, INDEPENDENT: `affineOf` refuses `sub` unless both sides are `#i`-free
  (`Syntax.lean:582-604`), so it rejects the two-band map and `injectiveDischarge` returns `none` —
  disjointness becomes RESIDUAL. Normalising fixes the `rfl`; it does not restore that discharge.
Compiled evidence: `…\1c2de40f-…\scratchpad\grover_map_refactor_verified.lean` and the recon of
workflow `wf_b6bb265e-c5d`. `gen_fixing_two_literals_is_identity` is the precise statement.

### THE CLASSICAL REGISTER — the highest-value, least-blocked piece. DO THIS FIRST.
`Circ` collapses the record into the qubit index space and NOTHING distinguishes them:
`Circ.mz q = measure q q ⨾ cif q (X q)`; `Circ.wires (mz 2) = [2,2,2,2]`;
`Circ.wires (measure 0 9) = [0,9]` — the record is reported as a WIRE.
⚠ NOTE: the SCHEDULER is CORRECT — `measure 0 9 ⨾ cif 9 (X 5)` serialises (depth 2) and two
independent measurements do not (depth 1). Do not "fix" that.
What it costs today: `measAdder_R_space`'s "footprint exactly `[0,3n)`" quantifies over `Circ.wires`
and so counts records — right ONLY because `mz` aliases `c := q`; `W : Nat → VarEnv → Prop` cannot
say "these wires are qubits"; `measAdder_A` must be stated TWICE (A1 per-branch + A2 channel).
Target: `gadget release[q: 3, c: 1](r, t, a)` with `measure(a) → s[0]`, `s[0]` a gadget-LOCAL
classical register. Then `mz`'s aliasing is unrepresentable, `R_space` splits into two checkable
numbers, `A` becomes one clause, and quantum control over a classical value is a TYPE ERROR.

### ENFORCEMENT (`SYNTAX_PROPOSAL` §5) — "available" is not "enforced"
`Programs3` already declares a `width` on every gadget and STILL smuggles `anc`, so a convention will
not hold. Ship a CHECKER: a parameter is a PLACEMENT iff every occurrence sits in a WIRE position and
none in a loop bound, a compile-time predicate, or a rotation index. Then one guard where the five
programs are assembled:
`#guard allGadgets.all fun d => (placementParams d).isEmpty && !(widthMentionsPlacement d)`.
⚠ `posStride` must NOT be refused — it MULTIPLIES an index (layout), it is not a placement.
⚠ Do not ship the guard before the port: all five programs fail it today. ⚠ A refusal must be
ATTRIBUTABLE (name the parameter AND a witnessing occurrence) — `WF.lean:22`.
★ ACCEPTANCE, AS A NUMBER: re-count `hsep`/`hdim`/`hfit`/`hanc` in `GroverMcz.lean` (**27** today) and
`GroverIterate.lean` (**35** today). If they do not fall, the design did not pay — reconsider rather
than defend. `GroverDepth.lean`'s **0** is the control showing the metric is not vacuous.

## PER-EXERCISE

* **DJ — CLOSED 9/9.** `djSpecProved` is an INHABITED `GadgetSpec`. It is the TEMPLATE: mirror
  `djProg_elab_isGround` → `loopsRun_of_isGround` → `dj_lowers_holds` → the R column.
* **Grover — 4/6.** Open: `grover_A` (ONE commutation, §22 `proj_comm_uncompute`) and `grover_S`.
  For `S`: L3 is CLOSED (`GroverClosedForm.lean`), L1 is REDUCED (`GroverIterate.lean`), **L2 is NOT
  LANDED** — a verbatim copy of L2's recurrence sits in `GroverClosedForm`'s `L2Shim`; land L2 and
  delete the shim. L1's residual is `BandSpan` (TRUE; `Ex1.bandMat_on_zeros_norm` is its `x=0`
  instance). ⚠ `hDmid` AS STATED is UNSATISFIABLE by any ancilla-using gadget — proved
  (`mcz_masked_body_is_not_a_MidSpec`); `GroverDiffusion.lean` supplies the corrected
  `MidSpecOffBandZero` and `grover_iterate_mcz_forall_n`.
* **MeasAdder — 0 of 10 obligations discharged**, file green. ⚠ `measAdder_R_depth` is on `elabProg`
  while DJ's is on `pevalAt`, so **DJ's depth proof does NOT transfer**. `hLoopsLive` should be one
  line once `measAdderProg_elab_isGround` exists. ⚠ `toBaseCom_isSome_of_comReady_ctrlFree` will NOT
  apply (the X-basis release has a controlled PHASE); use Grover §11's `lower_ctrl_Rz` route.
* **Lookup — 4 of 10 residuals closed.** ⚠ `S` is **FALSE** for this program (the release measures the
  address bit), so `lookupSpec` can never be applied. The honest completion is the REFUTATION.
* **Shor — `N_refuted` reduced to ONE disjunct** (`shor_N_refuted_of_NF4`). ⚠ `R_holds` is FALSE.

## PREPARED, NOT APPLIED — a coordinated 2-file edit
The `ctrlFree` repair. `Norm.lean`'s `ctrlFree` returns `false` on EVERY `.ctrl`, but `toBaseCom` has
a dedicated `.ctrl q (.Rz t k)` arm that NEVER refuses. Add `| .ctrl _ (.Rz _ _) => true`. I verified
the fix compiles (the `ctrl` arm case; the loop arms are unchanged). ⚠ It FALSIFIES
`Grover.lean:1003` `ctrlFree_refuses_a_shape_the_lowering_always_accepts`, which must be rewritten
from a defect report into the landed repair in the same commit. Consumers are exactly `Norm.lean` and
`Grover.lean`; nothing else.

## WHAT NOT TO DO
* Don't hand-roll an instance-specific lemma family — 39 `n=2` lemmas were once written while
  `superOf`/`trace_superOf` sat imported and unused. Instance families cannot reach `∀n`.
* Don't build an operator layer when the framework can express the STATE (`|ψ⟩⟨ψ|` never needs to
  exist, only its ACTION on a `superOf`).
* Don't put a general rule in an Exercise spec file — that is how the depth models fragmented.
* Don't trust a difficulty estimate, including your own. **PROBE.**
* Don't quote a `Ripple`/depth/width lemma alone as evidence a schedule was analysed:
  `supportsOf = (opSupports …).getD []`, so `Ripple bound p [] = True` and a REFUSED walk satisfies
  it. Pair it with the `isSome` conjunct.
* Don't report an obligation closed until `lake build` says so and you have seen the
  `#verify_clean` ACCEPT for that exact name.
