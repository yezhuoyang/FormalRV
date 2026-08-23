# PROMPT FOR THE NEXT AGENT — Exercise suite, canonical path, semantics, spec design

## MISSION, IN PRIORITY ORDER

1. **Finish the five Exercises.** They are the deliverable.
2. **Use them to consolidate ONE canonical proof path, ONE semantics, and ONE spec design.** Every
   time an Exercise needs something the framework "lacks", that is evidence about the framework —
   fix it there, once, and let all five Exercises consume it. Do not solve it locally five times.

Read `.refactor/HANDOFF_2026-08-15.md` first, then this file. ⚠ **Both are CLAIMS. Verify before
relying on any of them** — this project's recorded failure mode is documents that assert more than
the tree contains.

---

## VERIFIED STATE (every number from `lake build`, not from an agent report)

| target | result |
|---|---|
| `FormalRV.QParamSpec.DJ` | **9 of 9 CLOSED**, 129 gates, EXIT=0 |
| `FormalRV.QParamSpec.Grover` | **3 of 6** — `W`, `R_count`, `N` — 217 gates, EXIT=0, 0 REJECT |
| `FormalRV.QParamSpec.MeasAdder` | **RED**, pre-existing (`:614` `rfl` fails; `measAdder_n_one_is_degenerate` REJECTS) |
| `FormalRV.QParamSpec.Lookup`, `FormalRV.QParamSpec.Shor` | build, obligations largely open |
| `FormalRV.QParam.DepthOne` | NEW this session, tracked, in `FormalRV/QParam.lean`, EXIT=0 |
| `lake build Exercise` | EXIT=1 — **only** MeasAdder |

⚠ `Ex5_CallCapture` and `ExD_CtrlEmbedIte` are red in the **inherited** working tree from an
in-flight `Circ.call` placement refactor (`.call _ _` → `.call _ _ _`). Not yours; they reference
none of the recent additions.

---

## NON-NEGOTIABLE RULES

- **ONE CANONICAL PATH.** Correctness: `Circ --elabAt--> ground Circ --toBaseCom--> BaseCom
  --c_eval--> Superoperator`. Resource: `Circ --pevalAt--> Circ --costSym/costSymN--> CostExpr`.
  Never add a semantics, evaluator, scheduler, depth function or spec system. If something is
  missing, **merge it into the canonical path**.
- **SPEC NORM W → S → A → R → N**, priority-ordered, every line present, all ∀-parametric. A missing
  line is a defect. `A` is never folded into `S`. `N` must name a config where the spec is FALSE.
- **No `sorry`. No `decide`/`native_decide` in theorems.** `rfl` on a computable closed term is fine.
- **Prove parametrically.** `#guard` is instantiation and is NEVER the claim.
- **Never weaken a spec to get green.** An ADDITIONAL theorem beside the unweakened obligation is
  fine; editing the obligation to fit the proof is not.

---

## ⚠⚠ TOOLING — THE SIGNALS LIE, IN FOUR DIFFERENT WAYS

1. **`lean_multi_attempt` FALSE-GREENS.** It overwrites the N−1 source lines below the target instead
   of inserting, and mangles multi-line snippets whose continuation lines are indented. A control
   `have bogus : (1:Nat) = 2 := rfl` was silently filled by `sorryAx` and reported **no error**.
   ⇒ Prefer `lean_run_code` (fresh compile, own imports). Always include a deliberate FAILING
   sentinel to prove the instrument is live. **Only `lake build` is ground truth.**
2. **The LSP serves STALE imports** — phantom "unknown identifier" and `sorryAx` REJECTs while
   `lake build <module>` is EXIT=0. Fix: insert a blank line into the `import` block, not a rebuild.
3. **A fast green is a CACHE REPLAY.** Wall-clock is the tell. Force re-elaboration before believing
   a gate count.
4. **Agent reports are unreliable.** In this session: one submission was truncated mid-tactic (4 of
   35 claimed declarations present), one claimed a capstone it had never elaborated, and two did not
   compile as delivered. **Build everything yourself before merging.**

---

## PER-EXERCISE: WHAT IS OPEN AND WHAT TO DO NEXT

### Grover — 3 of 6, closest to done

- **`grover_R_depth`** → ONE hypothesis. §21 `groverRdepthFixed_of_ripple` takes the ripple property
  of Grover's support list and yields BOTH conjuncts. §19 proved the layering walk and cost walk are
  one walk; §20 turned `Layering.lean:35`'s `#guard`-only header claim into a theorem. ⚠ The residual
  is TRUE, not a false spec — `(toffoliDepth, maxLayerWidth)` = `(0,0),(4,1),(8,1),(8,1)` at
  `(n,k)=(2,1),(3,1),(3,2),(4,1)`.
- **`grover_A`** → ONE commutation (§22 `proj_comm_uncompute`). ⚠ The blocker is **NOT** the phase
  kick — §22's `zeroAt_mcz_kick` proves it is DIAGONAL and preserves `ZeroAt` with no commutation
  hypothesis. The obstacle is the **AND chain**, whose `CCX` targets sit inside the band.
- **`grover_S`** → see the three-level design below. This is the big one.
- ⚠ `groverA` is VACUOUS at `n = 2` (`j < n−2` is `j < 0`). Content starts at `n ≥ 3`.

### MeasAdder — RED, fix first if you want the library green

`FormalRV/QParamSpec/MeasAdder.lean:614` `rfl` failure plus a `sorryAx` REJECT. Untouched this session.

### Lookup, Shor — largely open

⚠ `Lookup.lean:502-503` says "the ancilla at level `j` is SHARED by every subtree at that level" —
that reads like a tree, not a single wire, so `lookup_R_depth` likely inherits **Grover's exact**
ripple gap. Same class, unprobed. Reuse §21's `Layering.Serial` rather than inventing a third rule.

---

## ★ THE `grover_S` DESIGN (the owner's correction — do not drift from it)

I had scoped `S` as needing a new OPERATOR layer: rank-2 projector, `|ψ⟩⟨ψ|`, `2|ψ⟩⟨ψ| − I`, a
multiple-angle recurrence. **The owner rejected that**: *translate the mathematics into a CONCRETE
QUANTUM STATE specification that the existing framework already carries.*

`|ψ⟩⟨ψ|` **never has to exist as an object** — only its ACTION on a `superOf`, which is `μ` times the
uniform vector. Three levels:

- **L1 — CIRCUIT → STATE.** The ONLY place a circuit appears. One iterate maps
  `superOf dim S α F ↦ superOf dim S α' F`, SAME labels: oracle = sign flip at the marked label
  (DIAGONAL, already inside the `dRev` fragment); diffusion = inversion about the mean,
  `α' x = 2μ − α x`.
- **L2 — STATE → AMPLITUDES.** Unmarked amplitudes stay EQUAL ⇒ two reals `(a k, b k)`, a linear
  recurrence by induction on `k`. No circuits.
- **L3 — AMPLITUDES → CLOSED FORM.** `a k = sin((2k+1)θ)`. PURE Mathlib, zero quantum content; the
  induction step is `Real.sin_add`/`Real.cos_add`.

**Objects that already exist — instantiate, do not re-derive:**
`CircPairRail.superOf` (`:262`, arbitrary `Finset`, arbitrary amplitudes) · `CircBornRail.trace_superOf`
(`:137`, already imported by Grover) · `c_eval_finset_sum`, `c_eval_smul` (`Core/DensitySem`) ·
`Ex1_ParallelH` (**691 lines, ~80% of L1's H-band half, at abstract `dim/base/n`**:
`toBaseCom_unrollAsc_H` `:167` on the SAME `unrollAsc` shape `hBand_lowers_eq` produces,
`bandMat_on_zeros` `:426`, `hBandCom_makes_uniform` `:490`, `f_to_vec_bandAssign_inj` `:262` — which
is exactly `trace_superOf`'s only side condition). Grover does not import Ex1; **there is no cycle**.
`pad_u_hMatrix_sq` (`SkipIdEquivalences.lean:179`) gives H-band involutivity in ~12 lines.

**Known gaps in this plan, found by scoping — do not rediscover them:**
- `gN_recCell_pure` (Grover §15) is **diagonal-only** (`v * vᴴ`). The record band on a genuinely
  SUPERPOSED input has uncovered off-diagonal `outerOf` terms.
- The **projector-weighted** Born `Tr(P_s · superOf) = |α_s|²` is NOT stated; only the unweighted one.
- The real blocker is the **`mcz`/`andChain` ancilla straddle at abstract `n`** — the SAME atom as
  `grover_A`. Closing it serves both.

---

## ★★ THE CONSOLIDATION WORK (this is the second half of the mission)

### Canonical path — depth is merged, two items remain
`Layering` §5 is now the canonical all-gate ASAP depth; `FormalRV/QParam/DepthOne.lean` PROVES
`ExA.circDepth? = ExB.gateDepth = Layering.circDepth?` and `ExH.circDepth = (circDepth?).getD 0`.
- ⚠ **`ExE.circLayerDepth` is PROVED to DISAGREE** (`exE_disagrees_on_cif`: `some 3` vs `some 2` on
  one `measure ⨾ cif`). Its `cellsOf` emits a spurious cell per `.cif` and never refuses.
  **The merge for `ExE` is a DELETION, not a theorem.** Only `CertifyProbe` uses it outside `ExE`.
- ⚠ `ExI.ValidLayering`/`layerCount` is a FIFTH, relational model. Untouched.

### Semantics — one live design gap and one latent defect
- ⚠⚠ **`mcz` HAS NO SEMANTIC CONTRACT.** Nothing in the tree says what it COMPUTES. A gadget can be
  built, lowered and COSTED with no such theorem, because `GadgetSpec` imposes W/S/A/R/N on the
  top-level program and **nothing on its gadgets**. That is a DESIGN gap and it is the linchpin under
  both `grover_A` and `grover_S`. Suggested shape: a `GadgetContract` structure carried by the
  gadget (so it is proved once and reused by every caller), not a new field in every caller's spec.
- ⚠⚠ **`elab_inv` applies `Circ.reverse` WITHOUT checking `reverseOk`.** `Circ.reverse`
  (`GateLang.lean:1163`) leaves `.Rz`, `.call`, `.prim`, `.measure` **UNCHANGED**, and its own
  docstring says `reverseOk` is what makes it an inverse. So `.inv` over a phase-bearing body
  silently denotes a NON-inverse, and over a surviving `.call` denotes the FORWARD circuit.
  **LATENT, verified**: no shipped `.inv` carries a phase (Grover's wraps a CCX-only chain;
  `rowLoop2`/`rowLoop3Rev` contain zero `Rz`). Fix by giving `Circ.reverse` honest `.Rz`/`.call` arms.

### Spec design — three known violations
- ⚠ **`Norm.lean:38` says "`R` DOES NOT GO THROUGH `elabAt`, AND MUST NOT" — three of five exercises
  violate it.** `measAdder`, `grover`, `lookup` state depth on `elabAt`; only `dj` uses `pevalAt`.
  Decide which is right and make all five agree.
- ⚠ **`groverSpec` cannot be inhabited**: its `R_holds` takes the SYMBOLIC cost, which is false at
  `rknown := []` because `costSymN` is `none` on `.inv`. **The fix is in a comment at
  `GateLang.lean`'s `peval1` `.inv` arm**: resolve to `Circ.reverse` under `reverseOk`. ⚠ It needs
  `Circ.reverseOk` (`:894`) and `Circ.reverse` (`:1153`) MOVED ABOVE `peval1` (`:754`) first; it costs
  a whole-tree rebuild (~45 min) per iteration; and it FALSIFIES three claims that document the
  residual (`grover_symbolic_cost_is_blocked`, `Lookup.lean:765`, `Shor.lean:669`) which must be
  rewritten in the same pass. Land it together with the `elab_inv` fix — both need `reverseOk`.
- ⚠ `groverRdepth` lacked the `∃ sups` non-vacuity clause `dj_R_depth` has; `groverRdepthFixed` (§19)
  is the repaired version. **Propagate that shape to Lookup and MeasAdder.**
- ⚠ `Layering.lean:169-171`'s safety claim was UNSOUND and is now corrected in-file: the `sum = toff`
  check is bound-INVARIANT and cannot detect an inadequate `bound`.

---

## ⚠ UNMERGED, UNBUILT ARTIFACTS — treat as UNVERIFIED

Three workflows were still running at handoff. Their output sits in
`…\scratchpad\` as `L1_iterate.lean`, `L2_recurrence.lean`, `L3_closed_form.lean`,
`fix_mcz.lean`, `fix_diffusion.lean` (+`_fixed`), `fix_superof.lean`. **None has been built or
merged.** One reported four residuals, the first being `MZ = 1 − 2•(m * mᴴ)` for the real `mcz`.
Build each in a scratch module before believing any of it.

---

## WHAT NOT TO DO — each of these cost real time this session

- **Do not hand-roll an instance-specific lemma family.** `gN_k1_reads` was proved with ~39
  `n = 2`-specific lemmas while `superOf`/`trace_superOf`/`c_eval_finset_sum` sat ALREADY IMPORTED
  and unused (`grep -c superOf FormalRV/QParamSpec/Grover.lean` was `0`). Instance families **cannot reach
  `∀n`** — which is exactly where `grover_S` stalled. Before the SECOND lemma of a state family,
  grep the import closure for a parametric object and instantiate it.
- **Do not build a new operator layer** when the framework can express the STATE. See the L1/L2/L3
  design above.
- **Do not put a general rule in an `Exercise` spec file.** §21's ripple rule lives in `DepthOne`
  because that is how the depth models fragmented in the first place.
- **Do not trust a difficulty estimate, including your own.** Five in a row were wrong on this lane.
  PROBE — one small lemma settles in minutes what an estimate gets wrong.
- **Do not report an obligation as closed until `lake build` says so** and you have checked the
  `#verify_clean` line for that exact name.
