> ## ⚠ STATUS CORRECTION — appended after the work was done. READ THIS FIRST.
>
> This document was written BEFORE the tier-1/tier-2 work and its ordering is now wrong in three
> ways. Treat the plan below as history; treat this block as current.
>
> 1. **TIER 2 IS THE CRITICAL PATH, not an optional later tier.** `gUnloop3` cannot be faithfully
>    proved — the paper's pass-2 body needs a measurement record that only the feed-forward rail
>    provides — so the py:316 repair belongs to tier 2 and blocks tier-1 item 1.1 for that gadget.
> 2. **The concrete-layout `dSafe` witness route was called "one line"; it is not.** Reflection cost
>    is the PRODUCT OF LOOP TRIP COUNTS, so it fails at `smallD` and succeeds only at a small
>    instance. Shrink the instance; do not raise `maxRecDepth`.
> 3. **The spec work was missing from this plan entirely.** `G25Instance` had no layout vocabulary,
>    so no obligation could reach the circuit. That is now repaired (nine layout fields, each with a
>    refuting control, plus a vocabulary bridge) and five use-site side conditions became theorems.
>
> ## ⚠⚠⚠ py:316 — CORRECTED 2026-08-11 (second pass). READ THIS INSTEAD OF THE PARAGRAPH BELOW IT.
>
> **The divergence is ONE-way, and the repair is BIGGER than a guard edit.** Both halves of the
> previous note were wrong in opposite directions.
>
> 1. **NOT four-way.** A line-by-line diff of py:277-295 against py:302-321 shows the two pass
>    bodies are statement-for-statement identical except for the stack pop (py:305), the table
>    identity (py:280 vs py:306, py:295 vs py:321) — both of which the caller's `tOff`/`ventOff`
>    already carry, which was repair P5 — and **the guard**. So the guard is the only unmodelled
>    difference.
> 2. **But the guard is UNREPRESENTABLE at the current layout, not merely untranscribed.** The
>    claim *"`phase_wrap` is already on an absolute wire, `Gidney2025Direct.lean:900-903`"* is
>    FALSE. py:202 pushes a PAIR, `(phase_wrap, table.vent)`; the `:900-903` hoist made the
>    **`table.vent`** mask absolute (band `helpBase + 3k`). The **wrap bit** is written by
>    `gidneyModAddBack`'s closing `mz` to slot `3(ell+1)+2`, and `Circ.embed` does not shift
>    classical slots, so every caller writes that ONE slot.
>
> **Measured** (`Gidney2025Direct.lean` §6/P6a–P6d, two parameter points, attributable):
>
> | | (2,4,2,5) | (3,5,3,8) |
> |---|---|---|
> | `gLoop3Step` writes slot `3(ell+1)+2` | 1 | 1 |
> | `gLoop3` total | 4 = (W3a−2)·W3b | 9 |
> | `gUnloop3Step` | 2 | 2 |
> | `gUnloop3` total | 16 = 4(W3a−2)W3b | 36 |
> | wrap slot ∈ hoisted vent band? | **false** | — |
>
> ⇒ Bracketing the `cif` with a read of that slot computes `npw ⊕ npw = 0` — an ALWAYS-FALSE guard,
> i.e. the phase correction DELETED. **Strictly worse than the current wrong-but-firing guard.**
> A faithful py:316 needs `(W3a−2)·W3b` record slots surviving loop3 → unloop3, i.e. a **layout
> change**: grow `layoutD`, thread a phase-wrap slot through `gLoop3Step`/`gLoop3`/`gUnloop3Step`/
> `gUnloop3`, and select the pass with `Circ.ite`. Blast radius measured: ~26 explicit call sites in
> 11 files, plus the `Spec`/`Layout`/`Cost`/`Certified` ledgers.
>
> **Status: NOT DONE, deliberately.** The divergence is now machine-enforced by P6a–P6d rather than
> recorded in prose, so it cannot decay and cannot be "repaired" wrongly without the build noticing.

# Gidney-2025 — the assertion backbone, STRATIFIED

**Goal (user's words):** *"first fix the backbone of the entire proof, then start actually proving
this backbone."* This document is the backbone: the list of `Prop`s that must exist, on which rail,
with the ingredients that already exist for each. **Writing the statements is the deliverable; the
proofs come after.**

Measured 2026-08-11 against a green root build (15114 ACCEPTS, 0 REJECTS, 0 errors, 0 `sorry`).
Every citation was read. Docstrings and `.md` files in this repo are CLAIMS — this one included.

---

## 0. THE DECISION: STRATIFIED

Two tiers, and **tier 2 does not block tier 1**.

* **TIER 1** — everything statable on the rails that exist today: arithmetic/permutation facts on
  basis states, plus the one superposition instantiation. 12 of the 25 holes need no new form.
* **TIER 2** — feed-forward: outcome-conditioned phase. Needs one genuinely new predicate *form*.
  6 holes. Deferred, not abandoned.

---

## 1. THE RAIL RULE — read this before writing any statement

⚠ **The single most expensive mistake available here is putting a value theorem on the wrong rail.**

`Inline.lean:2713-2716`, from compiled evidence (`#guard`, `:2744-2757`):

> nine gadgets are `H`-free as bodies and acquire an `H` once inlined —
> `gLoop1  gLoop3Step  gLoop3  gLoop4Step  gLoop4  gUnloop3Step  gUnloop3  lookupPP  ventPhaseup`
> … So **`gLoop1`–`gLoop4` and `gUnloop3` — the paper's core per-prime loops — are NOT faithfully
> described by `Circ.denote`.** ⇒ No `denote`-level value theorem may be attempted for those nine.

`Circ.denote` sends `H` and `Rz` to the identity — proved `rfl`, `CircuitLiftBoundary.lean` §1 —
and cannot tell `H q ⨾ measure q c` from `measure q c` (`denote_cannot_see_H_before_measure`).
A `denote` theorem about an H-acquiring gadget is a **true theorem about a different circuit**.

`CircuitLiftBoundary.lean` §3 pins the other side by `#guard`: `gLoop2`, `gUnloop2`, `gLoop2Step`,
`gUnloop2Step` are **absent** from the nine.

| gadget | value rail | why |
|---|---|---|
| `gLoop2`, `gUnloop2` (+ their Steps) | **`Circ.denote`** | proved absent from the nine |
| `gLoop1`, `gLoop3`, `gLoop4`, `gUnloop3` (+ Steps), `lookupPP`, `ventPhaseup` | **`dSem`** (never `denote`) | proved H-acquiring |
| leaf adder cells, cascades, loads | `Circ.applyNat` / `c_eval` as today | already in production |

**Corollary.** Four of the six loops must have their arithmetic stated as

```lean
∀ q < bound,  dSem aenv off (gLoop3On …) env f (base + q)
                = adder_input_F n 0 (pyLoop3 … (decode f)) q
```

— `dSem` on the left, the existing decoder layer on the right. That decoder layer
(`adder_input_F` stride-3 interleaving, `funbool_to_nat`, the `layoutD` bases `expBase`/`dlogBase`/
`accBase`/`resBase`/`helpBase`/`addrBase`/`ppBase`) is **rail-agnostic and already built** — it does
not care where the bits came from. Only the transfer function on the left changes.

---

## 2. TIER 1 — ordered, with ingredients

### 1.0 The one-line win — do this first

**`gApproxModexp`'s ∀-width superposition channel.** `CircPairFragment.forRange_H_then_dFrag`
(`:626`) is exactly the "H band, then `dFrag` tail" shape, and `DensityParametric.gApproxModexp_splits`
(`:4373`) already establishes that shape at the frozen program **by `rfl`**. This is an
instantiation, not a proof. It also retires a documentation defect: `MainTheorem.lean:20` already
advertises this lemma as "stated on the frozen syntax".

### 1.1 The five loops

| gadget | rail | statement to write | already proved |
|---|---|---|---|
| `gUnloop2` | `denote` | compose the three existing pieces into one fold-level theorem | step spec `Unloop2/Core.lean:994`; model inverse `Unloop2/Inverse.lean:231`; fold shape `Unloop2/CircuitBridge.lean:104` (`denote_gUnloop2_fold_at_program_args`) |
| `gLoop3` | **`dSem`** | `dSem (gLoop3On …) ⟶ pyLoop3` at the shipped call site | model side **done ∀-width**: `Loop3/Value.lean:281` `pyLoop3_correct` |
| `gLoop4` | **`dSem`** | `dSem (gLoop4On …) ⟶ pyLoop4` | model exactness done: `Loop4/Modulus.lean` `pyLoop4_eq_sum` / `pyLoop4_exact_of_capacity`. ⚠ also has **no layout `Cfg`/`Valid` at all** — add one |
| `gLoop1` | **`dSem`** | `dSem (gLoop1On …) ⟶ pyLoop1` | model side `Loop1/Value.lean` (`delta1_telescopes`, `pyLoop1_sum`). ⚠ the existing prefix theorems are **de-scoped by the repo** (`Inline.lean:1709/1716/1728` — the prefix output is measured away); do NOT reuse them as the spec |
| `gUnloop3` | **`dSem`** | a **non-vacuous** statement — one that does not read the band `mzDescending` forces to 0 | ⚠ current `#guard` (`Gidney2025Direct.lean:2595`) is self-declared vacuous (`:2583-2591`) |

⚠ **`gUnloop2`'s existing guard must be replaced**, not kept: `Gidney2025Direct.lean:2004` uses a
5% tolerance and passes with up to 12/256 inputs wrong.

### 1.2 Cheap leaf holes — all ingredients proved, only transport missing

1. **`gidneyCompareRaw`** — *the flag wire `3n+2` is set exactly when `a + b ≥ 2ⁿ`, ancillas clean.*
   Shape `rfl` `DensityParametric.lean:2048` + `carry_idx i = 3i+2` (`RippleCarryAdderDef.lean:46`)
   + `gidneyForward_channel_computes_carries` (`DensityGadgets.lean:198`).
2. **`gidneyModAddSub`** — *the `(bits+1)` band goes to `(v + c) mod 2^(bits+1)`; top wire is the
   borrow bit.* `modAddSubOn_shape` (`:1311`, `rfl`) reduces to `addNoCarryOn (bits+1)`, value spec
   proved at `Inline.lean:3198`.
3. **`gidneyModAddBack`** — *conditionally add `p` back iff the wrap bit is 1, then release the flag
   in the X basis leaving it clean.* `modAddBackOn_shape` (`:1419`, `rfl`) exhibits the composition;
   `conditionalAddPNC` has a proved ∀-width conditional value equation (`Inline.lean:3409`).
4. **`gUnloop3Step` / `gLoop3Step` / `gLoop4Step` bracket** — *`gUnloop3Step` is the exact inverse of
   `gLoop3Step`.* The copy/uncopy-bracket identity channel exists ∀-layout (`DensityValue.lean:570`)
   and `gLoop3Step_factors` (`:1501`) exhibits the bracket by `rfl`. **One lemma covers all three.**

### 1.3 Clause-level one-liners

* **`gidneyMeasReverse`** — compose `MeasuredAdderDef.lean:280` (`_rt`) and `:345` (`_carry_clear`)
  through `Inline.lean:2679`. Grep confirms neither is applied to the `Circ`-level gadget. One line.
* **`gidneyInterior` / `gidneyLast`** — add `_computes` mirroring `gidneyFirst_computes`
  (`StraightLineLeafSemantics.lean:221`); `straightLine_channel_computes` already exists.
* **`maskedPhaseFlips`** — add the missing `envD.find "maskedPhaseFlips"` `rfl` anchor. ⚠ the
  anti-vacuity theorems are about a **different** `mpfBody` — bridge or delete them.
* **`powerProductRelease`** — discharge the clearing half (`LookupValue.lean:526-548`).
* **`mzDescending`** — the *reset* half only in tier 1. `mzDescendingBody_records_last`
  (`Inline.lean:1344`) is about a single `Circ.mz`, not the gadget: **as it stands a plain reset
  satisfies everything proved.** The *record* clause is tier 2.

### 1.4 Accounting repairs (not proofs — deletions and restatements)

* `G25Assumptions` (`MainTheorem.lean:87`) — its one field `hQuantum` is **proved unconditionally
  187 lines below** at `:274`. Delete the structure or replace the field with something unproved.
* `MainTheorem.lean:110-115` — "the Born bridge cannot be written down in this development at all…
  a missing DEFINITION" is **stale**. `CircBornRail.outcomeProb` (`:49`) is a real definition over
  exactly `c_eval`'s output. The accurate version is `L3_PPM.lean:277`: it has no *consumer*.
* `MainTheorem.lean:280-282` §4 verdict — "computes what the paper says it computes … for arbitrary
  superposed inputs" is an overclaim; its two halves are different theorems on different semantics.
  The block at `:288-307` is accurate; keep that one.
* `Loop4/Modulus.lean:22/:30/:95` cite `G25Instance.hTruncIsM`, a field that does not exist
  (`InstanceSpec.lean:49-73`); the field that landed is `hMfits`.

---

## 3. TIER 2 — feed-forward (deferred, separable)

**Why no existing rail can even STATE these.** `Circ.toBaseCom`'s measure arm discards the classical
slot — `GateLangLower.lean:78` is literally `| .measure q _, env, off => some (Com.meas (off + q.eval …) …)`.
`HTriple`'s assertion type `DensityMat dim → Prop` has no classical slot. `applyNat` sends `cif` to
the identity (`GateLang.lean:246`). `denote` sees `cif` but erases `H`/`Rz`.

**What already exists — further along than expected.** `toBaseComFF`
(`Semantics/BaseCom/CircBaseComFF.lean:97`) takes a `recBase` and copies each outcome onto a record
wire that `Circ.embed` cannot shift. And the **top level already lowers through it**:
`DensityFF.lean` `gShor_expand_lowersFF` (`:62`) and `gApproxModexp_expand_lowersFF` (`:69`), both
`#verify_clean`.

**What is missing**, in the file's own words: it is *existence-only, with no channel equation and no
wire conditions* — "a faithful record band needs `recBase` disjoint from the computational band and
record wires starting in `|0⟩`. Nothing here assumes or discharges either."

**The three pieces to build, in order:**

1. `HTripleFF` — the same definition with `toBaseComFF`. The `skip`/`seq`/`conseq` rules use only
   `c_eval_useq` and lowering composition, so they **re-prove verbatim** from `HoareDensity.lean`.
2. The record-band side conditions (`recBase` disjointness + `|0⟩` init) as a discharged predicate.
3. **Record-indexed assertions** `P : (Nat → Bool) → DensityMat dim → Prop`, so a postcondition can
   say *"conditioned on record `m`, the phase is `(−1)^{f(m)}`"*. **This is the only genuinely new
   predicate form in the whole plan.**

> ## ✅ 2026-08-11 — ITEM 3 IS BUILT, AND `ventCorrectAt` IS CLOSED AT PAIR STRENGTH
>
> The form landed as an EQUATION with a named coefficient rather than a `Prop`-valued assertion,
> which is stronger. 13 theorems in `Semantics/Pair/CircPairRail.lean`, all `#verify_clean`:
>
> * `embedU_Rz_pair` — **the leaf that did not exist.** Every phase rule in the stack quantified
>   its coefficient existentially (`dPhase_pair` gives `∃ ω`; `IsPair` gives `∃ κ` constrained only
>   on the diagonal, so `κ ≡ 0` off-diagonal satisfies it). `embedU_X_pair` was the PERMUTATION
>   leaf; the SCALED one was missing, and that is what blocked the whole tier.
> * `ventCell_pair` — one `cif m (Z t)` cell, coefficient `ventCellKappa` named.
> * `ventChain_pair` / `ventCorrectAt_pair` — the `foldl`-of-`useq` chain multiplies the per-cell
>   coefficients, giving the whole band as `∏_{b<width} ventCellKappa`.
> * FIVE controls, including **`ventChain_squares_to_one`** (`Z² = I`) — which a statement whose
>   coefficient saturated instead of multiplying would fail while passing the others.
>
> ⚠ Note `dPhase` has NO `.cif` arm (`CircMzFragment.lean:221-228`), so `ventCorrectAt` is not a
> phase network and `dPhase_pair` cannot be applied to it whole. It applies to the `Z` inside each
> guard; `cif_pair_channel` lifts across the guard. That is the route taken.
>
> * `ventCellCirc_toBaseCom` / `ventLoop_toBaseCom` / **`ventLoop_pair`** — the `Circ` SYNTAX lowers
>   to that chain (via `toBaseCom_forRange_foldl_mem`), so the phase claim is about the gadget's own
>   `forRange`, not a hand-built `BaseCom`.
>
> ✅ **And the `envD` anchor landed** — `ShippedGadgetSuperposition.lean` §N, which already imports
> and opens both layers: `ventCorrectAtBody` (quoted from `envD`),
> `ventCorrectAtBody_is_the_vent_loop` (`rfl`), `ventCorrectAtBody_is_not_skip` (⚠ anti-vacuity —
> `headD Circ.skip` would silently make every theorem above about the EMPTY circuit), and
> `ventCorrectAtBody_pair`. So the phase claim is about the quoted shipped gadget.
>
> ⚠ **What this does and does not settle.** It gives the EXACT channel action on basis-pair blocks
> with a NAMED coefficient — what `PairChan`'s existential `κ` never gave. It does **not** show the
> vent CANCELS the deferred phases the paper needs; that is a composition claim against loop3's
> release, and the `SignedGradedDischarge` ledger note below still stands for it.

**Tier-2 holes:** `ventCorrectAt`, `ventPhaseup`, `gidneyCompare` (phase half), `gradKickbackC`,
`gQftStage`/`gQftMeasure`, `gLoop4Step`'s `cif` limb, `mzDescending`'s record clause, `gShor`'s
outcome distribution.

⚠ Two tier-2 traps already recorded: `SignedGradedDischarge.lean`'s tier ledger reports
`ventCorrectAt` **closed** — it is not; the abstract vent model (`SignedDeferredVent.lean:92`, eq
(★) `:106`, cancellation `:118`) has never been instantiated at this circuit, its only witness
(`:176`) is a synthetic `SMap`. And `ventPhaseup` has **no Lean `Prop` at all** — its three owed
obligations are named in prose at `FrozenGadgetAnchors.lean:115-131`. That is the one gadget where a
spec must be **written**, not merely proved.

---

## 4. THE DERIVE-THEN-PROVE LOOP

The numerical infrastructure to do this already exists and is pointed at the hardest holes.

1. **Derive** the candidate assertion numerically, driven by an S-expression export of the
   **shipped, instantiated** `Circ` — never a hand transcription.
   * `.recycle_design/validate_g25_vent_phase.py` (58 KB) carries a **full exact state vector** and
     checks **C1** phase cleanliness after the vents discharge, **C2** every X-basis outcome
     distribution exactly uniform, **C3** value. **This is already the oracle for `ventCorrectAt`
     and `ventPhaseup`.**
   * `.recycle_design/validate_gadgets_channel.py` (831 lines) is the export precedent:
     `Circ.instantiate <env> <aenv> 200000` dumped as a fully parenthesised S-expression that
     **preserves `cif`/`ctrl` scope**, with `(CALL …)`/`(PRIM …)` asserted absent so under-fuelling
     cannot be silent. ⚠ Do NOT simulate `GidneyWeld.flatC`'s flat `List Instr` — `cifOn`/`ctrlOn`
     are bare markers with no closing delimiter, so you would simulate a different circuit. This is
     also the only simulator here that models feed-forward with a real classical register.
2. **Attribute it.** Add a named `--break` that deletes exactly the mechanism the assertion is
   about, and confirm the check goes red. `validate_g25_vent_phase.py --list-breaks` is the model:
   `no-loop1-vent`, `no-loop4-vent`, `no-unloop3-vent`, `no-loop3c-mxfix`, `no-unloop3-tail-z`.
   **A check no break can fail is not a check** — this is how `ventCorrectAt` shipped as an exact
   identity past 53 guards.
3. **Pin it in Lean** as a `#guard` on `runOn`/`runAt`/`applyNat` at the smallest parameter point
   that keeps the break attributable, so the build enforces it.
4. **State it as a `Prop`** on the rail §1 assigns.

**Do not use `ftq_vm/` for this.** It is a resource/scheduling/QEC VM; it carries no amplitudes and
cannot see a phase. Right tool for the cost and surgery columns only.

---

## 5. TRAPS SPECIFIC TO THIS WORK

* **`gXOn_pair_channel` and `gXOn_triple` are ONE fact, not two rails.** Both are one-line generic
  derivations from the same `gXOn_dFrag` via `dFrag_pair_channel` / `htriple_of_dFrag`
  (`GadgetTriples.lean:58`), and the HTriple's postcondition literally names `dSem` of the same
  circuit. Do not count them as spec coverage.
* **`PairChan` is not a spec.** `IsPair` (`CircPairFragment.lean:59-61`) existentially quantifies
  `κ` with only `κ f f = 1`; `κ ≡ 0` off-diagonal (total dephasing) satisfies it. Making it a spec
  means replacing `∃κ` with a **named** κ and saying what it equals — a change of statement, not of
  language. The leaf values are already proved (`mzChan_pair`, `mxChanX_pair` give `κ = [f j = g j]`)
  and `isPair_useq` composes them multiplicatively; the information exists and is discarded.
* **`dSem` erases `Rz` AND `CZ`** — `DensityParametric.lean:4403`, `:4408`, both `rfl`. Any phase
  repair routed through the `dSem` channel column, the `HTriple` instances, or `PairChan`-over-`dSem`
  **restates nothing**. That is a proof the rail is wrong, not an obstacle to work around.
* **`set_option autoImplicit false`** at the top of every new file — without it an unopened
  identifier becomes a silently ∀-quantified variable and the theorem is vacuous while
  `#verify_clean` still passes.
* **`decide`/`native_decide` banned in theorem proofs**; `#guard` is fine.
* **Build discipline:** never two `lake build`s at once; always `LEAN_NUM_THREADS=2`; never pipe a
  build through `head`.
* **`git add` every new file.** Untracked-but-imported files have broken this repo before, and
  `ftq_vm/backend/factory_geometry.py` is untracked-and-module-scope-imported **right now**
  (`system_params.py:59`), so a fresh clone cannot construct any VM preset.

---

## 6. WHAT TIER 1 BUYS, STATED HONESTLY

Completing tier 1 gives a composed, ∀-width proof that the frozen program computes the paper's
modular arithmetic **on basis inputs**, with every stage's arithmetic on a rail that composes via
`htriple_seq` / `htriple_forRange`, plus the whole-program superposition *channel shape*.

It does **not** give coherence. The interference the algorithm depends on lives in the off-diagonal
κ and in the outcome-conditioned phases, and those are tier 2. Tier 1 should not be described as
"the circuit is verified" — the accurate phrase is **"the circuit computes the right arithmetic on
basis states, at every width, composed."**
