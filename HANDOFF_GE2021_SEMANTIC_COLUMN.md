# HANDOFF — GE2021 semantic correctness at the LOGICAL level

**Session of 2026-07-31.** Root `lake build` green (10045 jobs, zero errors), `check_layering` /
`check_closure` / `check_claims` all exit 0, everything staged and **uncommitted**.

⚠ **This document was rewritten after an adversarial audit refuted five of its six previous headline
claims.** The audit is reproducible: `.claude/…/workflows/scripts/session-claims-audit-*.js`. Its two
most serious findings were independently re-verified against the sources before being acted on. Read
§0's satisfiability rule and §3 before trusting anything else here.

---

## 0. The goal, and the rules that constrain it

Fully formalise the **semantic correctness** of the *already-frozen* Gidney–Ekerå 2021 Shor spec, at
the **logical** level (QEC is out of scope).

Design principles, all load-bearing:

1. **Clear abstraction boundary.** Obligations stated where they belong, discharged where the
   information lives. `FormalRV/Contract/` is the generic obligation⟂proof vocabulary.
2. **Clear separation of proof obligation.** Prefer one *named* obligation over five scattered ones
   (`PhaseWiresOffOutput` is the model).
3. **Every proof must go through the AST program.** A theorem about a locally-defined lookalike is
   worthless unless an `rfl` anchor ties it to `gidneyGadgets` / `ge2021Gadgets`.
4. **No cheating.** `#guard` is an evaluator check. `#verify_clean` gates *axioms only* — it cannot
   see vacuity or a wrong-object theorem. `decide` at one configuration is not a ∀-theorem.

### The rail rule — the single most important fact in this development

| rail | H-faithful? | use |
|---|---|---|
| `Circ.applyNat`, `Circ.denote` | **NO** — send `.H`/`.Rz`/`.ctrl` to the IDENTITY | classical action only |
| `Circ.toGate?` / `toEGate` | **NO** — reversible fragment; `toEGate` models measurement *classically* via `mz` | cost, wiring |
| `Circ.toBaseCom` + `BaseCom.c_eval` | **YES** — genuine density channel | **any claim about a gadget containing H or measurement** |

### ⚠ The second rule, added this session — the **satisfiability rule**

**A hypothesis `∀ k, wire k < dim` where `wire` grows in `k` is UNSATISFIABLE.** Take `k := dim`. The
theorem verifies clean, passes `#verify_clean`, and proves nothing.

This has now happened **three times** in this column: `∀ ctrl, ctrl < dim` (retracted last session);
`ppRelease`'s `∀ m, … < dim` (§1a); and `chain_composes`' `… = some C` on a term that is `none` at
every parameter (§1b). A "the loop is non-empty" control does **not** catch it — the loop range was
never what was empty.

⇒ **Every theorem whose hypothesis asserts a bound, or asserts something is `some`, must ship an
inhabitation witness in the same file.** `phaseWiresOffOutput_is_inhabited`,
`ppRelease_layer_hypotheses_inhabited`, `ppRelease_sweep_hypotheses_inhabited` and
`unlookup_leg_lowers_at_shipped` are the pattern.

---

## 1. What this session FIXED (three shipped defects)

### 1a. Three vacuous theorems in `PhaseLayerSemantics` §6/§7/§8 — REPAIRED

`ppRelease_layer_channel`, `ppRelease_sweep_channel`, `ppRelease_full_channel` took
`hlo : ∀ m, ppCzLoAt … m < dim`, and `ppCzLoAt … m = off + ppBase + 1 + m` grows in `m`. All three
proved nothing. The headline "`powerProductRelease`'s COMPLETE CHANNEL" was empty.

* **Structural fix:** `FoldAlgebra.forRange_blockProd_congr_of_lt` and
  `forRangeDown_blockProd_congr_of_lt` — the cell hypothesis is quantified over the loop's **own**
  index range, which is all the fold can consult (`foldl_toBaseCom_of_mem`). §4's unbounded rungs are
  kept; they are simply the wrong tool when a wire bound grows with the index.
* **Negative control:** `FoldAlgebra.no_universal_growing_wire_bound` — the old hypothesis shape is
  refutable outright, so the defect class cannot recur silently.
* **Inhabitation:** both new witnesses use the frozen program's own window-0 numerals.

### 1b. `LookupAddChain.chain_composes` — RETRACTED (was vacuous)

Its `hC` asserted `(instantiate genv aenv 1 env unlookupFactor).toBaseCom … = some C`.
`ge2021Unlookup`'s body has four unconditional `Circ.call` factors; `toBaseCom`'s `.call` arm is
`none` (`GateLangLower.lean:148`) and `.seq` propagates it. **Unsatisfiable at every parameter.**

Deleted rather than restated: it was a verbatim specialisation of `LeafBridge.toBaseCom_seq3_c_equiv`,
which is stated for three arbitrary circuits and has satisfiable hypotheses. Replaced by
`unlookup_leg_never_lowers_at_fuel_one` (`rfl`), which fires if anyone reintroduces it.

Also corrected there: `read_leg_lowers` / `add_leg_lowers` / `unlookup_leg_lowers` are renamed
`*_leg_beta_steps`. They are instances of `beta_call_instantiate_toBaseCom` — an **equality between two
`Option` values**, asserting neither side is `some`. The unlookup one had both sides `none`, so a
theorem titled "THE UNLOOKUP LEG LOWERS" asserted the opposite of what it proved.

### 1c. `LibraryTripwire`'s two stale notes — CORRECTED

* Its header said the repoint tripwire "is NOT supplied here". **§2 of the same file supplies it**
  (`progLive_is_the_reader_gLaRunwayAt_calls`). The stale sentence was carried into the previous
  handoff as a blocker and cost a session's planning.
* `both_readers_are_in_the_library` claimed "the repoint is a one-word change, not a redesign". It is
  a **column migration** — see §4 item 6.

---

## 2. What this session ADDED

**`LookupAddChain.unlookup_leg_lowers_at_shipped`** — the frozen `ge2021Unlookup`, fully instantiated
at the shipped window-0 numerals, **has a genuine `BaseCom` channel** (`isSome = true`, by `rfl`).
With `gLaRunwayAt_is_the_chain` (`rfl`) this is the first density-rail statement about the frozen
program's third factor. Shipped with two non-degeneracy controls: the expansion emits wires, and it is
call-free (which is *why* it lowers).

**Why the fuel matters, and it is not what the retracted prose said:** `Circ.instantiate` spends one
unit per **structural layer**, not per call — its `.seq` arm recurses at the already-decremented fuel
(`GateLang.lean:1178`). "Fuel 2 steps a `seq` into its two halves at fuel 1" is false for a
right-nested chain. Depth, not callee count, sets the fuel.

**⚠ SCOPE:** one configuration, by kernel evaluation. Not a ∀-theorem. See §4 item 1.

---

## 3. What is CLOSED — corrected wording

| result | what it actually says |
|---|---|
| `beta_call_instantiate_toBaseCom` | one-step β-rule at **fuel literally 1**, needing `hd : genv.find n = some d`. Closes the `.call` blocker for **leaf** callees only (verified at `powerProduct`). Every composite gadget still lowers to `none` after one step. |
| `gLaRunwayAt_is_the_chain`, `ge2021Unlookup_shape` | genuine `rfl` anchors to the frozen library. Both solid. |
| `OuterToSuperposition.outer_to_superposition` | correct bilinearity lift, no hidden hypotheses. Genuinely reusable across the `_outer` family. |
| `MeasuredAdderSuperposition.gidneyAdderMeasuredPhys_superposition` | **real and non-vacuous** — the physical measured adder on arbitrary superpositions, all coherences preserved. |
| `ModMulSuperposition.cGcMulPhys_superposition` | **real and non-vacuous** — the controlled modular multiplier, ditto. Survived a targeted vacuity hunt. |
| `czProduct_meets_all_three`, `sweep_defers_for_cz_product` | genuine induction; discharges `hUproj`/`hUH`/`hUX` for an **abstract** `npar` family. See §4 item 2 for what it is *not*. |
| 14 frozen gadgets | carry a density-rail statement with an `rfl` anchor. Nine have an unconditional gadget-level channel. |

### ⚠ `AdderWeldObstruction.no_weld_exists` — DOWNGRADED

It does **not** prove "no weld exists between the frozen measured adder and
`gidneyAdderMeasuredPhys`". Neither adder is in the module's import closure (its entire import list is
`MeasuredANDNUncompute` + `ProofGate`); both appear only in prose. What it proves: a Z-measurement
**node** `Com.meas c A B` and the X-basis release **primitive** `measANDNUncompute` are different
channels on the off-diagonal input `|br1⟩⟨br2|`. That is real, non-vacuous, correctly railed, and
strong evidence — but a node-level difference does not refute a whole-circuit weld without a
composition argument, and reachability of the disagreeing pair at the frozen fire point is not shown.

⇒ **"The measured-adder gap can only be closed by changing the program" is NOT established.** Treat as
strongly indicated, pending an anchored whole-circuit statement.

---

## 3b. CLOSED LATER THE SAME SESSION (after a second, deeper recon)

A second adversarial recon pass over the four open items found that **two of them were largely
already built**, and closed a third. This is now the *sixth* "blocker that was a missing sentence"
in three sessions. Grep before building.

### 3b.1 ★★★★★ The ∀-parameter density-rail lowering — CLOSED (`GE2021/LiveEnvLowering.lean`)

`CircBaseComBridge` **already contained** `lowerReady` (`:375`), `lowerReady_sound` (`:409`),
`lowerReadyUC`, `lowerReadyUC_instantiate`, `lowerReady_of_lowerReadyUC`, and the assembled
`instantiated_program_lowers` (`:886`). It had **zero call sites**, blocked on
`hlib : ∀ d ∈ genv, lowerReadyUC d.body = true` being false on `GE2021Paper.env`.

Measured: **exactly 2 of 124 gadgets fail** — `cosetPrep` and `perPrimeBody` — and **neither is
reachable** from `gLaRunwayAt`, `ge2021Unlookup`, or `ge2021FullShor`.

⇒ `live_instantiated_lowers` now fires at **∀ dim, ∀ aenv, ∀ fuel, ∀ env, ∀ off, ∀ c**, with `hlib`
discharged by `List.mem_filter`. Shipped with `dropped_gadgets_are_exactly_two` (a monotone baseline:
a third offender breaks the build), `genvLive_agrees_on_the_unlookup_leg` (the drop is invisible on
the live path, by `rfl`), and `shipped_unlookup_leg_lowers_via_the_rule` (the general rule and the
evaluated instance agree). **Only `hcall` — "this fuel sufficed" — stays per-configuration, and it is
a decidable syntactic fact.**

### 3b.2 ★★★★★ `PhaseWiresOffOutput` — CLOSED (`Unlookup/PhaseSeparation.lean`)

`phaseWiresOffOutput_of_blocks` discharges it from block separation for an **arbitrary** `czA/czB/nCZ`
— so it survives whatever flattening the anchor eventually chooses. `flattened_cz_in_blocks` derives
the widths `2^kL` / `2^kH` at every width from `Nat.div_lt_of_lt_mul` / `Nat.mod_lt`, and
`ppSet_mem_of_lt` ties them to `powerProduct`'s own certified footprint. `shipped_phaseWiresOffOutput`
instantiates at the frozen numerals. With an **attributable** negative control
(`phaseWiresOffOutput_fails_when_word_meets_the_block` names the clause it breaks) and a
non-vacuity check (5 distinct wires, 8 CZs each).

### 3b.3 ★★★★ The `maskedPhaseFlips` arity gap — algebra CLOSED (`PhaseLayerSemantics` §14)

`sweep_defers_for_cz_product` is about an unconditional `npar`; the frozen gadget's cells are
`ite … CZ … skip`. Rather than enumerate the table-set cells (which needs a bijection onto a
table-dependent subset and moves the condition out of where the gadget puts it), the **algebra was
made mask-tolerant**: `czProductMasked_meets_all_three` and `sweep_defers_for_masked_cz_product` take
`if msk k i then CZ … else SKIP`. Cost: one `by_cases` — a `SKIP` factor commutes with everything.
**The hypothesis list is unchanged**, so §3b.2 discharges this one too.

### 3b.5 ★★★★★ The `blockProd` → `npar` bridge — CLOSED (`FoldAlgebra` §5b)

The four generic links from a conditional, doubly-nested `blockProd` to `Com.embedU (npar …)`:

* `blockProd_append` — the product splits along `++` (`blockProd_snoc` is the `[x]` case)
* `blockProd_map` — reindexing along a map is **syntactic `=`**, so it rewrites anywhere
* `cskip_c_equiv_embedU_ID` — a `cskip` cell IS an `embedU` cell, which is all §5 needs to tolerate
  the `skip` branch of a table-gated cell
* `blockProd_embedU_npar_of_enum` — an enumerated product is an `npar`
* `blockProd_nested` — **a nested product over `A × B` IS a flat product over `A * B`, row-major**
  (`a = i / B`, `b = i % B`) — exactly the indexing `PhaseSeparation.flattened_cz_in_blocks` proves
  lands in the two power-product blocks

⚠ Trap worth keeping: the reindexing identity `(A*B+k)/B = A` holds only for `k < B`, so the tail
block must go through `blockProd_congr` (membership-scoped), **not** `funext` — `funext` quantifies
over all `k` and the goal is then false.

### 3b.4 ⚠★★★★★ Item "assemble the modexp fold from `cGcMulPhys_superposition`" — WITHDRAWN, it is the WRONG CIRCUIT

The repo says so in its own words at `GidneyControlledInPlace.lean:8-9`: *"`cGcMul` is only a
controlled OUT-OF-PLACE accumulate (`acc ↦ acc + a·y mod N`)."* Iterating it `k` times gives
`k·a·y`, **not** `a^k·y`. The in-place multiplier is `cGcMul a ⨾ cGcSwap ⨾ cGcMul (N−ainv)`, of which
`cGcMul` is one of three factors (`inPlace_is_three_factors`, `rfl`).

**And the modexp fold is already closed elsewhere**, unconditionally:
`FormalRV.Audit.CainXu2026.cainxu_gidney_routed_phys_named_measuredQPE`
(`QPEPrefixSupportPhys.lean:480`) — no `h_stage`/`h_output`/`h_support`.

Shipped instead: `ModMulSuperposition.routedStageAtPhys_superposition` — the superposition form of the
stage that ladder **actually** folds. `cGcMulPhys_superposition` remains true and remains
consumer-less, now with a §3 header explaining why it must not be iterated.

---

## 4. What is OPEN — reordered by what actually blocks what

| # | item | why it is not closed | size |
|---|---|---|---|
| 1 | **Join the §5b bridge to the frozen `maskedPhaseFlips` term** | all four generic links now EXIST (§3b.5) — `blockProd_append`, `blockProd_map`, `cskip_c_equiv_embedU_ID`, `blockProd_embedU_npar_of_enum`, `blockProd_nested`. What remains is applying them to the gadget's own lowered term: `toBaseCom` the doubly-nested `forRange`, rewrite cells by `blockProd_congr` + `maskedPhaseFlips_cell_channel`, flatten by `blockProd_nested`, land in `npar` by `blockProd_embedU_npar_of_enum`. **A join, not new algebra.** | small–medium |
| 2 | Commuting the four `powerProduct`/`powerProductRelease` calls past the sweeps | §14's LHS composes the three sweeps ADJACENTLY; the frozen `ge2021Unlookup` interleaves them. `FoldAlgebra.blockProd_comm` covers part. | medium |
| 3 | A superposition-form modexp fold over `routedStageAtPhys` | M1 (`routedStageAtPhys_superposition`) is done; the fold itself (~60 lines) mirrors `foldInPlaceMeasuredUnarySplitPC_channel` and would reuse `controlledPowersMeasAtPrefix` — **do not define a fourth fold constructor** | medium |
| 4 | Frozen ↔ physical weld on the density rail for the multiplier | exists on `EGate` only (`Inline.lean` §17). ⚠ There is NO bridge between the anchored `Circ` modexp and the physical `cGc*Phys` one; do not describe physical results as statements about the frozen program. | large |
| 5 | Corrected measured-adder release | owner call; **its justification is not proved** (§3) | medium |
| 6 | Repoint the OTHER `unaryQROMSeg` callers | `GidneyPrograms.lean:158`, `:164`, `:293` call the defective reader from gadgets outside the GE2021 live path. The GE2021 path is now clean; the library is not. | small–medium |

### ★★★★★ DONE — the QROM repoint (2026-07-31)

**`gLaRunwayAt` now calls `unaryQROMSegCoh`.** The address-collapsing Z-basis reader is off the
GE2021 live path, pinned from both directions by `QROM/LibraryTripwire`:
`progLive_is_no_longer_the_reader_gLaRunwayAt_calls` and
`progLiveCoh_is_the_reader_gLaRunwayAt_calls`, both **derived from `gLaRunwayAt`'s own body** rather
than by naming the string.

**The blocker was never the call site.** `GidneyPrograms.lean:190-197` said the corrected body
"does not lower to `EGate` at all" and called for "a RAIL MIGRATION onto the density channel". That
is true of the **EGate rail only**. On the density rail `unaryQROMSegCoh` is `lowerReadyUC` and
lowers — but the rule turning that into a lowering (`LiveEnvLowering.live_instantiated_lowers`) did
not exist until §3b.1 the same day. ⇒ **The repoint and the ∀-parameter density lowering were the
same problem.**

**Milestone shipped:** `LiveEnvLowering.shipped_lookupAdd_lowers` — the WHOLE frozen lookup-add
(`read ⨾ add ⨾ unlookup`, every callee inlined) has a genuine `BaseCom` channel at every `dim` and
`off`, with `shipped_lookupAdd_is_not_classically_evaluable` as the anti-lookalike check.

**Measured fallout: ONE file** (`Fold/Cost.lean`, 5 `rfl` cost equalities) plus one `#guard`. My
earlier "31-module column migration" estimate was a **grep upper bound, not a dependence
measurement** — the `Live/`/`Forall/` column never broke, because `progLive`/`qromX` name
`unaryQROMSeg` in their own definitions and a call-site repoint cannot reach them. They are now
theorems about the **retired** reader: a scope change, not a break. *Grep bounds blast radius; only
a build measures it.*

**Cost delta:** Toffoli **unchanged** (26/window, 52 folded) — the release is Clifford-only, exactly
as the gadget predicted. Clifford **+28 per lookup-add** (135→163, 271→327). Measurements unchanged.

⚠ **The one broken guard was diagnostic.** `unaryQROMSegCoh` writes its `CZ` structurally as
`H ⨾ CX ⨾ H`; on the classical rail `H` is the identity (`GateLang.lean:243`) so that degenerates to
a bare `CX` that moves the address bit, and `runOn` reported the address clobbered. The circuit is
fine — `runOn` cannot represent a diagonal gate, and `applyNatDefined` is `false` for any circuit
containing `H` (`:567`). **The battery was already unsound here**: `ge2021Unlookup`'s stage 1 has its
own `H`, so Hadamards were already being deleted; the repoint merely added one whose deletion changes
a *value* rather than a *phase*. Repaired by running the battery on `rwRunBodyLegacy` and pinning
`rwRunBody.applyNatDefined = false`.

### ⚠ On the retired item "`PhaseWiresOffOutput` is the last obligation"

It never was. `sweep_defers_for_cz_product` also carries `hd : 0 < dim`, `hnd : l.Nodup`, `hlt`,
`hinj`; it was not anchored to `maskedPhaseFlips` at all; and its LHS composes the three sweeps
**adjacently** while the frozen `ge2021Unlookup` interleaves four calls between them. The predicate
itself is now discharged (§3b.2); items 1 and 2 above are what remain of that list.

**And the numerals in the old handoff were wrong.** It traced `pp ∈ {31,32} ∪ {33..36}`, which comes
from `QROM/LibraryTripwire.liveOuterEnv` — whose own docstring says those two entries "feed only the
third factor, which §2 discards", i.e. arbitrary filler. The shipped layout is `addrBase = 19`,
`ppLow = addrBase + 2w = 25`, `ppHigh = ppLow + 2^⌊w/2⌋ = 27`, blocks `[25,27)` and `[27,31)`, word
`{2,4,6,11,13}` — as `Unlookup/Workspace.envShipped` and `LookupAddChain.envUnlkShipped` both record.
Derive the block widths from `powerProduct`'s sizing (`Unlookup/Layout.ppSet` gives
`[ppBase, ppBase + 2^k)` at every `k ≥ 1`), never from one instance. Deriving them is what surfaced
this error.

### ⚠ On item 6 — the repoint is a COLUMN MIGRATION, not a one-word change

Measured this session, recorded in `LibraryTripwire.both_readers_are_in_the_library`. The two readers
do have identical parameter lists, so the call site type-checks either way. But:

1. Two `rfl` anchors break (`RunwayChain/Bodies.laRunwayBody_is_library`,
   `LookupAddChain.gLaRunwayAt_is_the_chain`) — mechanical.
2. **§2's tripwire fires by construction** — that is it working, not a bug.
3. Silencing it means repointing `Live/Config.progLive`, which breaks §1
   (`qromLive_eflat_eq_progLive`), because `qromX` is an independent transcription of
   `unaryQROMSeg`'s **defective** body — its node arm ends in the address-collapsing `Circ.mz`.
   `qromX` cannot be made coherent by repointing.
4. Real work: transcribe `qromXCoh`, re-prove `qromX_eflat` / `_lowersToReader` / `_functionalCorrect`
   / `_restoresBorrowed`, then re-verify the `Fold/` modules above. **31 modules name
   `qromX`/`progLive`.**

Also: `gLaRunwayAt` is not the only caller — `GidneyPrograms.lean:158`, `:164`, `:293` call
`unaryQROMSeg` from other gadgets, so repointing `gLaRunwayAt` alone leaves those on the defective
reader.

---

## 5. Process facts that cost real time

* **`lake build` REPLAYS cached oleans. Always run the bare `lake build` ROOT** — and **do not pipe it
  through `head`**: truncation closes the pipe, the "Build completed" line never appears, and the
  pipeline's exit code is `grep`'s, not `lake`'s. A build was briefly believed green on that basis
  this session. Redirect to a file and check the tail.
* **A file staged `A` and never committed has never passed CI.**
* **NUMERICAL PROBES FIRST.** `unlookup_leg_lowers_at_shipped` exists because the probe was cheap and
  said yes. Knowing a statement is true tells you to keep attacking the tactic.
* **Before building, grep for the thing you are about to build.** Five separate "blockers" across two
  sessions were stale comments or missing two-line joins over machinery that already existed. The
  repoint tripwire (§1c) is the latest.
* **Verify the claims that flatter you — and the ones that make your task easy.** "One-word repoint"
  and "only one obligation left" were both convenient and both wrong.
* **Prefer `rfl` to `decide`** for configuration-pinned evaluation facts: it is cheaper and sidesteps
  the standing no-`decide` rule. `isSome = true` and `hasCall = false` both close by `rfl`.

## 6. Lean traps

* `List.foldl_congr` / `foldr_congr` do NOT exist here — use `wires_congr`'s `have hb : ∀ k, …` +
  `simp only`, which rewrites under the fold's binder.
* A multi-line `have … := by` **inside a `cases` alternative silently swallows the following
  alternatives**. Hoist to top-level `private theorem`s.
* `abel` / AC-`simp` time out on matrix-sized atoms; `exact add_add_add_comm _ _ _ _` is O(1).
* Never `set X := uc_eval …` before `simp only [c_eval]`.
* `(multi-line term)\n .toBaseCom` parses as *application*, not projection. Name the term.
* `Circ.toBaseCom`'s explicit argument order is `aenv dim circ env off`.
* `′` is not a valid identifier character in this setup.
* **`show … at h` is not a tactic.** To retype a hypothesis, prove the equation and `rw` it into `h`.
* **A `-/` inserted before existing docstring text silently ends the comment**, and the remainder
  becomes top-level syntax errors several lines away from the edit. When prepending to a docstring,
  prepend *inside* it.

## 7. Known pre-existing `sorry` (not from this session)

`FormalRV/Audit/Gidney2025/Capstone/CleanWiringCharSum.lean:118`, in the Gidney2025 column and in the
build closure via `Gidney2025Core`. ⚠ Its conclusion is **verbatim its own `hresRead` hypothesis**, so
closing it with `exact hresRead …` would produce a tautology — the exact vacuity pattern §0's
satisfiability rule exists to prevent. Left open deliberately; it needs a real proof or a retraction,
not a one-liner. The previous handoff's "no `sorry`" line was inaccurate.
