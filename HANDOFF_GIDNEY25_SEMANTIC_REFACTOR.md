# HANDOFF — Fully refactoring the Gidney 2025 semantic-correctness proof

**Target:** the semantic-correctness proof of **Gidney 2025 (arXiv 2505.15917)**.
**Precedent to learn from:** the Gidney-Ekera 2021 ("GE2021"/"Gidney21") refactor — read it, copy
its patterns, do not copy its anti-patterns. We are NOT refactoring GE2021.

**Goal, in the owner's words:** clear abstraction boundaries, separation of proof obligation, and
reuse of code/proof/abstraction as much as possible — elegant, reusable, scalable.

**Status of this document:** Parts I-III describe work that is IN THE TREE AND GREEN; they are
verified. Parts IV-VII come from a code inspection at handoff time — **re-verify before acting**.
This repo has been burned repeatedly by plans built on stale audits.

**Build state at handoff:** full root green, **9909 jobs, 0 `sorry`**, **144 `#verify_clean`** across
the Gidney2025 refactor tree. Everything is **staged, nothing committed** (the owner asked for that).

---

## Session log — 2026-07-29 (M1, M8 landed; M7 partly)

Full root green throughout: **9921 jobs, 5909 `#verify_clean` accepted, 0 rejections**, layering
check OK, `Contract/Obligation.lean` still **0 theorems / 0 `FormalRV` imports**. Nothing committed.

**Landed**

* **M1 — DONE.** `Weld` + its transports promoted to `ProgramAdapters/CircEGateWeld.lean`
  (paper-agnostic, universe-polymorphic, 8 gates). `Gidney2025/Keystone.lean` is now a
  documentation-carrying `export` shim, so its four consumers are textually unchanged. GE2021's
  `LowersToReader` is **proved to BE `Weld`** (`weld_of_lowersToReader`, proof term `id`) and all
  four of its transports now route through the shared ones.
* **A rule the layer was missing — `Contract` §1b, CONFIGURATION REINDEXING.** `Interp.comap` /
  `WorkspaceRoles.comap` (defs, in `Obligation.lean`) plus 12 rules in `Transfer.lean`. This is the
  third structural dimension: §1 moves the PRECONDITION, §2 the INTERPRETATION, and nothing moved a
  certificate between two *configuration types* — which is exactly the bookkeeping GE2021's four
  transports and Gidney2025's five were each re-implementing.
* **M8 — DONE.** `Contract/Transfer.lean` §4b: `invariant_foldRun_mem`, `invariant_foldRun`,
  `accumulates_foldRun`, `accumulates_foldRun_trivial`, plus `foldRun` in `Obligation.lean` §7b.
  GE2021's two hand-rolled fold inductions and `CircIR.foldl_invariant` now cite them.
* **M7 — partly.** `Contract/Instances/CompilerIR.lean` repaired and wired into
  `FormalRV/Contract.lean`; its **34 gates now run in CI**.

**Corrections to this document, found by doing the work**

1. **§I.2/§VI.2 are right that Keystone's Gidney25 import is used by no PROOF TERM, and wrong that
   it can simply be dropped.** It was the TRANSITIVE supplier of
   `Arithmetic.ModularAdder.GidneyModAddReg` for `Gidney2025/Weld.lean` and of
   `ModAddReg.Gidney.Certified` for `Gidney2025/Instances.lean`. Both now import what they use.
   *Lesson: "no proof term uses this import" is not the same as "no downstream module needs it".*
2. **§VI.2's "Keystone's five subsume GE2021's four" is false as stated.** Three of GE2021's four
   are not transports at all — they BUNDLE the reader's own `EGate` certificate
   (`functionalCorrect_reader`, `restoresBorrowed_reader`, `resetSafe_reader`) *and* carry an
   `hst` entry-state reconciliation that Keystone has no analogue of, because Keystone bakes
   `EGateIR.interp (fun c => (inState c).1)` into its hypothesis while GE2021's readers are stated
   at `EGateIR.interp SegCfg.st`. Deleting them would have broken six consumers. What was actually
   duplicated is the *transport logic*; the statements are kept and the logic now exists once.
   The `hst` reconciliation is the `comap` rule above — that is how the duplication was really
   retired.
3. **§V.2/§M7's "`CompilerIR.lean` is an ORPHAN — wire it up or delete it" understates it: it was
   BROKEN.** Three compile errors, two of them caused by the GateLang merge adding `forRangeH` /
   `forRangeDown` arms to `Circ.ctrlFree`, which changed its equation lemmas so
   `simp only [Circ.ctrlFree]` no longer reduces at a bare constructor (the unfolding is still
   definitional — `show` takes it). The third was a `Circ.toPPM?` arity slip.
   *Lesson, now recorded in `Contract.lean`'s header: an un-imported module with passing-looking
   gates is indistinguishable from a broken one.*
4. **§VI.6's "no LOOP RULE anywhere" is half right.** The INVARIANT half already existed, at
   `Contract.CircIR.foldl_invariant` / `denote_forRange_invariant`, and five GE2021 modules already
   cite it. What was genuinely missing is (a) the ACCUMULATION rule — GE2021 proved that one twice,
   by hand, because an invariant is the wrong shape for a value that each iteration *moves* — and
   (b) an index-GUARDED form, needed whenever the body's precondition depends on the loop variable.
5. **M8's "both papers cite one generic loop rule" is now literally true**, and it took the guarded
   form to get there: Gidney2025's only invariant-across-a-fold
   (`Audit/.../CleanBodyWellTyped.lean`) folds over `Gate` — the accumulated TERM, not a state —
   with a `k ∈ L` side condition. It is now the **first `FormalRV.Contract` import anywhere under
   `Audit/Gidney2025/`** (previously 0 of 111 modules).

**Refreshed numbers** (supersede the §V.4 table): **1726** `.lean` modules; **555** gates under
`ProgramAdapters/GE2021/`; **983** under `ProgramAdapters/`; **35** under `Contract/Instances/`.

---

## Session log — 2026-07-29 (part 2): the vacuity sweep is MUCH larger than five

Full root green: **9925 jobs, 6043 `#verify_clean` accepted, 0 rejections.** Nothing committed.

### ★★★★★ FOUR NEW VACUOUS SITES IN `Shor/CFS/`, ALL IN THE DEFAULT BUILD

Certified this session in `Shor/CFS/MaskVacuityCertificates.lean` §4 (17 new gates), each derived
kernel-clean, each re-verified by hand against the source before writing:

| declaration | file:line | gate |
|---|---|---|
| `ehWeldedLinearDeficit_canonical` | `EHWeldedStateOverlap.lean:377` | `:540` |
| `ehWeldedDirectPlusSemanticSuccess_legAWelded` | `EHWeldedDirectPlusCapstone.lean:113` | `:338` |
| `ehWeldedCanonicalDeficit_le_of_legA` | `EHWeldedDirectPlusCapstone.lean:179` | `:339` |
| `ehWeldedDirectPlusSemanticSuccess_transferOnly` | `EHWeldedDirectPlusCapstone.lean:243` | `:340` |

These carry the **N-SPACE** form of the defect — `hfitI : … + W ≤ N` against `hmask : S * N ≤ W` —
whereas §1–§3 of that file swept only the QUOTIENT form (`Q = N / 2^t`). The old sweep's
"What is NOT affected" list exonerates `ehWeldedLinearDeficit_canonical_quotient`, a **different
declaration**, and never examined these four.

★ The N-space form is **strictly worse** than the quotient form: it carries `hNge : 2 ≤ N`
explicitly, so it is outright contradictory rather than merely `N = 1`-degenerate; and its `hfitI`
is quantified over the canonical index type `Fin (2^(ℓ+m) * 2^ℓ)` directly, which is nonempty with
`ehCanonicalXY ℓ m ⟨0,_⟩ = (0,0)`, so **no side condition can dodge the offending branch**.

### ★★★ A SIXTH GIDNEY2025 SITE, also in the default build

`RealFullOverlap.ourRealOverlap_hov_deficit_of_pin` (`:452`, gate `:498`) carries the identical
bundle and is consumed by `CleanEndToEndViaPin.lean:238`. Named by neither §VII.0 nor
`CleanChainVacuity.lean`. Now certified (`sixth_site_of_pin_vacuous`).

### ★★★★★ CORRECTION TO §VII.0 — THE THREE HEADLINE CAPSTONES ARE NOT IN CI AT ALL

Verified by hand: `lakefile.toml` sets `defaultTargets = ["FormalRV"]`, the `lean_lib` declares no
globs, and `.github/workflows/lean_action_ci.yml` passes no build target. `FormalRV.lean`'s ONLY
`Audit/Gidney2025` import is line 92 (`CleanChainVacuity`). **Nothing in the repo imports
`FormalRV.Audit.Gidney2025Core`.**

⇒ Of the 23 files under `Capstone/`, exactly **two** are in the default build:
`CleanChainVacuity.lean` and `Overlap/RealFullOverlap.lean`. `ourEH_end_to_end_clean_final`,
`ourEH_end_to_end_clean_via_pin` and `..._hev_of_marginalIdentity` — the three §VII.0 foregrounds —
**are never compiled by CI**. The vacuity CI actually ships is `RealFullOverlap`'s two sites and
the four new CFS ones.

### ★ THE REPAIR TEMPLATE ALREADY EXISTS — do not write a new one

`Shor/CFS/EHQuotientLegA.lean` already contains, gated and kernel-clean:
`ehWeldedLinearDeficit_canonical_ambient` (`:60`, the engine call with `D` free),
`ehWeldedLinearDeficit_ambient_nonvacuous` (`:88`, non-vacuity at a NONZERO base) and
`ehWeldedLinearDeficit_ambient_extends_quotient` (`:99`, the repair is a strict extension). It was
simply never propagated to the four N-space call sites. §4.2 of `MaskVacuityCertificates` now
mirrors it for the N-space bundle (`nspaceBundleFixed_of_ambient`, satisfiable at every modulus,
plus `nd_nspace_*` non-degeneracy at `N = 15 = 3·5` and a nonzero-base witness).

⚠ `CleanChainVacuity.ourCleanBundle_fixed_satisfiable` is an **existence witness, not a template** —
it repairs nothing and cannot be applied. Do not cite it as one.

### ★★★★★ THE D-FREE REPAIR IS LANDED (2026-07-29, part 3)

**Both targets green:** default root **9926 jobs / 6064 gates / 0 rejections**;
`FormalRV.Audit.Gidney2025Core` **9170 jobs / 2804 gates / 0 rejections / 1 known `sorry`**
(`CleanWiringCharSum.lean:107` — note the handoff said `:118`; line drift).

**The collapsed bundle is GONE from the entire chain.** `grep -rn "W ≤ N / 2 ^ t"` over
`FormalRV/Audit/Gidney2025/` now returns **nothing** outside `CleanChainVacuity.lean` (which keeps
it deliberately, as the refutation of the pre-repair shape).

What changed, leaves first — every step verified by a build:

| file | change |
|---|---|
| `RealFullOverlap.lean` | `ourFullSeedOverlap` def: ambient slot `N/2^t` → free `D` (same arity, `t` deleted — it occurred nowhere else). `_re_eq_legA`, `RealFullOverlapPin`, `ourRealOverlap_re_of_pin` likewise. `_hov_deficit` and `ourRealOverlap_hov_deficit_of_pin` gain `D` and KEEP `t` (it is legitimately the mask scale). The engine call is now `ehGlobalLinearDeficit_le D … W (N/2^t) S eps` — `D` in the dimension slot, `N/2^t` in the scale slot. **That one line is the entire fix.** |
| `RealFullOverlapDischarge.lean` | `ourFullSeedOverlapXY` + 3 theorems retargeted. ★ `our_realFullOverlap_pin_holds` now **DERIVES** `hfa`/`hfb` from the `hfitPhi`/`hfitPsi` it already carried, at `D := 2^(n+1)` — so two carried hypotheses are gone and `D` is pinned to the machine's ACTUAL accumulator register, not "pick `D` big". The bridge is the new `RealFullOverlap.fit_of_seedFit`. |
| `GeneralPUpperChain.lean`, `CleanUpperChain.lean` | same treatment; `hfa`/`hfb` dropped. |
| `CleanEndToEndViaPin.lean` (both theorems), `CleanPeakLaw.lean`, `CleanEndToEndFinal.lean` | `hfa`/`hfb` dropped entirely. |

★★★ **AND IT IS WITNESSED.** `RealFullOverlap.ourFullSeedOverlap_bundle_nonvacuous` (gated) exhibits
**all eight** hypotheses of the repaired `ourFullSeedOverlap_hov_deficit` simultaneously at
`N = 15 = 3·5` (odd, composite, not a power of two), `t = 0`, `W = 30`, `S = 2`, `eps = 1`,
`D = 31`. Both the mask condition (`S·(N/2^t) = 30 = W`) and the window fit
(`ourBIdeal + W = 31 = D`) are **TIGHT**, so nothing is bought by slack; `eps < S` is included so
the conclusion is not the trivial `≤ 1`; and `Pcount = 0`, `trunc = 1` make the actual base equal
`1` — precisely the nonzero value that made the collapsed bundle contradictory. The witness
satisfies the offending branch rather than dodging it.

Paired with `CleanChainVacuity.cleanChain_bundle_contradictory` (which refutes the pre-repair
shape), those two theorems are the machine-checked statement that the repair did something.

⚠ **WHAT THIS DOES NOT CLAIM.** The top capstone is now non-vacuous *by the mechanism that made it
vacuous*, and its root is jointly witnessed — but `ourEH_end_to_end_clean_final` itself has **no
joint witness yet**, and still carries `hid : OurPhiUnitMarginalIdentity`,
`OurPsiSeedSwapOffQBand`, and `hdist`/`hdistN` (the paper's Assumption 2). **That is M4, and it is
still open.** Do not report a green build as "Gidney2025 correctness closed".

### The earlier scoping note (superseded by the section above)

A full adversarially-verified repair plan was produced this session and is sound
(`D` is a well-definedness parameter, never an answer parameter: the value of `ourFullSeedOverlap`
is `Σ_e (W − dist)/W` for every `D` satisfying the fits). It is **not** landed, because:

* It touches **17 declarations across 7 files**, including an **arity change** to the
  `Prop`-valued `def RealFullOverlapPin` consumed in 5 files.
* Six of those 7 files are reachable only from `Gidney2025Core` — so `lake build` validates
  **one** of them. Steps 2-7 must be checked with `lake build FormalRV.Audit.Gidney2025Core`.
* ★ It would NOT make the capstone true, only non-vacuous: `hid`, `OurPsiSeedSwapOffQBand` and
  `hdist`/`hdistN` (the paper's Assumption 2) all remain carried.

**Not started:** the D-free repair, M2, M3, M4, M5, M6, and the rest of M7.

---

## ★★★★★ Session log 2026-07-29 part 5 — THE PARAMETRIC PROGRAM FINALLY HAS THEOREMS

**Course correction first.** Parts M0/M4 and the D-free repair were all in
`Audit/Gidney2025/Capstone/` + `Shor/CFS/`, whose import closures contain **ZERO `Shor/Program/`
modules** (measured: 560 / 531 / 500 modules, 0 `Shor.Program` each). The sixteen `directGadgets`
of `Gidney2025Direct.lean` — the actual 1:1 parametric transcription — had **zero adapter
theorems**. That is §VII.1 / M5, and it is the object the owner's directive names. Work has moved
there.

**New: `ProgramAdapters/Gidney2025/Direct/`** — the first proof development the parametric program
has ever had. `Gidney2025Direct.lean`'s own header says it has "0 THEOREMS, 0 LEMMAS". Now:

| tier | module | content | gates |
|---|---|---|---|
| 0 | `Spec.lean` | `Reg` (contiguous band), `LoopOneCfg`, `Valid`, window/disjointness lemmas, and the three callee-interface OBLIGATIONS | — |
| 1 | `Contracts.lean` | the `Circ` boundary: `envD`/`arrsD`/`Pre`, and the no-instantiate finding | — |
| 2 | `Layout.lean` | `addressesInLayout`, `addressesBelowFootprint`, `noAliasing` — **∀ valid layout** — + 3 negative controls + 3 concrete instances | 12 |

Default root **9933 jobs / 6211 gates / 0 rejections**; `Gidney2025Core` green; layering OK.

### ★★★★★ SPEC CONSOLIDATION (same session) — the first draft's register model was WRONG

The first `Spec.lean` modelled every register as a contiguous band `⟨base, width⟩`. Checking that
against `gLoop1`'s body (`Gidney2025Direct.lean:780-795`) and its callee `lookupPP`
(`Gidney2025Vocab.lean:32-38`) found **three genuine omissions**. None was a proof-engineering
inconvenience; each was the spec being wrong about the circuit.

**(1) THE DLOG ACCUMULATOR IS STRIDE 3, NOT CONTIGUOUS.** `gLoop1` passes `posStride := 3` to
`lookupPP`, calls `mxDescending [D, dlogBase, 3]`, and embeds `gidneyAddNoCarry` at `dlogBase` — and
the repo's own note records that "`embed` does NOT shift classical slots (every embedded adder writes
slots 0,3,6,…)". So the accumulator occupies `dlogBase + 3·i` for `i < D`, the two wires between each
pair being the adder's per-bit workspace. **A contiguous model of that register is not an
approximation — it is a different wire set**, and every disjointness fact proved against it would
have been about the wrong wires. ⇒ `SReg` (base, count, **stride**) replaced `Reg`, with an
`span`-based footprint so the interleaving is accounted for.
Machine-checked at the witness: `cfg1_dlog_wires : dlog.wire 0 = 4 ∧ dlog.wire 1 = 7` (not 4 and 5),
`cfg1_dlog_span = 4` (not 2), and the control `cfgFlatDlog_not_valid` REJECTS a stride-1 accumulator.

**(2) `pp.count ≥ 2^winW`, NOT `> 0`.** `lookupPP` runs `forRange "S" 0 (2^a)` emitting
`CX (ppBase + S) …` — one product wire per table ROW. The draft asked only `0 < pp.width`, which a
one-wire register satisfies, so it would have certified a layout `2^winW − 1` wires too small.
Control: `cfgEmptyPP_not_valid`.

**(3) TABLE COVERAGE WAS ABSENT ENTIRELY.** `lookupPP` reads `Tanf[tOff + j·2^w1 + S]` for
`S < 2^w1` at every `j < W1`. Nothing said the table is long enough, so a valid-looking layout could
index past its end. Added `tOff`/`tableLen` fields + the coverage clause, the theorem
`row_in_table`, the obligation `RowsInTable`, and the control `cfgShortTable_not_valid`.

**(4) And a methodological one.** `Valid` was a ten-way `∧` reached through `h.2.2.2.2.2.2.1`.
Adding a clause SILENTLY re-indexes every existing projection — which is exactly what happened when
(2) was fixed. `Valid` is still a `def` (so `decide` works), but every clause now has a NAMED
accessor and **no proof in the folder projects positionally.**

Tier 2 grew with the spec: `AddressesInLayout` now quantifies over the `2^winW` product wires and the
stride-3 accumulator wires, and `product_wire_in_pp` / `accumulator_wire` are theorems that are FALSE
under the draft's model. **19 gates**, 5 of them negative controls.

Default root **9938 jobs / 6295 gates / 0 rejections**; `Gidney2025Core` green; layering OK; and the
Tier-0 boundary invariant still holds — `Spec.lean` has **zero `FormalRV` imports**, closure 811 jobs.

### ★★★★★ TIER 3 (same session) — AND THE SPEC WAS WRONG TWICE MORE

`Ancilla.lean` (6 gates). Default root **9939 jobs / 6305 gates / 0 rejections**; core green.

**(5) THE REGISTER I CALLED `dlog` IS THE ANCILLA, NOT THE ANSWER.** `mxDescending [D, dlogBase, 3]`
X-basis measures exactly `dlogBase + 3i` — and `lookupPP` *writes the table entry* to
`posBase + 3j = dlogBase + 3j`. So that register is the **loaded addend**, which gets measured away.
The accumulator `Q_dlog` is one wire up, fixed by the adder's own
`finalCxCascade n = CX (3i) (3i+1)` (`GidneyPrograms.lean:105`), with the carry workspace at `3i+2`
(`gidneyMeasInteriorRev`, `:113`).

Calling it "the accumulator" had the roles **inverted** — any cleanness claim would have asserted the
answer is discarded and the ancilla preserved. Field renamed `load`; `Spec.lean` §2b now carries the
three interleaved roles `addend` / `acc` / `carry`.

**(6) SPAN-DISJOINTNESS CANNOT SEPARATE AN INTERLEAVE.** The three roles share one address band —
their spans overlap almost completely — and are separated only by `base % 3`. Added
`SReg.not_mem_both_of_residue`. **Both** notions are now load-bearing: release safety's accumulator
case is residue-based, its other three cases are span-based, and a development carrying only one
could not prove it.

**(7) AND DISJOINTNESS MUST BE DECLARED AGAINST THE ADDER'S WHOLE `3·D` BAND.** The carry register
sits at `load.base + 2`, so its span reaches **two wires higher** than the addend's. A layout placing
`pp` immediately above the addend's span satisfies an addend-only clause while overlapping the carry
workspace. I could not complete `carry_disjoint_from_survivors` for exactly that reason — which is
how the gap surfaced. `Valid` now declares disjointness against `band`, with
`addend_sub_band` / `acc_sub_band` / `carry_sub_band`; the proof is then four lines.

★ What Tier 3 claims, precisely: **the release cannot touch the answer** (`releaseSafe`, ∀ layout) —
a system invariant, not a state-transition claim. Nothing here says the gadget computes correctly.
The role-inversion control `release_unsafe_if_acc_is_addend` exhibits the first draft's error as a
refutation, and `acc_wires_differ_from_addend` confirms the two registers really differ (`5,8` vs
`4,7`) so §2 is not proving a register disjoint from itself.

⚠ **METHOD NOTE FOR THE REMAINING 15 GADGETS.** Three of the seven omissions so far were found only
by reading the CALLEE bodies (`lookupPP`, `mxDescending`, `finalCxCascade`,
`gidneyMeasInteriorRev`) — never by reading `gLoop1` alone, and never by the type checker. **Read
every callee before writing the spec.** `gLoop2Step`'s two-width long division and `gLoop4`'s
`contigReduce` band are the next likely offenders.

### TIER 4 (same session) — RESOURCE, compositional

`Cost.lean` (7 gates). Default root **9940 jobs / 6309 gates / 0 rejections**; core green.
`Direct/` now has **31 gates** across Tiers 2–4.

**The shape this tier is forced into.** `Circ.cost?` returns `Option Cost` and an un-inlined
`Circ.call` costs **`none`** (GateLang §9: "an opaque named unitary must never read as a silent
zero"), every direct gadget is built from `gc = Circ.call`, and instantiating is unavailable
(kernel stack). So the cost column cannot be "evaluate the term" — it is **compositional**: given
each callee's per-window Toffoli count, the loop's is `numWin ×` that.

★ REUSE, not reinvention: this is `CircCostLoops.toff_forRange_const`, which already existed for
precisely this situation — "the Toffoli count of a loop whose body's Toffoli count is constant, even
when its FULL cost vector is not" (the Clifford count genuinely does vary with the window, because
`lookupPP` branches on table data at a per-window offset). No paper-local counting framework was
added, per the standing rule.

The paper's arithmetic, read off the callees' own docstrings: `cxCascade` and `mxDescending` are
Clifford (0), `lookupPP` is `2^winW − winW − 1` (`Gidney2025Vocab.lean:33`), `gidneyAddNoCarry` is
`D − 1` (`:65`, "the paper's addCost"). So `loopToff c = numWin · ((2^winW − winW − 1) + (D − 1))`.

**PROVED:** the loop identity ∀ window count (`loop_toff_of_body`, `loop_toff_paper`) and positivity
at `winW ≥ 2` (`loopToff_pos`, needing a new `two_add_le_two_pow` — `Nat.lt_two_pow_self` gives only
`n+1 ≤ 2^n`, one short).
**NAMED, not proved:** the five callee counts. Those are the callees' own tier-4 obligation; naming
them is the boundary, not a gap being papered over.

⚠ **AND THE COUNT DEGENERATES AT `winW = 1`** (`lookupToff_one : lookupToff 1 = 0`): a one-bit window
buys no Toffoli at all, so the whole cost is the adder's. `Layout.cfg1` sits at exactly that point
(`cfg1_loopToff = 1`). Recorded because a reader comparing against the paper needs to know it, and
because it means the concrete witness does NOT exercise the lookup's cost.

### ★★★ `gLoop1` IS CLOSED — Tiers 0–4 + the aggregate, 48 gates

`Certified.lean` (10 gates). Default root **9941 jobs / 6328 gates / 0 rejections**; core green;
layering OK; `Spec.lean` still has zero `FormalRV` imports.

| tier | module | gates |
|---|---|---|
| 0 | `Spec.lean` — pure register layout + obligations | — |
| 1 | `Contracts.lean` — the `Circ` boundary | — |
| 2 | `Layout.lean` — well-typedness / wiring / no-aliasing / table rows | 25 |
| 3 | `Ancilla.lean` — the 3 interleaved roles + RELEASE SAFETY | 6 |
| 4 | `Cost.lean` — the paper's Toffoli count, compositional | 7 |
| 6 | `Certified.lean` — the aggregate | 10 |

`LoopOneCertified` is a **structure with one field per obligation**, so a missing supplier is a
missing FIELD (a compile error naming it) rather than a shifted conjunct index — the M6
obligation-bundle pattern, and the direct lesson of this folder's own `Valid` re-indexing incident.
`certified` discharges **every field from `c.Valid` alone**: no circuit evaluated, no callee fact
assumed, nothing left to the caller. That is the payoff of stating the obligations over the layout.

The cost column is deliberately **not** a field: `Circ.cost?` is `none` on an un-inlined call, so the
count is conditional on the five callee counts. It is a separate theorem `toffOfCallees` whose
hypothesis IS the residual — visible in the type, not buried in prose.

⚠ **TIER 5 IS ABSENT BY DESIGN.** Below PPM this layer verifies well-typedness / wiring / resource /
system-invariants, not denotational equality — the owner's directive, and `Contracts.lean` records
the measurement that makes the alternative impossible anyway.

### ★★ EIGHTH SPEC BUG — and why ONE witness was not enough

Writing a *second* configuration for the aggregate found it: `hi` used `c.load.hi`, the ADDEND's span
top (`base + 3(D−1) + 1`), but the adder's band runs to `base + 3D`. **The declared footprint
understated the gadget by two wires** — the last accumulator and carry wires were outside it, so a
`SpaceBound` proved against it would have been false of the real gadget.

`cfg1` satisfied it anyway (one window, `winW = 1`), which is exactly how the bug survived. Fixed
(`hi` now uses `band.hi`, with `band_hi_ge_load_hi`), and `cfg2` — two 3-bit windows, `footprint = 26`,
Toffoli count 12 — is now a permanent second witness. ★ `cfg1` also sits where the lookup is FREE
(`lookupToff 1 = 0`), so it exercises no lookup cost; `cfg2_toff_pos` is what shows the certification
does not rest on that degeneracy.

⇒ **Running total: eight spec defects, five found by reading callee bodies or constructing a second
witness, ZERO by the type checker.** For the remaining fifteen gadgets: read every callee first, and
write two configurations before believing any footprint.

### ★★ GADGET 2 — `gLoop2Step`, the long-division step (12 gates)

Default root **9942 jobs / 6390 gates / 0 rejections**; core green; layering OK.
`Direct/` total: **60 gates**, two gadgets.

★ **THE REUSE PAID OFF.** The register algebra — `SReg`, residue disjointness, band containment,
`wire_mem` — carried over UNCHANGED. Only the layout record and the obligations are new. That is what
the TIER-0 split was for, and it is the first evidence the pattern scales rather than being
re-derived per gadget.

**The model, read off the callees BEFORE writing the spec** (the discipline that eight bugs bought):

* `addConstMeasured [n+1, θ, cb]` = `loadConst ; gidneyAddMeasured ; loadConst`, and
  `loadConst W d = X (3b)` for `b < W` — so the subtract spans `n+1` bits, wires `[0, 3(n+1))`.
* `conditionalAddPNC [n, valAt 0 n, p, cb]` = `prepMaskedP ; gidneyAddNoCarry ; prepMaskedP`, and
  `prepMaskedP W p flag = CX flag (3b)` for `b < W` — so the add-back spans `n` bits and READS the
  flag as a control.
* `valAt b k = b + 3k + 1` — so `valAt 0 n` is the ACCUMULATOR slot at bit `n`: the top bit of the
  `(n+1)`-wide subtract, i.e. the borrow.

⇒ **Both halves share ONE stride-3 band at TWO different widths, and the second is gated on a wire
the first produces.** The obligations:

* `FlagReadOnly` — ★ the add-back's write set does not contain the flag. If it did, the gate would
  consume its own control. Holds by RESIDUE (flag at `base+1 (mod 3)`, addend wires at `base (mod 3)`).
* `WidthsNest` — the add-back writes a subset of what the subtract writes.
* `FlagInSubBand` — the flag is a wire the subtract produces.

**★★ A NEW CLASS OF CONTROL, worth copying.** `stepOverflow_threshold_truncates` shows that at
`modulus = 9, n = 4, cl = 0` the subtracted constant `2^(n+1) − modulus·2^(n−cl)` computes to **`0`**
in `Nat` — so without the `threshold_fits` clause the gadget would be a silent NO-OP that still
type-checks. That is a *value* degeneracy rather than a wiring one, and it is the first control here
that catches one. Expect more of these in `gLoop3`/`gLoop4`, where the arithmetic is heavier.

### ★★★★★ THE WIDE SURVEY — `SReg` DOES NOT SUFFICE, and it found two bugs in MY OWN spec

A 13-agent read-only survey extracted the register model of the 14 remaining `directGadgets` by
reading every transitive callee. Verdict: **the shared `SReg = ⟨base, count, stride⟩` algebra expresses
the long-division family and nothing else.** Going wide before deep was the right call — these would
have been discovered one aggregate at a time.

**Bugs it found in work I had already gated:**

**(9) `SReg.window` WAS UNSOUND AT STRIDE ≠ 1.** It read `⟨base + j*w, w, stride⟩`, but the `j`-th
window of `w` wires begins at the register's `(j*w)`-th WIRE, i.e. `base + (j*w)*stride`. At stride 1
the two agree, which is why `gLoop1` was unaffected and it survived — but `gLoop4Step` reads
`resBase + 3*(j*w4) + 1`, a stride-3 window, and would have been handed `resBase + j*w4 + 1`. Nothing
PROVED was wrong (`window_mem_of_mem` demands `stride = 1`); the definition was a footgun aimed at the
next gadget. Fixed.

**(10) `LoopTwoStepCfg.Valid`'s `cl < n` EXCLUDED A STEP BOTH LOOPS RUN.** `gUnloop2` passes
`n := cl + t` from `t = 0` (`Gidney2025Direct.lean:866-868`), so its FIRST step has `n = cl`; `gLoop2`
passes `n := (D-1) - t` (`:832-834`), so its LAST does. At `n = cl` the threshold is `modulus·2^0`
— an ordinary step. **My `stepDegenerate_not_valid` "negative control" was refuting a legitimate
configuration, and it "passed" only because the spec was wrong.** Now `cl ≤ n`; the config is a
POSITIVE witness (`stepAtFloor`), and a genuine control (`cl > n`) replaces it.

⚠ Consequence: `0 < n` is NO LONGER implied by `Valid`, and must not be — `gLoop2` at `cl = 0` runs a
final step at `n = 0` with an EMPTY add-back register. So `stepToff_eq : stepToff = 2n` now carries
`0 < n` explicitly, and `stepToff_at_zero` records that the count there is `1`, not `0`.

**What the algebra still lacks** (per family, verifier-confirmed):

| need | families | why `SReg` can't |
|---|---|---|
| per-wire ANGLE field | gradient, qft | `Rz` index `g−i−1` is the datum that makes a gradient a gradient; `Rz` is the identity in every value denotation, so no value- or gate-level check reaches it |
| CLASSICAL-SLOT address space | gradient, qft, loop4, longdiv | all adaptivity lives in slots; `embed` shifts the qubit but NOT the slot |
| count **and base** varying per iteration | qft, loop4, longdiv | stage `k`'s target set is `⟨gradBase + 3(g − min(g,w−k)), min(g,w−k) − 1, 3⟩` |
| a wire that is control **and** target, ordered in time | loop4, qft, gradient | the carry wire is CCX target → CX control → CX target → measured |
| unequal splits | qft | `SReg.window` makes only EQUAL-width slices; `gShor` splits `m` into `m − m/(s+2)` and `m/(s+2)` |
| write set addressed by table CONTENT | loop4, longdiv | `prepMaskedP` emits `CX flag (3b)` only where `p.testBit b` |

★ **AND ONE PIECE OF GOOD NEWS ON THE AUDIT DEGENERACY.** The program-side `gLoop4Step` DERIVES its
flag as `accBase + 3(f+1) + 2` inside the accumulator's own band, rather than taking it as a free wire
in a declared gap the way `contigReduceGateFullRev` does. **So the `accBase4 = dimBody` degeneracy
that killed the Audit capstone cannot recur on the program side.** Different design, and the better
one.

### ⚠ BUILD STATE — one red, and it is NOT from this work

Default root: **6410 gates, 1 rejection**, and the rejection is
`GE2021LookupAddFunctionalAt.laWindow_value_at`. A CONCURRENT SESSION is mid-refactor in
`GE2021/LookupAdd/`: it weakened `laWindow_value`'s `henv` from an env equation to a ∀-`applyNat`
statement (`Functional.lean:336-339`) and has not yet updated `FunctionalAt.lean:96`. Both files were
modified minutes ago, interleaved with mine. **Left untouched deliberately** — "fixing" someone's
in-flight refactor means guessing their intent and clashing with their next write. This is the THIRD
such incident today (`Fold/Preservation`, `Unlookup/WorkspaceAt`, now this).

`Direct/` itself: **76 gates, 0 rejections**; `Gidney2025Core` green; layering OK.

### ★★★★★ THE ALGEBRA EXTENSION — landed, all five gaps closed (85 gates)

Default root **6422 gates, 0 errors, 0 rejections**; `Direct/` **85 gates**; core green; layering OK.
★ The frozen program spec (`Shor/Program/Gidney2025Direct.lean`) was NOT touched — everything is
adapter-side, which is where R8 puts it.

`Spec.lean` §5–§9 now carries the five notions the survey showed `SReg` lacked:

**§5 CLASSICAL SLOTS — a second address space, as a SEPARATE TYPE.** Verified at source:
`Circ.runAt`'s measure arm (`GateLang.lean:883-885`) computes the qubit as `off + q.eval` but stores
into slot `c.eval` **unshifted**, and `.cif` (`:886`) reads it unshifted. So `Circ.embed` moves WIRES
and leaves SLOTS. ⇒ two copies of the same measured gadget at different offsets have **disjoint wires
and identical slots**. `SlotReg` is deliberately NOT an `SReg`: it makes "you cannot compare a slot to
a wire" a TYPE error rather than an obligation nobody states. `embedded_adders_collide_on_slots`
exhibits two adders 100 wires apart colliding, paired with `embedded_adders_wires_disjoint` — the
wiring argument concludes "independent" and is wrong.

**§6 PHASE REGISTERS — the angle is the datum.** `H`/`Rz` are the identity in every value denotation
(`GateLang.lean:881-882`), which is how five phase defects once survived 53 guards and how `rzSites`
certified a reversed ladder. `PhaseReg` pairs wires with an `angleIdx`, and
`IsDescendingGradient g` demands `angleIdx i = g − i − 1`.

⚠ And writing its refutation caught an eleventh error **in my own statement**: I first bounded it at
`2 ≤ g`, but at `g = 2` the ascending and descending maps AGREE at index `0` and differ only at index
`1` — so the refutation was FALSE as stated. `omega` refused the goal. Corrected to `3 ≤ g`, with the
reason recorded in the docstring.

**§7 REGISTER FAMILIES** — base and count per iteration, with `Nested` / `CoNested` and the two
lemmas that discharge them from monotone counts. `gLoop2`'s descending family is co-nested,
`gUnloop2`'s ascending one is nested; both are gated.

**§8 TABLE-CONTENT WRITE SETS** — `SReg.filtered sel`, contained in its register
(`filtered_sub`), and EMPTY at `sel = false` (`filtered_empty`) — a value degeneracy that
type-checks, same class as the truncating threshold.

**§9 UNEQUAL SPLITS** — `take`/`drop` with both containments, for `gShor`'s `m − m/(s+2)` split that
`window` (equal slices only) cannot express.

⇒ **Eleven defects now, and the eleventh was again in a NEGATIVE CONTROL** — the second time a control
of mine was wrong (bug 10 was the first). Controls are the least-reviewed part of this development and
the part where being wrong is most dangerous, because a false control reads as a passing gate. Worth
reviewing every existing control against its gadget before adding gadget 3.

### ★★★★★ TWELFTH DEFECT — THE ADDER WRITES OUTSIDE ITS OWN REGISTER AT SMALL WIDTH

Default root **6430 gates, 0 errors, 0 rejections**; `Direct/` **90 gates, 0 rejections**; core green;
layering OK.

The survey's synthesis surfaced this and I verified every link:

* `gidneyAddNoCarry n` ends with an **UNCONDITIONAL** `gidneyMeasFirstRev`
  (`Gidney2025Vocab.lean:71`), and `gidneyAddMeasured` likewise via `gidneyMeasReverse`
  (`GidneyPrograms.lean:122-127`).
* `gidneyMeasFirstRev` has `params := ["cb"]` — **NO WIDTH PARAMETER** — and body
  `CX 2 4 ⨾ CX 2 3 ⨾ mz 2` (`:119-120`): **hardcoded wires 2, 3, 4.**
* At `n = 1` the adder's band is `3·1 = 3` wires `[0,3)`, so relative wires **3 and 4 fall outside
  it**. At `n ≥ 2` they are contained. So `2 ≤ n` is the real precondition, and it is TIGHT
  (`narrow_adder_escapes_band`, `width_two_contains_adder`).
* ★ The repo's own reference adder **HAS the guard this transcription dropped**:
  `MeasuredAdderDef.lean:138-141` branches `0 => I`, `1 => First`.

**My specs were too weak** — both required only `0 < count`, so both ADMITTED unsound layouts. Now
`2 ≤ load.count` (`LoopOneCfg`) and `2 ≤ n` (`LoopTwoStepCfg`), with controls
`stepTooNarrow_not_valid` / `stepTooNarrow_uncertified`. `cfg1` sits at exactly `D = 2`, so the bound
is exercised at its boundary by an existing witness (`cfg1_load_at_minimum`).

⚠ **AND THIS IS A FINDING ABOUT THE PROGRAM, NOT ONLY THE SPEC.** `gLoop2` runs a final step at
`n = cl` and `gUnloop2` a first one at `n = cl` (`Gidney2025Direct.lean:832-834`, `:866-868`). So at
`cl ≤ 1` **the transcription emits steps that NO valid configuration covers** — the spec refuses them
and is right to. That is a small-`n` gap in the transcription, recorded rather than papered over. The
frozen program was NOT edited.

### ★ Scoreboard, and the honest reading of it

**Twelve defects. Two were in my own negative controls. Zero were found by the type checker.**

Breakdown of how each surfaced: 5 by reading callee bodies, 3 by constructing a second witness or
config, 2 by a proof refusing to close, 2 by the adversarial survey. The type checker found none of
them, and `#verify_clean` would have passed every one — which is exactly the failure mode this repo
keeps hitting.

The two control bugs (10: refuting a real step; 11: a refutation false at `g = 2`) are the ones worth
worrying about, because **a wrong negative control reads as a passing gate**. Before gadget 3, re-audit
every existing control against its gadget.

### The remaining extension list (from the survey, verified where acted on)

Tier A, cheap: **E1** drop `stride = 1` from `window_mem_of_mem` — the *definition* is already repaired
(ninth bug) but the soundness lemma is still gated, and every window read in loop3/loop4/unloop3 is
stride 3. **E10** unequal split — DONE (§9).
Tier B, genuinely new: **E3** slot register — DONE (§5). **E4** a LAST-WRITER obligation on slots
(catches two of unloop3's four defects; the existing P1 guard is set-membership and blind to
overwrites). **E5** a constant-fits-width judgement. **E7** per-callee minimum width — DONE for the
adder (twelfth bug); other callees unaudited. **E11** a table-cube index space.

⚠ Also from the survey, to verify before acting: a claimed **cross-band read defect in `gLoop4Step`**,
and the claim that the keystone frame is `3(k+2)` wide (not `3(k+1)`) because `gidneyModAddBack` puts a
wrap flag at `3(bits+1)+2`. `gLoop1` is unaffected (it embeds a bare `gidneyAddNoCarry`, no
`ModAddBack`), but loop3/loop4/unloop3 would be.

### Three findings, all load-bearing for whoever continues

1. **★★★ THE KERNEL CANNOT INSTANTIATE THESE GADGETS.** `decide` on
   `Circ.instantiate envD arrsD 400000 [] (call "gLoop1" …)` aborts with a **stack overflow**
   (Windows `0xC0000409`) at the SMALLEST valid configuration (`numWin=1, winW=1`, dlog width 2).
   `Gidney2025Direct.lean` says why — "`gLoop1` alone unrolls to ~1.24M AST nodes" — and it is
   exactly why that file contains only `#guard`s: `#guard` is `unsafe evalExpr`, a COMPILED
   evaluator; `decide` must reduce in the KERNEL. **⇒ This folder never instantiates.** Every
   obligation is symbolic. That is also the owner's directive, so the parametric route is the
   specified one, not a workaround.

2. **★★ WHAT A WIRING OBLIGATION MUST BE, for a call-based gadget.** `Circ.wires` and
   `Circ.writeWires` (`GateLang.lean:705,727`) both end in a catch-all `| _ => []` that **swallows
   `Circ.call`**, and every direct gadget is built from `gc = Circ.call`. So "which wires does this
   term mention" answers `[]` for ANY layout — a `confinedTo`/`typedWithin` theorem on the raw body
   is vacuous. The right obligation is **"is every ADDRESS the gadget hands a callee inside the
   declared register"**, which is the precondition each callee's own wiring theorem consumes, and
   which mentions no IR at all.

3. **★★ THE SPEC WAS INCOMPLETE, AND THE PROOF FOUND IT.** `Valid` did not require
   `0 < pp.width` / `0 < dlog.width`, so `pp.Mem pp.base` was unprovable — and worse, a layout
   declaring an EMPTY lookup-product register satisfied every wiring obligation vacuously. Fixed in
   the SPEC, not worked around in the proof; `cfgEmptyPP_not_valid` is the negative control.

★ `scripts/check_layering.py` earned its keep twice: it flagged the first draft's R10 upward edge
(obligations sitting in the `Circ`-importing module), and moving them to TIER 0 made the whole
wiring column **provably IR-free** — `Layout.lean`'s closure is 813 jobs, Mathlib only. A
`*.Spec → OBLIGATION` tier pattern was added to the checker, justified in place: three of the
repo's four `*.Spec` modules import Mathlib only, and the fourth is not in the layered tree.

### Next, gadget by gadget

`gLoop1` has TIER 0-2. Remaining for it: TIER 3 ancilla cleanness (`addr` is restored by the closing
`cxCascade`; `pp` is released by `mxDescending` — the X-basis release, so `ResetSafe` not
`ReturnsZero`), TIER 4 cost, TIER 5 semantics. Then `gLoop2Step` / `gLoop2` (long division — two
widths, descending `n`), then `gLoop3*`, `gLoop4*`, `gUnloop*`, then the QFT arm.

---

## Part I — What is already DONE on Gidney2025, and the pattern it established

This is the foundation the rest of the refactor must extend — and the pattern to keep applying.
**Read the artifacts before designing anything**; most of the remaining work is more of this, not
something new.

### I.1 The obligation layer, instantiated

`FormalRV/Contract/` is the paper-agnostic, IR-agnostic, **proof-free** obligation vocabulary.
Gidney25 instantiates it in eight files — this is the shape to replicate:

| file | contributes |
|---|---|
| `Arithmetic/ModAddReg/Spec.lean` | the PURE spec (Mathlib only, closure = 2 modules). `Spec`, `Valid`, `eval`, `biased`. **No workspace vocabulary** — that is deliberate and §4 of the file says so. |
| `Arithmetic/ModAddReg/Contracts.lean` | instantiates `Contract` at the EGate IR: `Config`, `Config.Pre`, `LayoutPre`, `PreAt`, `Layout`, `Impl`, `Impl.interp` |
| `.../Gidney/Def.lean` | the concrete gadget: layout, roles, `Pre.*` projections |
| `.../Gidney/Functional.lean` | one projection out of the library's correctness theorem |
| `.../Gidney/Ancilla.lean` | `ReturnsZero` / `ResetSafe` / `RestoresBorrowed` |
| `.../Gidney/Layout.lean` | `LayoutSafe` at the *weaker* `LayoutPre`, `SpaceBound` |
| `.../Gidney/Cost.lean` | `ExactCost` / `CostBound` at a spec-indexed budget |
| `.../Gidney/Certified.lean` | the aggregate + abstract consumer demos |

**Design point worth preserving:** `ExactCost` at a single numeric budget has no true instance for a
width-parametric gadget. That is why `Config.PreAt s` and spec-indexed cost exist. It is a property
of the *vocabulary*, not of the gadget.

### I.2 The weld abstraction — generic, and the reason everything else composes

`ProgramAdapters/Gidney2025/Keystone.lean`:

```lean
Weld env aenv Pre prog egate := ∀ c, Pre c → eflat (toEGate env aenv (prog c)) = eflat (egate c)
```

plus **five transports proved for ANY weld**: `functionalCorrect_of_weld`, `returnsZero_of_weld`,
`resetSafe_of_weld`, `restoresBorrowed_of_weld`, `tcount_of_weld`.

★ Four need a fragment hypothesis; **`tcount_of_weld` needs the weld and nothing else** — resource is
a property of the emitted term, not of its action. That asymmetry decides what generalises cheaply.

★ The weld is stated through `eflat` (the flattening), **not** as a term equality, because `eflat`
erases `seq` association — and because `eflat_tcount` then turns any shape result into a cost result
with no further circuit reasoning.

⚠ `Keystone.lean` lives under `Gidney2025/` but appears paper-agnostic. Import rule R7 says promote
shared lemmas downward. **Verify and promote it** — GE2021 will want it too, and a second copy is
exactly the duplication the owner has repeatedly ruled against.

### I.3 The ∀-width playbook

`ProgramAdapters/Gidney2025/Forall.lean` (105 gates) — the route, which is *not* an induction over
`Circ.instantiate`:

* `Circ.instantiate` unrolls a `forRange`, leaving a literal `seq` chain with nothing to induct
  over. That is why a `decide` weld stops at one width.
* But `toEGate` has its **own** `forRange` arm, so the gadget's SYMBOLIC body (width still a
  variable) lowers directly to a `List.foldl`, and `EGateFlatten.eflat_foldl_seq` turns that fold
  into a `flatMap`. **The fold IS the induction** — none is written by hand. Three lines per
  call-free gadget.

**★ THE CRITERION IS CALL-FREEDOM, NOT SELF-RECURSION.** `toEGate` sends *every* `Circ.call` to
`.base .I`, so any body containing a call lowers to a loop of identities and needs a MIRROR: the
body transcribed with callees inlined, pinned upward by `rfl` anchors (one per source gadget) and
downward by `decide` bridges at two concrete widths, with a negative control.

**★ `seq` COMPOSITION IS NOT FREE.** `toEGate` does not distribute over `Circ.seq`: its `seq` arm
consults `mzPeep?` first and on a match collapses the whole `seq` to one `EGate.mz`. It matches only
`.seq (.measure q c) b` with `b = .cif c (.X q)` — the `Circ.mz` macro. Every structural `seq` with a
`forRange`/`CX` on the left returns `none` definitionally, so distribution is `rfl` there.

### I.4 What Gidney25 reached

* `gidneyAddNoCarry` composed at ∀ width, T-count `7·(n−1)` = the paper's `addCost`.
* The whole adder welded at ∀ width to library objects — **the same atoms, not merely the same
  cost** (`eflat_ancBodyX_object`, `eflat_admBodyX_object`).
* **The keystone welded at ∀ width** to the certified `gidneyModAddRegMeasured`
  (`eflat_kBodyX_object`), the object about which every repo theorem is already ∀-width.
* `ForallCertificates.lean`: a program-level certificate at **every** width —
  `prog_tcount_forall = 14·(bits+1)`, no hypothesis about weld, fragment, or width.

---

## Part II — The obligations a weld owes (found by adversarial audit, not by me)

An audit of my own §1–§7 found three real gaps. **Do not skip these for GE2021.**

1. **`hasCall = false` on every mirror.** `toEGate` maps SEVEN constructors to `.base .I` — `H`,
   `Rz`, `measure`, `cif`, `inv`, `prim`, `call`. A mirror that accidentally contained a call would
   lower it to an identity and every shape and cost theorem would still be provable while meaning
   nothing. Pair with a POSITIVE control (the library body, which does have calls) so the guard is
   not vacuous.
2. **Same-width negative controls.** A control comparing two *different* widths is discharged by
   `decide` on a length mismatch and tests no wire content. Build a deliberately mis-wired mirror
   with the same atom count — and also show it has the **same T-count**, so it is on the record that
   a resource theorem cannot substitute for a wire-level control.
3. **Check for an existing certified object before writing a `flatMap`.** I re-derived `7·n` for the
   forward sweep when `gidney_adder_forward_with_propagation` already had it proved ∀ n and was
   atom-identical. The repair is to IDENTIFY the two, not delete either: the identification is
   strictly stronger and lets the library's SEMANTIC theorems reach the program.

**Also on the record:** `mxDescending`'s `H` is INVISIBLE to its own ∀-width theorems (`toEGate`
erases `H`; `eflat (.base .I) = []`), so they hold verbatim for a Z-basis gadget — `mxCells_eq_mzCells`
is literally `rfl`. Basis distinctions must be carried by `*_is_library` anchors, never by an `eflat`
theorem. This is the same class of defect as G1: five phase defects once survived 53 passing guards
because `runOn` moves no bits and cannot tell a phase gadget from `skip`.

---

## Part III — Trap register (each cost a build cycle; all are defeq/reduction failures)

1. `toEGate` binds the loop variable as `lo + k`; **`0 + k` is not defeq to `k`**.
   `simp only [Nat.zero_add]` before `rfl`.
2. `GPred.nonzero`/`testBit` evaluate to **Bool**, so a loop body's branch is `if (i != 0) = true` —
   a different `Decidable` instance from a `Prop` condition, and no `simp` lemma bridges them
   without unfolding. `show` the definitional form, then split on the **constructor**.
3. **`Nat.mul` and `Nat.add` recurse on their SECOND argument**, so `0 * c` and `0 + y` are stuck for
   a variable, while `y + 0` and `y * 1` reduce. Base cases of `sum_range_const`-style lemmas are
   NOT `rfl`.
4. `m + 1 - (k + 1)` is **not** defeq to `m - k` (`Nat.sub` also recurses on the second argument) —
   `Nat.succ_sub_succ` is a theorem.
5. **`mzPeep?` decides `b = Circ.cif c (.X q)` with `DecidableEq Circ`, which is STUCK on an
   abstract `GExpr` or on a `.lit` holding a Nat variable.** So `Circ.mz` lowers by `rfl` at a
   CONCRETE index but not symbolically — use `CircEGateBridge.toEGate_mz`. **Diagnostic signature:
   the concrete-width `decide` bridges pass while the ∀-width lemma fails "not a definitional
   equality".**
6. `cases s` on an abstract `String` cannot decide an env lookup — loop-variable names must be
   concrete in hypotheses.
7. Neither `List.foldl_congr`, `List.sum_map_const`, nor `List.sum_flatMap` exists in this Mathlib.
   Write the two-line private version.
8. **A descending loop and a head-peeling recursion consume opposite ends.** `mzList (q::qs) =
   seq (mzList qs) (mz q)` releases the head LAST while the loop counts DOWN, so `List.range_succ`
   does not line up. Fix: give the recursion a CLOSED FORM first (`eflat_mzList : eflat (mzList L) =
   L.reverse.map Sum.inr`), after which both sides peel the same end. `revCells`/`mzDesc` are the
   same device.

### The `Weld`-shape forcing

`Weld` fixes ONE `env` for all configurations. A ∀-width weld stated at `[("bits", bits), …]` — an
env that VARIES with width — cannot be used there. Pushing the width into the SYNTAX (`GExpr.lit`
for `GExpr.var`) fixes the env at `[]`, **but then the term contains a Nat variable and
`DecidableEq Circ` goes stuck, so `mzFragment … = true` stops being `decide`-able.**
Keep BOTH forms: `.var`+env for `rfl`-friendly fragment/peephole reduction, `.lit` for the `Weld`
interface. This is why `prog_tcount_forall` exists but the other four certificates do not yet.

---

## Part IV — Standing rules that constrain this work

* **Paper-faithful programs ONLY.** A resource gap is a DEFECT — delete the program. Never a caveat
  in a passing `#guard`.
* **Weld only the paper's ACTUAL circuit.** Verify object faithfulness BEFORE welding. (The GE2021
  instance of this rule: the paper is PER-WINDOW (Fig-2), so a per-bit object is simply the wrong
  circuit. Gidney2025 has its own version of this trap — see the defect register in Part VI.)
* **Count resources on the paper-faithful circuit only** — the MEASURED modexp and semiclassical
  QFT, never the reversible twin or coherent QFT.
* **`#guard` is `unsafe evalExpr` over a `partial def`** — evidence, not proof. `#verify_clean` is
  the gate. **Neither can see VACUITY**: an axiom-clean carried residual can still be vacuous.
  Require a non-degenerate joint witness.
* **Audit dischargeability, not just axioms.** Check transplanted hypotheses for degeneracy (a prior
  capstone forced `2^bits = 2N`, i.e. N a power of two, and applied to no odd N).
* **Compute the LIVE set from ALL build roots** before calling anything dead. A previous audit
  computed liveness from one root and nearly deleted 53 live modules.
* **Reuse before writing.** Survey existing code first; prefer citing a certified object to
  re-deriving its properties.
* **Never overlap Lean builds** (44GB leak). `LEAN_NUM_THREADS=2`.
* **Do not commit** unless the owner asks; leave work staged.

---

## Part V — The architecture you must conform to (measured at handoff, not quoted from memory)

### V.1 The two boundaries

`ARCHITECTURE.md:13-43` declares a **13-layer stack with dependencies pointing DOWN only**, and two
orthogonal boundaries: the FROZEN-PROGRAM boundary (§3, CODEOWNERS-gated) and the OBLIGATION
boundary `FormalRV/Contract/` (§3b).

### V.2 `FormalRV/Contract/` — what is actually there

* `Obligation.lean` — 654 lines, **0 theorems**, imports only `Mathlib.Order.Basic`. 8 structures +
  22 defs. Both structural invariants VERIFY today.
* `Transfer.lean` — 955 lines, ~63–82 theorems in 8 sections, imports only `Obligation`.
* `Instances/` — **six** modules (`GateIR`, `CircSyntax`, `CircIR`, `EGateIR`, `BaseComIR`,
  `CompilerIR`), supplying 6 `Interp`s, 5 `SeqOp`s, 8 cost models, ~150 lemmas.

⚠ **`Contract/Instances/CompilerIR.lean` is an ORPHAN** — nothing in the repo imports it, not even
`FormalRV/Contract.lean`, so its **34 `#verify_clean` gates never run**. Wire it up or delete it;
do not leave a third state.

⚠ `Contract/README.md:35-42` lists only four instance modules and claims the layer carries no
`#verify_clean`. Both are now false (35 gates live in BaseComIR + CompilerIR). Fix the doc.

### V.3 The rule that will actually bite: TIER IS MATCHED ON FILENAME

`scripts/check_layering.py:154-217` enforces
`OBLIGATION < TRANSFER < SYNTAX < SEMANTICS < TRANSLATION < CERTIFICATE < COMPOSITION`
**by filename**, in any gadget folder:

* `*/Layout.lean`, `*/Cost.lean` → **SYNTAX**
* `*/Functional.lean`, `*/Workspace.lean` → **CERTIFICATE**

So the `Spec / Contracts / Def / Functional / Ancilla / Layout / Cost / Certified` file names are
not cosmetic — they place the module in the tier lattice. Keep them.

⚠ **Only R1–R3 and R10–R11 are hard-enforced. `R7` has ZERO occurrences in the checker** — it is
aspirational. R4–R6 and R8 are warn-only. Do not assume the linter will catch a layering mistake.

### V.4 Documented numbers that are STALE (checked at handoff)

| doc | says | measured |
|---|---|---|
| `ARCHITECTURE.md:148` | 1601 modules | **1720–1721** `.lean` files |
| `HANDOFF_GE2021_PLAN.md:213` | 140 gates under `ProgramAdapters/GE2021/` | **~503–523** |
| `HANDOFF_GE2021_STEP2.md:12` | 649 gates | **914** under `ProgramAdapters/` |
| `Contract/README.md:27-28` | 30 instance gates (10/12/8) | 31 (**11**/12/8) |
| `CircEGateRail.lean:14-19` | `GE2021RunwayCertificate`: 46 thms / 0 Contract | **module no longer exists** — see VI.1 |

**Refresh these as you go.** A plan built on a stale audit is worthless, and this repo has produced
at least three.

---

## Part VI — Learning from GE2021: what to copy, what to fix, what NOT to copy

### VI.1 ★ A correction to carry forward

The widely-repeated claim *"`GE2021RunwayCertificate` has 46 theorems and ZERO Contract mentions"*
is **STALE**, and its source is a stale header table at `CircEGateRail.lean:14-19`. In HEAD that
module no longer exists: it was split into `GE2021/Runway/` (11 modules + facade, 71 theorems, 68
gates) which **does** carry Contract vocabulary — `LayoutSafe` at `Runway/Layout.lean:97`,
`FunctionalCorrect` at `Runway/ValueFold.lean:168`, `RestoresBorrowed`/`ResetSafe` at
`Runway/Workspace.lean:196,207`. Same story for `GE2021AdderCertificate` → `GE2021/Adder/*`
(5 files, 5/5 mention Contract).

**Only `GE2021QROMCertificate.lean` still matches the claim**: 7 theorems, 142 lines, zero Contract
vocabulary, all `by decide` on `Circ.runOn` at one configuration — and `GE2021/QROM.lean:20` says it
is "deliberately NOT split".

★ **GE2021's adapters use MORE Contract vocabulary than Gidney2025's do** (`FunctionalCorrect` ×36
vs ×5 by one count). On *conformance*, GE2021 is AHEAD. Gidney2025 is ahead on *abstraction*
(`Weld` + generic transports + the gadget template). The refactor should move each toward the other.

### VI.2 ★★★ The single largest anti-duplication win in the repo

GE2021's `LowersToReader` (`GE2021/QROM/Shipped/Lowering.lean:86`) **IS** `Gidney2025Keystone.Weld`
minus the `Cfg`-indexing and the `Pre` guard — and GE2021 carries **four hand-written transports**
along it (`denote_eq_reader_`, `functionalCorrect_`, `restoresBorrowed_`, `resetSafe_of_lowersToReader`)
that Keystone's five subsume.

And `Keystone.lean` is **fully generic**: its `Weld` and all five transports mention no Gidney25
identifier; its single Gidney25 import (`ModAddReg.Gidney.Certified`, line 38) is used by **no proof
term**. **Promote it to `ProgramAdapters/CircEGateWeld.lean`** beside `CircEGateRail`, drop the
import, and retire GE2021's four hand-written transports in favour of it. This is Milestone 1.

### VI.3 The ∀-width route is GE2021's, not mine — do not re-derive it

`GE2021/QROM/Forall/` (6 files, 32 theorems, 31 gates) already proves `qromX_eflat` at every address
depth by the identical `eflat_foldl_seq` route. `EGateFlatten.lean:27` says its own contents "moved
VERBATIM out of `GE2021QROMForall` §4". Gidney2025's `Forall.lean:6` already credits this. When
extending, check GE2021 first.

### VI.4 What GE2021 has that Gidney2025 LACKS — the real gap

| capability | GE2021 | Gidney2025 |
|---|---|---|
| axioms / `sorry` | **0 / 0** across 268 modules | 0 in the default build; **one real `sorry` at `Audit/Gidney2025/Capstone/CleanWiringCharSum.lean:118`**, in a module outside the default build |
| **NON-VACUITY WITNESS** | ★ `Capstone/GE2021JointWitness.lean:239` proves ELEVEN hypothesis bundles simultaneously at `N=3599=59·61, ℓ=3, m=6, d=59, g=2, r=1740, s=8`, with `EHNoWrap` and the analytic `hcm` **PROVED not assumed**, plus explicit non-degeneracy theorems (`nd_N_odd`, `nd_N_not_pow_two:268`, `nd_nX_ge_two`) | — |
| physical capstone applied with zero carried hypotheses | `Deviation/Resource/EHResourcePhysNonvacuous.lean:158` | — |
| classical post-processing | `Shor/EkeraHastad/` (12 modules) | out of scope by owner ruling |

★★★ **`GE2021JointWitness.lean` is the single most important file to imitate.** The standing rule is
*"audit dischargeability, not just axioms — an axiom-clean carried residual can still be VACUOUS."*
GE2021 discharges it properly; Gidney2025 has previously shipped a vacuous flagship AND a degenerate
capstone. **Every Gidney2025 capstone must end with a joint witness at concrete non-degenerate
parameters, plus explicit `nd_*` non-degeneracy theorems.**

### VI.5 What NOT to copy from GE2021

* **`Audit/GidneyEkera2021/` (142 modules, 1427 theorems) uses Contract vocabulary in ZERO
  declarations** — yet **128 of those 142 modules contain a hand-rolled `_frame` / `_clean` /
  `_preserves_workspace` lemma that literally IS `RestoresBorrowed` / `ReturnsZero` /
  `PreservesInvariant`.** That is 128 re-derivations of three obligations. Do not replicate it.
* **The resource column is in Contract vocabulary NOWHERE in GE2021**: zero instances of
  `ReturnsZero`, `AncillaRestored`, `CostBound`, `ExactCost`, `SpaceBound`, `CostModel`, `Additive`,
  `Refines`, or any `Certified` aggregate — all raw `Circ.costN?`/`EGate.tcount` equalities, even
  though `Contract.Instances.CircSyntax.costModel` (`CircSyntax.lean:804`) exists with
  `costAdditive`/`costBound_seq`/`exactCost_seq` and has **zero consumers repo-wide**.
  Gidney2025's `ModAddReg/Gidney/Cost.lean` is the only place in the repo that does this right.
* Two of GE2021's four build-gated headlines are **NOT witnessed**, and the repo's only concrete
  `EHMulConcreteSideConditions` instance (`Capstone/EkeraHastadEndToEnd.lean:237`) provably FAILS
  the fused capstone's `hw1 : 2^wEmax ≤ cm+rest` (32 ≰ 28). **A gated headline is not evidence.**

### VI.6 A structural gap that blocks both papers

**`Contract/Transfer.lean` has only a BINARY `Sequential` rule and NO LOOP RULE.** That is why
GE2021 had to write `Fold/Functional.mulAddFold_accumulates` — a paper-agnostic fold rule — on the
GE2021 side. Both papers need it, and my own earlier note records "no ancilla LOOP rule anywhere =
the real blocker". Promoting a loop/fold obligation rule into `Contract/Transfer.lean` is the
highest-leverage generic addition available.

---

## Part VII — Gidney2025: what is actually there

### VII.0 ★★★★★ THE FINDING THAT REORDERS EVERYTHING: THE CORRECTNESS CAPSTONE IS VACUOUS

**Verified this session, kernel-clean** — `FormalRV/Audit/Gidney2025/Capstone/CleanChainVacuity.lean`
(4 gates, now in the default build):

`ourBIdeal g h N 0 0 = (g^0·h^0) % N = 1 % N`, and `hNpq : N = p·q` with `2 ≤ p`, `2 ≤ q` forces
`N ≥ 4`, so it is `1`. Then `hfa` at `x = y = 0` gives `1 + W ≤ N/2^t`, while `hmask` with `0 < S`
gives `N/2^t ≤ S·(N/2^t) ≤ W`. Hence **`1 + W ≤ W`**.

Affected, all `#verify_clean`-gated:

| theorem | file:line |
|---|---|
| `ourEH_end_to_end_clean_final` — what `Gidney2025Core.lean:29` calls the paper-faithful capstone | `Capstone/CleanEndToEndFinal.lean:101` |
| `ourEH_end_to_end_clean_via_pin` | `Capstone/CleanEndToEndViaPin.lean:279` |
| `..._via_pin_hev_of_marginalIdentity` | `Capstone/CleanPeakLaw.lean:324` |
| `ourClean_hdef_from_pin` — degenerate: satisfiable only at `N = 1` | `Capstone/CleanEndToEndViaPin.lean:120` |
| `ourFullSeedOverlap_hov_deficit` — same | `Capstone/Overlap/RealFullOverlap.lean:332` |

**This is the SAME mechanism as the already-withdrawn `gidney25_welded_EH_end_to_end_unconditional`.**
`Shor/CFS/MaskVacuityCertificates.lean` documents it and certifies seven sites — **all seven in
`Shor/CFS/`; the `Audit/Gidney2025/Capstone/` chain was never swept.** `claims.yaml:41` still
records `correctness_theorem: null`, `status: resource_only_correctness_withdrawn` — which is now
the accurate reading.

⇒ **There is no Gidney2025 semantic-correctness result to refactor. It has to be rebuilt.** Treat
"refactor the semantic correctness proof" as: *establish one, non-vacuously, on the certified
program.* Everything below is ordered by that.

### VII.1 The structural finding: two disjoint developments

The closure of the correctness capstone is **558 modules and contains ZERO `Shor/Program/`, ZERO
`ProgramAdapters/`, ZERO `ModAddReg/`, ZERO `Contract/` modules.** The semantic proof and the
frozen-program/adapter layer **meet nowhere**. GE2021 has exactly this seam
(`GE2021/Seam/EndToEnd.lean`); Gidney2025 has no analogue.

A second instance of the same disease: `RealModexpComposed.lean:22-30` states in its own header
that the COUNTED object (`gidney2025RealModexp`, 736 656 750 Toffoli) and the VALUE-PROVED objects
(the `*Contig*` chain) "are different terms … and no bridge theorem relates the two families."
**Cost and semantics are proved about disjoint objects.**

### VII.2 Gadget map — 137 gadgets, 21 with any adapter theorem

| env | count | with adapter theorems |
|---|---|---|
| `directGadgets` (`Gidney2025Direct.lean:767-1274`) — the actual transcription `gLoop1`…`gQftMeasure` | 16 | **0** |
| `paperGadgets` (`Gidney2025Paper.lean:148-334`) | 7 | **0** |
| `vocabGadgets` (`Gidney2025Vocab.lean:31-298`) | 12 | partial |
| `gidneyGadgets` (`GidneyPrograms.lean:59-1320`) | 102 | 21, **all in the adder column** |

Verified column, exactly: 16 `*_is_library` anchors · ~14 `eflat_*` lowerings · 4 `decide` mirror
bridges + 5 negative controls · 9 `hasCall = false` guards · 6 welds to certified library `EGate`s ·
7 T-count theorems. Terminating in `eflat_kBodyX_object` (`Forall.lean:1576`) → `prog_tcount_forall`
(`ForallCertificates.lean:110`).

★★★ **THE CENTRAL GADGET GAP.** At all three keystone sites (`Direct:904/906, 977/979, 1048/1050`)
the program emits the SPLIT TRIO
`embed base (gidneyModAddSub) ; mxDescending ; embed base (gidneyModAddBack)`.
**`gidneyModAddSub` and `gidneyModAddBack` appear nowhere outside their definition files — no
anchor, no mirror, no weld, not even a `#guard`.** The two gadgets that *are* certified are both
off the shipped path: `gidneyModAddRegMeasKeep` appears in `Direct` only inside a `#guard`
(`Direct:2672`), and the unsplit `gidneyModAddRegMeas` is never called.
`Shipped.lean`'s header asserts the trio is definitionally the unsplit gadget (identical `eflat`,
62 atoms) — **but that is `#guard` evidence, not a theorem.** Closing it needs the missing
`eflat (shiftEGate k e)` primitive, because of the two `embed`s.

★ **The rail is structurally blind to measurement basis.** `mxCells_eq_mzCells` is `rfl`
(`Forall.lean:1390`) because `toEGate` erases `H`; `Shipped.lean:62,99` proves correctness only
after `eraseH`. So no `eflat`-level theorem can witness the X-basis fix that G1 was about. Basis
must be carried by `*_is_library` anchors — or by a denotation that sees phase.

### VII.3 Proof map — the conformance gap

* **0 of 113 `Audit/Gidney2025` modules mention `FormalRV.Contract`.** 1100 theorems / 841 gates in
  bespoke vocabulary. Only 4 Gidney2025 modules anywhere use the Contract layer, all adapters.
* Hand-rolled restatements of Contract obligations, by count: **68** `*_frame*`, **48**
  `*_wellTyped`, **7** `*_boundedBy`, **7** `*_returns_clean`, **3** `*_anc_clean`, **6**
  `*_restores`, **103** `tcount_*`/`toffoli_*`, **11** `*_channel` — and `BaseComIR.ChannelCorrect`
  says in its own docstring "every `_channel` theorem in the repo is an inhabitant of this".
* **Build-root hygiene:** 71/113 `Audit/Gidney2025` modules are in the default/CI build; 32 only
  from `Gidney2025Core`, 9 only from `Gidney2025Extensions`, 1 (`Recovery/Gidney25FaithfulPipeline`)
  from no root. **385 `#verify_clean` gates live in modules CI never compiles.**
* **The fast build target is not `sorry`-free**: the repo's only real `sorry`
  (`Capstone/CleanWiringCharSum.lean:118`) is imported by `Gidney2025Core`.

---

## Part VIII — Milestones

Ordered by dependency. Each is independently landable and independently verifiable.

### ★★★★★ THE ROOT CAUSE, AND THE REPAIR — established this session

**It is a MIS-INSTANTIATION, not a broken lemma, and the fix already exists in the repo.**

The generic engine

```lean
EHWeldedStateOverlap.ehGlobalLinearDeficit_le (D M : ℕ) … (hfa : ∀ e, base e + W ≤ D) …
                                              (hmask : S * N ≤ W)   -- Shor/CFS/EHWeldedStateOverlap.lean:207
```

is parametric in an **AMBIENT DIMENSION `D`** and a **SCALE `N`** as *separate* arguments. Its `hfa`
and `hmask` do not conflict: one bounds against the ambient register, the other scales the modulus.
**The Gidney2025 chain instantiates BOTH at `N / 2^t`**, collapsing them onto one quantity and
manufacturing the contradiction.

`Shor/CFS/MaskVacuityCertificates.lean:27-43` already states this diagnosis, and `:198` already
proves the repaired form `maskBundleFixed_of_ambient` — **for the CFS objects only. It was never
applied to `Audit/Gidney2025/Capstone/`.**

`CleanChainVacuity.ourCleanBundle_fixed_satisfiable` now carries the repair to the Gidney2025
objects: the same bundle with `hfa` bounding against a free ambient `D` is **satisfiable at
`N = 15 = 3·5`** — odd, composite, not a power of two. `ourBIdeal … < N` always, so once the ambient
register is `≥ N + W` wide the fit holds with room to spare.

★ GE2021 never had this defect: its value-fit bounds against a FREE REGISTER CAPACITY
`2^(cm+rest)` (`GE2021CapstoneBundles.lean:131-139`) and its separation condition
`EHPadBeatsFloor.hcm` puts the pad in the DENOMINATOR, so growing it makes the condition *easier*.
Both keep an ambient parameter free. **That is the property to restore.**

⇒ **The concrete repair, in order:** re-derive `RealFullOverlap.ourFullSeedOverlap_hov_deficit`
with `D` kept free (do NOT instantiate it at `N / 2^t`), then `ourClean_hdef_from_pin`, then the
three capstones above it. Each should end up looking like `maskBundleFixed_of_ambient`.

### M0 — Make the vacuity visible, and finish the sweep ◐ *(sweep DONE 2026-07-29; repair not)*
`CleanChainVacuity.lean` is landed and in CI. **The sweep is now complete and found 5 sites beyond
the handoff's list** — see session log part 2:
* 4 in `Shor/CFS/`, N-SPACE form, ALL in the default build, certified in
  `MaskVacuityCertificates.lean` §4 (17 new gates).
* 1 more in `Audit/Gidney2025/` (`ourRealOverlap_hov_deficit_of_pin`), certified as
  `CleanChainVacuity.sixth_site_of_pin_vacuous`.

⚠ Total contradictory-bundle declarations now certified: **7 (quotient, CFS) + 4 (N-space, CFS) +
6 (Gidney2025)**. The syntactic sweep criterion also hits four wrapper theorems that are
SATISFIABLE (free base function) and nine that carry `hfa` without `hmask` — those are not defects.

**Remaining:** the restatement half — every vacuous theorem still ships a passing gate on an empty
statement. That is the D-free repair, scoped in the session log and NOT landed.
*Done when:* no theorem carries an unsatisfiable bundle, and each one that did is either removed or
has a witness (M4).

### M1 — Promote `Keystone` and retire the duplicate transports ✅ *(2026-07-29)*
One `Weld` definition repo-wide (`ProgramAdapters/CircEGateWeld.lean`); `Keystone.lean` is an
`export` shim; `LowersToReader` is proved to BE `Weld`; GE2021's four transports keep their
statements (six consumers) and their duplicated logic is gone. Gates 5 → 21 in the affected files.
⚠ Two premises of this milestone were wrong — see **corrections 1 and 2** in the session log. The
duplication was actually retired by adding the missing **configuration-reindexing** rule
(`Contract` §1b), not by deleting theorems.

### M2 — `mzOnly (kProgX bits p) = true`, compositionally
The one lemma blocking four of five ∀-width certificates. `mzOnly_mzPeepOf` + `mz_eq_mzPeepOf` at
each `Circ.mz`; constructor-mismatch reduction everywhere else. *Done when:* `functionalCorrect`,
`returnsZero`, `resetSafe`, `restoresBorrowed` all hold at ∀ width in `ForallCertificates.lean`.

### M3 — `eflat (shiftEGate k e)`, then certify the SHIPPED trio
No lemma anywhere relates `eflat`/`gflat` to `shiftEGate`/`shiftGate` (repo-wide grep is empty).
Note there are **three** copies of `shiftGate`; the third
(`ObliviousRunwayAdder/ParallelDepth/Shift.lean:28`) carries `cuccaro_circuit_shift:177`, the
certified fact a ∀-piece weld wants. *Done when:* `gidneyModAddSub`/`gidneyModAddBack` have
anchors, mirrors and a weld, and the trio↔unsplit identity is a THEOREM not a `#guard`.

### ★★★★★ M4 SESSION RESULT (2026-07-29 part 4) — THE CAPSTONE IS NON-VACUOUS BUT **DEGENERATE**

Default root **9929 jobs / 6181 gates / 0 rejections**; `Gidney2025Core` green; layering OK.

**Landed** — `Capstone/CleanJointWitness.lean` (23 gates, IN THE DEFAULT BUILD):

1. **The arithmetic bundle is INHABITED** (`clean_arithmetic_bundle_satisfiable`) — 26 hypotheses at
   `N = 15 = 3·5`, `ell=1, m=6, Δ=5, tE=3, τ=3`, `S=32, eps=1, W=512, nn=8`, with `hWfit`,
   `hcp_band_lo`, `hL*below` and `hnw` all TIGHT. Plus `nd_*` non-degeneracy of the modulus.
2. **★ THE ANALYTIC TRIO IS NOW PROVED, NOT CARRIED** (`analytic_trio_discharged_at_witness`) —
   the GE2021 standard. Route: `idealTauPlusEkeraSuccess_ge_of_decomposition` fed
   `IdealLemma1TauPlus_closed` + `IdealLemma2BalancedPlus_closed`, whose hypotheses are exactly the
   arithmetic facts §2 witnesses. Floor `= ekeraGoodFactor 3 * ekeraBalancedFactor 5 3 3 =
   7989/12288`, and `2·√(2·(1/32)) = 1/2 ≤ 7989/12288` is proved exactly.
   Two new REUSABLE lemmas in `Shor/CFS/EkeraSuccess.lean`: `ekeraGoodFactor_pos` (τ ≥ 2),
   `ekeraBalancedFactor_pos` (Δ < 2(t−1)+τ). Neither existed — the file had only `_nonneg`/`_le_one`,
   which for a `max 0 (…)` say nothing, so any capstone carrying `0 < idealFloor` was unfalsifiable.

3. **★★★★★ AND THE FINDING THAT MATTERS MORE THAN THE WITNESS.**
   The repaired bundle is **not contradictory** — but it is **FORCED-DEGENERATE**. Machine-checked
   in §6 of that module:

   * `hbody : Gate.WellTyped dimBody (perPrimeBodyFullRev … accBase4 … nn … numWin4)` with
     `numWin4 ≥ 1` puts `Gate.CX (accBase4 + nn) flagPos4` in the term
     (`Loop4FullRev.lean:337` → `ContigReduceFullRev.lean:381`), and `Gate.WellTyped`
     (`GateToUCom.lean:112`) then demands `accBase4 + nn < dimBody`.
   * The capstone also carries `hacc4 : accBase4 = dimBody`.
   * ⇒ `dimBody + nn < dimBody`. **Impossible.** So every model has `numWin4 = 0`: the
     modular-exponentiation oracle computes nothing, and `ourReadout ≡ 0`
     (`degenerate_readout_is_zero`).

   Gated as `contigReduce_wellTyped_forces_acc_lt`, `loop4_window_impossible_under_hacc4`,
   `degenerate_readout_is_zero`. ★ Corroboration from the repo itself: the INTENDED provider of
   `hbody` — `CleanBodyWellTyped.perPrimeBodyFullRev_wellTyped` — carries
   `accBase + n < flagPos4 < dim`, so **the capstone's own layout equation makes its own provider
   inapplicable.**

   ⇒ This is the same class as the vanilla-Shor power-of-two degeneracy: no vacuity certificate
   catches it and `#verify_clean` is blind to it. **`hdist`/`hdistN` being dischargeable at this
   witness is the SIGNATURE of the degeneracy, not evidence about Assumption 2.**

   **NEXT ACTION (was not `hid`, is now this):** repair the layout so `accBase4 < dimBody` with room
   for the loop4 band — i.e. drop `hacc4` in favour of the provider's
   `accBase4 + (nn+1) ≤ flagPos4 < dimBody` — then re-witness. Until then, **do not cite
   `clean_arithmetic_bundle_satisfiable` as evidence the capstone says anything about a real
   oracle**; it is scoped to the arithmetic column and §6 says why that scope cannot be widened.

   Also fixed this session: `hsW`/`hsfit` were DEAD binders in the capstone (no proof step consumed
   them) — deleted; and two stale docstrings (`CleanEndToEndFinal:30`, `CleanChainVacuity:45-48`)
   that still described the pre-repair hypothesis list, one of which this session created.

### M4 — A non-vacuous semantic capstone, with a joint witness
**Imitate `GE2021JointWitness.lean` exactly**: one module proving every hypothesis bundle
simultaneously at concrete parameters, with the analytic conditions PROVED not assumed, plus
explicit `nd_*` non-degeneracy theorems (`nd_N_odd`, `nd_N_not_pow_two`, …).
*Done when:* a Gidney2025 capstone exists whose hypotheses are jointly satisfied at a stated
non-degenerate instance, gated.

### M5 — The seam, and the cost↔semantics bridge
Build the Gidney2025 analogue of `GE2021/Seam/EndToEnd.lean` connecting the 558-module semantic
development to the adapter/program layer, and a bridge theorem relating `gidney2025RealModexp` (the
counted object) to the `*Contig*` chain (the value-proved objects). *Done when:* the capstone's
closure contains `Shor/Program/` modules, and one theorem mentions both object families.

### M6 — Migrate `Audit/Gidney2025` onto Contract vocabulary
Replace the hand-rolled families with obligations: `*_frame*` → `PreservesInvariant`,
`*_returns_clean`/`*_anc_clean` → `ReturnsZero`/`AncillaRestored`, `*_restores` →
`RestoresBorrowed`, `*_boundedBy` → `LayoutSafe`/`SpaceBound`, `*_channel` →
`BaseComIR.ChannelCorrect`, `tcount_*`/`toffoli_*` → `ExactCost`/`CostBound` via
`CircSyntax.costModel` (**zero consumers repo-wide today**). Use GE2021's obligation-BUNDLE pattern
(a structure with one named field per obligation, so a missing supplier is visible).
*Done when:* the 103 raw cost equalities are `ExactCost`/`CostBound`, and no module re-derives an
obligation Contract already names.

### M7 — Build-root hygiene ◐ *(CompilerIR done 2026-07-29)*
`Contract/Instances/CompilerIR.lean` — repaired (it was BROKEN, not merely orphaned; see
**correction 3**) and wired into `FormalRV/Contract.lean`; its 34 gates now run.
**Remaining:** 55 Gidney2025 modules outside the default build carrying 385 ungated-in-CI gates,
and `GE2021/Fold/Invariant.lean` in no root. ★ Treat every one of them as *possibly broken*, not
merely unrun — that is what CompilerIR turned out to be. *Done when:* every module is in exactly
one root's closure or deleted, and CI compiles every `#verify_clean`.

### M8 — A LOOP/FOLD rule in `Contract/Transfer.lean` ✅ *(2026-07-29)*
`Transfer.lean` §4b + `Obligation.lean` §7b (`foldRun`). Four rules: the index-guarded invariant
rule, the plain invariant rule, the accumulation rule, and the `inv = True` degenerate form that
records GE2021's `word ≡ 0` trap. Cited by GE2021's value column, GE2021's workspace column (via
`CircIR.foldl_invariant`, whose induction moved into the generic rule) and by Gidney2025. ⚠ See
**correction 4** — the invariant half already existed; the accumulation and guarded forms did not.

---

## Part IX — How to work here

* `LEAN_NUM_THREADS=2`, `-M 8000`. **Never overlap builds.** Full root ≈ 9918 jobs.
* Delegate READ-ONLY surveys to parallel agents; forbid them from building. Do the edits yourself,
  serially.
* Prefer `#verify_clean` over `#guard`. Prefer a `decide` over `eflat` to a `decide` over
  `EGate.applyNat` (the latter is the exponential closure chain `EGateFlatten` exists to avoid).
* **Verify agent findings before acting on them.** The vacuity claim in VII.0 was reported by a
  subagent and is stated here only because it was independently re-derived kernel-clean.
* Do not commit unless asked. Leave work staged.
