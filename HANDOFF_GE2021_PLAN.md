# GE2021 (Gidney–Ekerå, arXiv:1905.09749) — refactor plan, milestones, and REUSE MAP

Written 2026-07-28. Scope: **the GE2021 paper only.**

This document is the working plan. Its centre is §3, the **reuse map**: for each gadget and each
proof obligation, the existing repo theorem that discharges it, with `file:line` and the adaptation
required. It was produced by reading the codebase, and every reuse claim was put to an adversarial
checker; rows the checker corrected are marked ⚠ and the correction, not the original mapping, is
what appears.

Companions: `HANDOFF_GE2021_REFACTOR.md` (design rationale + session history),
`FormalRV/Contract/README.md` (tier hierarchy, authoritative), `HANDOFF_GE2021_PROMPT.md` (the
agent prompt).

| § | what it is | when you need it |
|---|---|---|
| 1 | measured state | once, at the start |
| 2 | the two design facts (`expand` vs `instantiate`; why `gLaRunwayAt` never fully expands) | before writing any composite |
| **3** | **THE REUSE MAP** — per (gadget × obligation): the existing theorem @ `file:line`, its scope, whether it is live, and the adaptation needed. Three arms (A modexp, B coset-prep, C exponent/QFT), each followed by numbered findings **A-1…A-8, B-1…, C-1…C-4** | **every time you pick up a task** |
| 4 | templates — the single best module to copy per obligation column, plus one ANTI-template | when starting a new module |
| 5 | the two crux answers (workspace `seq` rules; density `Interp`) — both machine-checked | before pricing the ancilla or semantics work |
| **6** | **the work list — 21 numbered items in 4 tiers, dependency-ordered**, with a "which unblocks which" map | this is the milestone list; work top-down |
| 7 | orphaned-but-useful proofs (import, don't rewrite) and GHOSTS (cited but nonexistent) | before believing any docstring |
| 8 | traps that each cost real time | read once, re-read when stuck |
| 9 | object defects — decisions, not proofs | before claiming paper-faithfulness |
| 10 | what this refactor does NOT deliver | before writing any summary |

---

## 0. SESSION LOG — 2026-07-28 (second session). READ THIS BEFORE §3.

**Tier 1 (items 1–7) is DONE. Tier 2 items 8, 9, 11 and 14 are DONE.**  ⚠ **Item 15 is NOT done** —
see correction 3 below; what landed is its prerequisite (the loop rule), not its payload. The full CI target
`lake build FormalRV` is green (9830 jobs), all three checkers exit 0, zero `sorry`, zero
`native_decide`, zero rejected gates.

**Item 14 changed the repo's shape**: six ORPHANED modules — `FormalRV/Shor/RunwayWindowed/`
`{Capstone, GateShift, RunwayFold, RunwayMulCorrect, RunwayNoOverflow, RunwayShift}`, ~1600 lines
carrying the whole runway VALUE stack — were outside the build's import closure, therefore *not
compiled by the default build* and carrying **zero `#verify_clean`**. They are now live and gated
(new aggregator `FormalRV/Shor/RunwayWindowed.lean`, 27 gates + an anti-vacuity witness for
`segPadded`). Orphan count 105 → 99. Measured before wiring: the cluster is self-contained — every
external dependency was already live.

That import immediately unblocked item 9: `RunwayShift.runwayAddKAt_downshift` is what lets the
base-0 `runwayAddK_preserves_IterReady` reach the based `runwayAddKAt` without re-deriving the
induction.

### Two plan rows were REFUTED by measurement — the corrections outrank the rows below

1. **⚠ §3 Arm A, `gMultiplyAddRw | resource`, and §6 item 5 are WRONG.** They say
   `cost_forRange_const` is "the right rule here". It is not: its hypothesis is **unsatisfiable**
   for that loop. Measured at `w=3, W=6, bits=6, gSep=2, pieceLen=3, numWin=2` —
   window 0 costs `cliff = 135`, window 1 costs `cliff = 136`, the fold costs `cliff = 271 ≠ 270`.
   Cause: each window reads a different table slice `tOff = (m·numWin + k)·tSize`, and
   `maskedPhaseFlips` branches on table bits, so the Clifford count is **data-dependent**.
   `Circ.instantiate` unrolls a `forRange` and evaluates each `ite` at the bound index
   (`GateLang.lean:1173–1177`), which is why the two windows are different terms.
   The **Toffoli** count is constant, and Toffolis are the headline metric. New rule:
   `CircCostLoops.toff_forRange_const` — index-dependent body cost, constancy demanded of the
   `.toff` PROJECTION only. Kernel refutation of the old row:
   `GE2021FoldCost.shipped_fold_cost_is_not_a_scale` (271 is odd, so no `costScale 2 C` fits).
   The same failure recurs at the modexp level for an independent second reason (the prep stage's
   rotation count grows with `m`), so `toff_forRange_const` is the rule at **both** fold levels.
2. **✔ Note B-1(a) is RESOLVED: `relocAdder` DOES belong in a GE2021 map.** Traced from the
   shipped program: `ge2021FullShor → cosetPrepFromZero → mulInPlaceConst → mulAccConst →
   {ctrlAddConst, addConstInto} → relocAdder`. `GE2021Paper.lean` not naming it is a fact about
   that file — the coset prep is *defined* in `GidneyPrograms.lean` and *called* from
   `GE2021Paper.lean`. The rest of B-1 (object mismatch, loop constructors, contract shape) stands.

### Two MORE plan rows corrected (items 9 and 10)

3. **⚠ §6 item 9 prescribes the WRONG INVARIANT.** It says to use "`kCleanAt` (`ValueGate.lean:65`)
   as the invariant". **`kClean` is not an invariant of the runway adder and cannot be made one** —
   the repo says so itself at `RunwayAdderMultiAdd/Preserve.lean:40-45`: "`IterReady` … does NOT
   require the runways clean — **the runways accumulate the deferred carries across the run**".
   That is the entire point of an oblivious carry runway: the runway bit is *supposed* to end
   dirty. `kClean` is an INPUT condition; the re-establishable invariant is the strictly weaker
   two-condition `IterReady`, and `IterReady_of_kClean` (`Headline.lean:89`) is the one-way
   implication. A `PreservesInvariant` at `kCleanAt` would be **FALSE**, not merely unprovable.
   `Runway/Workspace.lean` proves both directions of that (`kClean_strictly_stronger`).
4. **⚠ Note A-7's ARITHMETIC is confirmed; its CONCLUSION is overstated.** Re-derived from
   `GE2021Paper.lean:199-224`: `addrBase k = qStart + regWidth + 1 + k·2w`, `ppLow k = addrBase k
   + 2w`, so `ppLow k = addrBase (k+1)` **exactly** — the plan is right about the equation. But
   A-7 concludes "the fold and any `RestoresBorrowed`/`PreservesInvariant` over `k` will break",
   and that does not follow. The windows run **sequentially** (`gMultiplyAddRw` is a `forRange`),
   and `ge2021Unlookup` step (4) RELEASES both power products *inside* window `k`
   (`GidneyPrograms.lean:600-604`, `powerProductRelease` ×2) before window `k+1` begins. So the
   overlap is deliberate, correct **wire reuse**, not a collision.
   What it actually rules out is a per-window *disjointness* argument. The correct design is an
   *ordering* argument: window `k`'s pp region is released before window `k+1` loads its address
   there. ⚠ And the release is MEASUREMENT-based (X-basis measure + CZ fixup), so the right
   obligation is the `reset` role / `ResetSafe`, **not** `clean` / `ReturnsZero` — the distinction
   the `Contract` vocabulary already draws, and which `GE2021/QROM/Workspace.lean` already
   instantiates non-vacuously.

### ⚠ THREE CORRECTIONS TO THIS SESSION'S OWN WORK, found by adversarial verification

The Tier-2 work above was put to a 6-way read-only recon + 18 adversarial verifiers (three lenses:
vacuity, existence, rail-mismatch) + a completeness critic. It caught three real defects in what
this session had already shipped. All three are now fixed; they are recorded because the *class*
of error matters more than the instances.

1. **An anti-vacuity witness that was itself vacuous.** `RunwayWindowed.lean`'s
   `segPadded_four_windows_witness` was stated at `y = 0`, at which all four windows contribute
   `0` — and at those parameters `segPadded` in fact holds for EVERY `y` (max sum 10 < bound 16),
   so it exhibited a tautology, not a side condition. The companion `segPadded_bound_is_real` never
   mentioned `segPadded` at all. **Fixed**: the witness now uses `y = 15` (window words `1,2,4,3`,
   all nonzero), and `segPadded_can_fail : ¬ segPadded 1 3 3 7 2 4 15` (words `3,6,5,3`, sum
   `17 ≥ 16`) is the negative half — at parameters satisfying every other hypothesis of the top
   theorem. *A positive witness alone cannot show a guard is contingent.*
2. **A role-inhabitance witness about the wrong predicate.** `rwAdder_borrowed_inhabited` asserted
   `∃ p, (p < 5 ∨ …)` — a fact about an arithmetic disjunction that says nothing about the role the
   certificate uses. **Fixed**: the roles are now a named `rwRoles` def, the witness is about
   `(rwRoles …).borrowed`, and `rwAdder_borrowed_not_everything` shows the role is not everything.
3. **A module mislabelled as an item it does not do.** `Fold/Workspace.lean` was headed "plan item
   15". It is not: item 15 is porting `multiplyAddAt_consumed_fold` + M1/M2/M3, which are stated on
   the **EGate rail** (`EGate.applyNat (seqAll …)`), while that module is `Circ.denote`. **Fixed**:
   relabelled as the *prerequisite* of item 15, and **item 15 is reopened**.

### One further plan row corrected, and one cheap win the plan's own §3 named but nobody used

5. **⚠ §6's "which unblocks which" is wrong about item 14.** It is not a prerequisite of the fold
   semantics: the imported payload is `Gate`-valued and, as §3's own row `:210` says, the object it
   is about is **not** the shipped `unaryQROMSeg + ge2021Unlookup`. Item 14 buys a value ORACLE and
   a base-shift bridge — it did unblock item 9, and nothing else. Also: the whole imported stack is
   a purely CLASSICAL reversible-Boolean theory (`Gate` is `I | X | CX | CCX | seq`), so it buys
   GE2021 the classical value semantics of the runway multiplier, never a quantum correctness
   statement. And `segPadded` is generically FALSE at GE2021 scale (measured: every segment
   violates it at `n = 128, gSep = 16`), which is what the `2^(gSep+1) → 2^pieceLen` generalisation
   is for.
6. **★ A ∀-parameter fold cost that does NOT wait on item 17.** §3 Arm A's row "resource (EGate
   acceptance shape)" was never used. Item 1's `toEGate_forRange_foldl_map` makes it fire: the
   lowered `forRange` **is** `WindowedComposed.seqAll` definitionally, so `tcount_seqAll_const`
   applies. New module `GE2021/Fold/EGateCost.lean` proves `EGate.tcount (toEGate … mulAddFold …)
   = numWin · c` at all parameters — and its per-window hypothesis is discharged by
   `toffoli_unaryQROMAt`, which is *already* ∀-parameter, so this route is not blocked on the QROM
   induction the `costN?` route waits for. ⚠ It is a T-COUNT; `tcount_ccx_is_seven` and
   `costN_ccx_is_one_toffoli` state the gap to the paper's ledger as Props.

### ⚠ Stale line numbers in §3 — verified this session, will otherwise be chased

`mzOnly_rejects_mzRecord` is `CircEGateBridge.lean:623`, not `:504`; `segProg_not_classicalFree` is
`:667`, not `:548`; `denote_eq_toEGate` is `:369`, not `:293`; `denote_eq_toEGate_of_mzFragment` is
`:492`, not `:416`. (These moved because item 1 inserted §5b into that file.) §3's line numbers for
notes A-1/A-3/A-7 are off by 2–15 throughout; the *content* of all three was re-verified and holds.

### §7 GHOSTS that are no longer ghosts

`toEGate_forRange_fixed` · `restoresBorrowed_seq_of_stages` · `resetSafe_seq_of_stages` ·
`ancillaRestored_seq_of_stages` · `PreservesInvariant.imp` — **all now exist and are gated.**
Still ghosts: `Circ.expandAt`, `Circ.wires_substE`, `confinedIn_of_confinedTo`,
`RecMarginalScratch.recCrzFold_id_of_wire0_support`.

### §5 crux answers, both now settled in code

* **(a)** All three "cost to close" items are done: `resetSafe_seq_of_stages` (verbatim copy),
  `restoresBorrowed_seq_of_stages` (two-sided — the one-sided shape is UNSOUND for it, and the
  module says why), and **the loop rule**, which landed as
  `CircIR.preservesInvariant_forRange` / `_forRangeDown` / `applyNat_forRange_invariant` over
  `Circ.denote`'s own `List.foldl`. All four fire on a real non-degenerate program in
  `ProgramAdapters/Workspace/Witness.lean`.
* **(b) The falsification test PASSED, all three rows, first try.** `measuredUnaryPipeline_channel`
  as `FunctionalCorrect`, `good_outcome_density_transport` as `PreservesInvariant`,
  `recordMeas_ctrl_reset` as `PreservesInvariant` — each with proof term
  `fun c hc => <the existing theorem>` and nothing else. See
  `ProgramAdapters/GE2021/Density/Witness.lean`.

### One plan request that does NOT work

§3 Arm C asks for the three qubit-recycling `#guard`s (`GE2021Paper.lean:1493/:1506/:1517`) to be
restated as Props. **They do not `decide`.** Each routes through `Circ.wires` / `Circ.writeWires`
over the whole 901-wire instantiated program; the kernel hits `maxHeartbeats` on the `.length`
goals and `deep recursion detected` on `wireBound`, and no `maxRecDepth` raise gets past it. The
evaluator agrees with the guards (2 live exponent qubits, 6 record slots, `wireBound = 901`,
reproduced this session) but that is not a proof. Closing them needs a structural
`wires`-of-`forRange` lemma — Tier-2 item 10 work, left open rather than forced with
`native_decide`. What DID close by `decide`: `classicalSlotsOK` and `hasCall` on
`ge2021FullShorInst`, and `wellScoped` by `rfl` (`GE2021/FullProgram/Layout.lean`).

### New modules (all `git add`ed, none committed)

| module | tier | what it discharges |
|---|---|---|
| `Contract/Instances/BaseComIR.lean` | SEMANTICS | the density-channel `Interp`; `ChannelCorrect` / `DensityInvariant` |
| `ProgramAdapters/Workspace/Witness.lean` | COMPOSITION | gates + firing witnesses for the 4 new `Transfer` rules and the 7 new loop rules |
| `ProgramAdapters/GE2021/Density/Witness.lean` | COMPOSITION | the 3-theorem falsification test; gates for `BaseComIR` |
| `ProgramAdapters/GE2021/ExpArm/{Bodies,Cost}.lean` | SYNTAX | ★ `GE2021Paper.lean:1069`'s "the semi-classical QFT is TOFFOLI-FREE" as a ∀-parameter theorem |
| `ProgramAdapters/GE2021/Fold/{Bodies,Cost}.lean` | SYNTAX | Arm-A fold Toffoli algebra + the `.call`-trap refutations + the `cost_forRange_const` refutation |
| `ProgramAdapters/GE2021/Modexp/Cost.lean` | SYNTAX | ★ the modexp's Toffoli count `= numMults · T`, with the exponent arm's zero contribution PROVED |
| `ProgramAdapters/GE2021/FullProgram/Layout.lean` | SYNTAX | `classicalSlotsOK` + `wellScoped` + `hasCall` on the whole program |
| `ProgramAdapters/GE2021/Readout/{Bodies,Functional}.lean` | SYNTAX / CERTIFICATE | ★ the readout welded to an `EGate` measure-sweep at ALL parameters (first consumer of `toEGate_forRange_fixed`) |
| `ProgramAdapters/GE2021/Coset/Anchor.lean` | CERTIFICATE | first Props about the coset arm at all; MAJ/UMA/`cPrepConst`/`cPrepMasked` cross-IR; `tcount reloc = 14n` |
| `Shor/RunwayWindowed.lean` | (outside the tree) | item 14: the six orphans made live, 27 gates, `segPadded` anti-vacuity |
| `ProgramAdapters/GE2021/Runway/Workspace.lean` | CERTIFICATE | ★ item 9: `IterReadyAt` preserved ∀-state, the two-sided frame, `PreservesInvariant` + `RestoresBorrowed` for the shipped adder |
| `ProgramAdapters/GE2021/Fold/Workspace.lean` | CERTIFICATE | the fold's ancilla loop rule (item 15's PREREQUISITE, not item 15) — per-window invariant ⇒ fold invariant, both rails, plus the `.call`-trap refutation |
| `ProgramAdapters/GE2021/Fold/EGateCost.lean` | CERTIFICATE | ★ the fold's T-count on the EGate rail — the one ∀-parameter fold cost that does NOT wait on item 17 |

Edited in place: `CircEGateBridge` (+7), `CircCostLoops` (+1 rule), `CircBaseComBridge` (+2),
`CircRecordChannel` (+3), `Contract/Transfer.lean` (+4), `Contract/Instances/CircIR.lean` (+7).

---

## 1. Measured state

```
LEAN_NUM_THREADS=2 lake build FormalRV.Shor.ProgramAdapters   → 3830 jobs, green
scripts/{check_layering,check_closure,check_claims}.py        → all exit 0
```

| | count |
|---|---|
| `#verify_clean` gates under `ProgramAdapters/GE2021/` | **140** |
| `#verify_clean` gates under `ProgramAdapters/` total | 315 |
| Reusable lemmas in `Contract/Instances/CircSyntax.lean` | 71 |
| `sorry` / `native_decide` in the new tree | **0** |
| Theorems in `FormalRV/Shor/Program/GE2021Paper.lean` | **0** (99 `#guard`s) |

Done, gated, one obligation per module: `powerProduct` / `powerProductRelease` /
`maskedPhaseFlips` (cost + wiring), `ge2021Unlookup` (composite cost, which proves the repo's own
`phaseupToff` — previously a `#guard` at 8 tuples), `gRunwayAdd` (cost + wiring + `Represents`),
the QROM read (functional + workspace + cost, at the shipped configuration).

Everything above the lookup-add, the exponent/QFT arm, and the whole coset-prep arm are untouched.

---

## 2. The two design facts that determine everything

### 2a. The composite idiom is `expand` + `rfl`, not `instantiate`

`Circ.expand` substitutes EXPRESSIONS and evaluates nothing, so it yields one fixed AST and the
anchor closes by `rfl` (`unlkAt_is_expansion` @ `Unlookup/Bodies.lean`, `Runway/Base.rwAdder_eq`). For that to work a body
**must take `GExpr` parameters** — a body hard-coding `.var "k"` cannot be instantiated at a call
site passing compound arguments, and `gLaRunwayAt` passes `posBase = q+2`,
`segStride = 2·pieceLen+1`.

⚠ Cost generalises freely this way (gate class ignores wire names — that is why every
`cost_forRange_const` premise closes with `fun _ => rfl`). **Layout does not**: a parameter
expression may mention the loop binder, so weakening past a binder is not free.

### 2b. `gLaRunwayAt` can never be fully expanded

`(Circ.expand env f (.call "gLaRunwayAt" …)).hasCall = true` at **every** fuel — `unaryQROMSeg` is
self-recursive and `expand` has no environment to resolve its base-case `ite`. So `Circ.cost?` of
the lookup-add is `none` at symbolic parameters; the QROM stage is a **named residual** a composite
takes as a hypothesis. This is why the repo's own `rwToff` goes through `instG` and its guard is
per-tuple.

⚠ The `GateLang` docstring prescribing `expandAt` for this is a **lie** — no such function exists.

---

## 3. THE REUSE TABLE

**Legend.** scope: `∀` = forall-parameters · `1cfg` = one configuration · `—` = n/a. live: ✔ in the import closure of `FormalRV.lean` · ✘ orphaned. **BUILD** = no counterpart exists; cost given. Rows marked ⚠ were **corrected or demoted by an adversarial check** — the check outranks the original mapping.

Liveness note: the survey passes report between 1548 and 1564 live modules of ~1666 (≈105–118 orphans). The spread is between passes, not between claims. Recompute the closure before relying on a count; every *individual* module cited below was confirmed live except those in §5.

---

### Arm A — modexp fold layers

Gadgets: `gLaRwAt` @ `FormalRV/Shor/Program/GE2021Paper.lean:195` · `gMultiplyAddRw` @ `:227` · `gMultiplicationRw` @ `:235` · `gModExpRwLoaded` @ `:415`. **`GE2021Paper.lean` contains 0 theorems and 99 `#guard`s** (`grep -c '^theorem \|^lemma '` → 0). No theorem anywhere in the repo names any of the four gadgets (6 hits, all docstring prose).

| gadget | obligation | reuse this (name @ file:line) | scope | live | adaptation needed |
|---|---|---|---|---|---|
| ALL FOUR | *precondition, read first* | `Circ.wires` @ `GateLang.lean:705`, catch-all arm at `:723`; `Circ.costN?` `.call ⇒ none` @ `GateLang.lean:1085` | ∀ | ✔ | **Not a reuse — a trap.** Verified by reading the source: an unexpanded `.call` contributes **zero wires and no cost**. Every fold theorem must be about `Circ.expand`/`Circ.instantiate`, paired with a `hasCall = false` obligation, or it is a true statement about the identity circuit. |
| ALL FOUR | file shape | `rwAdder` @ `ProgramAdapters/GE2021/Runway/Base.lean:71`; `rwAdder_eq` @ `:92`; `basisDefined/classicalFree/ctrlFree/hasCall` @ `:98–101` | ∀ | ✔ | Clone: expand once, pin the AST by `rfl`, then the four Bool facts by `rfl`. ⚠ `Circ.expand` **cannot** resolve `unaryQROMSeg` (self-recursive under `ite`; `GateLang.lean:428–433`) — `hasCall = true` at every fuel. `expandAt`, prescribed by that docstring, **does not exist** (grep: docstring line only; nearest real fn `Circ.pevalAt` @ `GateLang.lean:486`). |
| gLaRwAt | wiring | ⚠ `CircIR.confinedIn` @ `Contract/Instances/CircSyntax.lean:543` + `_seq` `:556`, `_mono` `:552`, `confinedTo_of_confinedIn` `:546`, loops `:565/:574/:583`, `ite` `:595`, `cif` `:608`, `ctrl` `:616`, leaves `:626–:667` | ∀ | ✔ | Tool choice (set, not interval) is right; the *stated discharge is refuted*. See notes **A-1**, **A-2**, **A-3**. Net: the ctrl wire must be in the set or the goal is FALSE; `confinedIn_seq` cannot cross a `.call`. |
| gLaRwAt | wiring (factor 2 of 3) | ⚠ `gRunwayAdd_confined` @ `GE2021/Runway/Layout.lean:65`; `gRunwayAdd_layoutSafe` @ `:96` (`#verify_clean` `:107–111`) | ∀ | ✔ | Real, `decide`-free, ∀-parameter — but covers only the **middle** factor of `gLaRunwayAt` (`GE2021Paper.lean:139–155` = `unaryQROMSeg ⨾ gRunwayAdd ⨾ ge2021Unlookup`), and its interval is **provably escaped** by `gLaRwAt` (addrBase = qStart + regWidth + 1 + k·2w > hi). See **A-2**. |
| gLaRwAt | wiring (factor 3 of 3) | ⚠ `ppBody_confinedIn` @ `GE2021/Unlookup/Layout.lean:101`, `relBody_confinedIn` `:170`, `mpfBody_confinedIn` `:251`; sets `ppSet` `:46`, `mpfSet` `:247` (`#verify_clean` `:290–293`) | ∀ over Nat values, **not** over GExpr spellings | ✔ | ⚠ Must be **restated over `GExpr`** before they compose — see **A-4**. They also cover only 4 of `unlkAt`'s 7 stages. |
| gLaRwAt | wiring (factor 1 of 3 — QROM) | **BUILD** | — | — | Greps proving absence: `confinedTo\|confinedIn` over `ProgramAdapters/GE2021/QROM/` → **0 hits** (re-verified this session). `QROM/Layout.lean` ships only `posSeg` `:42`, `posSeg_flat` `:47`, `SegLayoutOK` `:57`, `posSeg_injective` `:71` — output-position injectivity, not a footprint. Cost: induction on address depth `d` over `Circ.instantiate` (`instantiate_ite_pos/neg` @ `CircSyntax.lean:494/:501` fold the recursion guard; `Circ.expand` provably cannot). Largest remaining wiring item in the arm. |
| gLaRwAt | resource (runway term) | ⚠ `gRunwayAdd_cost` @ `GE2021/Runway/Cost.lean:64`, `_toff` `:80`, `_cliff` `:90` — **but reuse one level down**: `cAdderB_cost` `:57`, `cMajBodyB_cost` `:47`, `cUmaBodyB_cost` `:50`, `cMajCost` `:45` | ∀ | ✔ | ⚠ Do **not** `rw [gRunwayAdd_cost]` into `gLaRwAt`: `rwAdder` is a **closed term** at the 4-binding `rwEnvOf` (`Base.lean:71/:76`) with base `.var "q"`, while `gLaRwAt` substitutes `.var "qStart"` into a 10-binding env. See **A-5**. Re-run the 6-line proof with `cAdderB_cost` (∀ env/aenv/qE). |
| gLaRwAt | resource (phaseup term) | `unlkAt_toff` + `unlkAt_toff_eq_phaseupToff` @ `GE2021/Unlookup/Cost.lean`; the stage ASTs and the anchor `unlkAt_is_expansion` moved to `GE2021/Unlookup/Bodies.lean` (2026-07-28) | ∀ | ✔ | None. Retires the 8-tuple `#guard` family at `GE2021Paper.lean:617–623`. Compose with `cost_seq` @ `CircCostLoops.lean:171` then project. |
| gLaRwAt | resource (QROM term `2^w−1`) | **BUILD** | — | — | ∀-`d` Circ-side count does not exist. What exists: EGate side ∀-params (`toffoli_unaryQROMAt` @ `Shor/MeasUncomputeAt.lean:114`, `tcount_unaryQROMAt` `:101`) and the program at **two** configs only (`progLive_toffoli` @ `QROM/Live/Cost.lean:59`, d=3; `eSeg_tcount`/`eSeg_numCCX` @ `CircEGateRail.lean:312/:315`, `by decide`). `Unlookup/Cost.lean:17` records that `2^d − 1` was **measured** at every `d`, never proved. Cost: induction on `d`, or carry as a named hypothesis. |
| gLaRwAt | semantics (value oracle) | `gRunwayAdd_piece_value` @ `GE2021/Runway/Value.lean:39`, `_explicit` `:50` | ∀ | ✔ | The **only** parametric value theorem on any shipped GE2021 program object. Lifting to `gLaRwAt` needs the QROM deposit fact (1cfg only) + `kCleanAt` establishment. Seam work, not re-derivation. |
| gLaRwAt | semantics (repo counterpart) | `RunwayLayout.runwayLookupAdd` @ `Shor/RunwayWindowed/RunwayLayout.lean:111` (+ `_wellTyped` `:139`) | ∀ | ✔ | ⚠ **Not** the same object: reversible `lookupReadAt` vs measured `unaryQROMSeg + ge2021Unlookup`; fixed at `pieceLen = gSep+1` vs GE2021's 1060; `Gate`-valued, and the `Circ.toGate` rail is provably closed above the adder (`segProg_not_classicalFree` @ `CircEGateBridge.lean:548`). Use as value oracle, never as weld target. |
| gLaRwAt | ancilla | `babbushLookupAddAt_carry_clean/_addend_clean/_frame` @ `Shor/WindowedComposedAt.lean:338/:365/:381` | ∀ | ✔ | Flat-layout twin. Port = swap `cuccaro_n_bit_adder_full` for `runwayAddKAt` (`runwayAddKAt_fixes_above` @ `Runway/ValueGate.lean:91`; `_fixes_below` @ `RunwayMulCorrect.lean:522/:531` ✘orphan) and the addend block for the segment-major one. `mzList` clearing lemmas reused unchanged. |
| gLaRwAt | ancilla (per-piece) | `libAdder_restoresBorrowed` @ `GE2021/Adder/Workspace.lean:34`; `libAdder_preservesInvariant` @ `:42` | ∀ | ✔ | ⚠ **Rail mismatch**: stated in `CircIR.interp` (= `applyNat`); the measured chain lives in `CircIR.denoteInterp env arrs`. `denote_eq_applyNat` @ `Contract/Instances/CircIR.lean:152` is proved **only at `aenv = []`**. See **A-6**. |
| gLaRwAt | cross-IR (Gate rail) | ⚠ `gRunwayAdd_represents` @ `GE2021/Runway/Functional.lean:98`; `applyNat_eq_of_toGate_eq` @ `CircGateBridge.lean:314` | ∀ | ✔ | **This rail dies at gLaRwAt.** `applyNat_eq_toGate` needs `classicalFree = true`, and `segProg_not_classicalFree` @ `CircEGateBridge.lean:548` (`by decide`) refutes it for the shipped QROM. Do not attempt a `Circ.toGate` weld above the adder. |
| gLaRwAt … gMultiplicationRw | cross-IR (EGate rail) | `denote_eq_toEGate` @ `CircEGateBridge.lean:293`; `_of_mzFragment` `:416`; `denote_eq_of_toEGate_eq` `:426`; `segProg_bridged` `:556` | ∀ | ✔ | THE rail for levels 1–3. Discharge `mzFragment` per level (Bool ⇒ `decide` on an instantiated circuit). Parametric form needs `mzOnly` closure under `forRange` — three short lemmas, absent. |
| gMultiplyAddRw | resource | ⚠⚠ **THIS ROW IS REFUTED — see §0.1.** Use `CircCostLoops.toff_forRange_const`, not `cost_forRange_const` | ∀ | ✔ | ~~**Right rule here.**~~ **FALSE.** The per-window Clifford count is table-DEPENDENT (135 vs 136 measured), so `cost_forRange_const`'s hypothesis is unsatisfiable and the fold's cost is not `costScale numWin C` for any `C` (kernel refutation: `GE2021FoldCost.shipped_fold_cost_is_not_a_scale`). Only `.toff` is constant. Original text kept for the record: Body is a plain `forRange "k" 0 numWin` over one `gc "gLaRwAt"` adding no gates (source read: `GE2021Paper.lean:230–233`). Clone `gRunwayAdd_cost`'s skeleton (`Runway/Cost.lean:64–78`) line for line. ~15 lines. |
| gMultiplyAddRw | resource (EGate acceptance shape) | `tcount_multiplyAddAt` @ `Shor/WindowedComposedAt.lean:110`; `tcount_seqAll_const` @ `Shor/WindowedComposed.lean:51`; `tcount_foldl_seq_const` `:37` | ∀ | ✔ | `toEGate` of a `forRange` (`CircEGateBridge.lean:167`) is definitionally `WindowedComposed.seqAll` (`:34`) of the mapped bodies, so `tcount_seqAll_const` applies after one `List.foldl_map`. Cheapest EGate-side cost proof available. |
| gMultiplyAddRw | wiring | `confinedIn_forRange` @ `CircSyntax.lean:565`; `mem_wires_forRange` `:266`; template `gRunwayAdd_confined` @ `Runway/Layout.lean:65` | ∀ | ✔ | ~40 lines. Use `confinedIn` (set), never `confinedTo`. ⚠ **Blocks do not disjoin across windows** — see **A-7**; verify before building the fold's layout/ancilla column. |
| gMultiplyAddRw | wiring (Gate-side SpaceBound) | `runwayWindowedMul_wellTyped` @ `Shor/RunwayWindowed/RunwayLayout.lean:180` (+ `:160/:139/:48`) | ∀ | ✔ | The one LIVE runway fold module. Reparametrise via `segBase_reparam` @ `Runway/ValueGate.lean:188`; transport with `CircIR.typedWithin` `:98` / `wireBound_le_iff` `:183` / `width_forRange_le` `:354`. |
| gMultiplyAddRw | semantics (induction skeleton) | `multiplyAddAt_fold` @ `Shor/WindowedComposedAt.lean:417`; `applyNat_seqAll_range_succ` `:404` | ∀ | ✔ | Copy the six-way invariant; only the accumulator component changes (contiguous runway decode). It is for the UNLOADED chain, matching `gMultiplyAddRw`. |
| gMultiplyAddRw | semantics (runway value) | `runwayWindowedMul_residue_of_segPadded` @ `Shor/RunwayWindowed/RunwayNoOverflow.lean:314`; `_value_ready_` `:294`; `segPadded` `:236`; `hno_of_segPadded` `:248` | ∀ | **✘ ORPHAN** | ~500 lines you must not rewrite. **Import it** (§5). Then generalise `segPadded` from `2^(gSep+1)` to `2^pieceLen` (GE2021's padding is 1060, `GE2021Paper.lean:842`) — a small genuine generalisation. |
| gMultiplyAddRw | ancilla | `multiplyAddAt_consumed_fold` @ `Audit/GidneyEkera2021/Modexp/AtMul/ModExpAtFullOutput.lean:154`; M1/M2/M3 `:265/:282/:299`; bundle `:327` | ∀ | ✔ | ★ The fold's ancilla column, done at ∀-params for the flat chain and LIVE. Port = arithmetic on `addrBaseOf`/`ancBaseOf` (`WindowedComposedAt.lean:63/:67`) plus adding `ppLow`/`ppHigh` to M2 (`relBody_toffFree` @ `Unlookup/Cost.lean:312`). |
| gMultiplyAddRw | ancilla (better-organised twin) | `RunwayReady` @ `Shor/RunwayWindowed/RunwayMulCorrect.lean:612`; `runwayWindowStep_preserves_ready` `:628`; `windowIO_frame` `:297`; `windowStep_fixes` `:541` | ∀ | **✘ ORPHAN** | A named `def` reusable directly as `PreservesInvariant`'s `inv`. Import or restate the `def` + six one-line frame proofs. |
| gMultiplyAddRw … all folds | cross-IR | **BUILD — `toEGate_forRange_fixed`** | — | — | ★ **Highest-leverage missing lemma in the repo.** Re-verified this session: `toEGate_forRange` → 0 hits; the Gate analogue `toGate_forRange_fixed` exists @ `CircGateBridge.lean:284` (and is *used* @ `Runway/Functional.lean:50/:78`). Cost ≈ 20 lines, verbatim `Gate → EGate` copy of `:284–303`. Converts all four `#guard` welds (`GE2021Paper.lean:470–496`) into kernel-checked ∀-parameter theorems. |
| gMultiplicationRw | resource | `cost_seq` @ `CircCostLoops.lean:171`; `ExactCost.seq` @ `Contract/Transfer.lean:490`; `exactCost_seq` @ `CircSyntax.lean:808` | ∀ | ✔ | Trivial — body is exactly two `gc gMultiplyAddRw` calls (`GE2021Paper.lean:235–244`); `m`-dependence is only `tOff`, cost-free. |
| gMultiplicationRw | wiring | `confinedTo_seq` `:203` / `confinedIn_seq` `:556` / `layoutSafe_seq_confined` `:684` / `spaceBound_seq` `:696` / `classicalSlotsOK_seq` `:213` (all `CircSyntax.lean`) | ∀ | ✔ | Direct. Both passes have identical footprints (same `qStart`, only `tOff` differs) — union is the single-pass set. |
| gMultiplicationRw | semantics | `multiplyAddAt_is_inner_block_of_modExpAt` @ `Audit/GidneyEkera2021/Capstone/ShorComposed.lean:249` | ∀ | ✔ | Structural identity by `rfl` only. **Chaining pass-1 into pass-2 is NONE-FOUND** (`multiplicationAt` + value/residue/correct → 0 hits). Use `Sq.functionalCorrect_seq` @ `Transfer.lean:399`; the `mid` state is what you must invent. |
| gMultiplicationRw | ancilla | `restoresBorrowed_of_frame` @ `Transfer.lean:129`; `Sq.preservesInvariant_seq` `:442`; `Sequential` instance `CircIR.sequential` @ `Instances/CircIR.lean:94` / `denoteSequential` `:129` | ∀ | ✔ | ⚠ `restoresBorrowed_of_frame`'s role record is `¬ inFootprint`, which cannot express a borrowed register *inside* the footprint — see **A-8**. For this gadget (two passes sharing ancillas) the frame argument suffices, so no value-level `mid` is needed. |
| gModExpRwLoaded | resource | `cost_forRange_sum` @ `CircCostLoops.lean:98`; `foldl_toff` `:126`; `foldl_optCost_sum` `:85` | ∀ | ✔ | ★ `cost_forRange_const` **does not apply** — `gExpWindowPrep`'s inner bound `m·wExp + i` is genuinely `m`-dependent (`GE2021Paper.lean:397–407`). Only the `.toff` **projection** is constant (`cif`/`Rz`/`H` never emit `toff`; `rzCost` `GateLang.lean:1062`, `xCtrlCost` `:1050`). Route: `cost_forRange_sum` → `foldl_toff` → `List.sum_const`. |
| gModExpRwLoaded | resource (acceptance) | `tcount_modExpAt` @ `WindowedComposedAt.lean:130`; `toffoli_modExpAt` `:144`; `rsa2048_modExpAt_toffoli` `:165`; `toffoli_modExp_factored` @ `WindowedComposed.lean:140` | ∀ | ✔ | Flat chain's target, already a theorem. ⚠ `numWinOf n g_mul g_sep := n / 2` (`WindowedComposedAt.lean:198`) is **not** a window count (`GE2021Paper.lean:851–857`) — do not reuse for the runway fold. |
| gModExpRwLoaded | semantics | **BUILD** | — | — | No chained-over-`numMults` value theorem exists at any level. Repo says so itself: `Audit/GidneyEkera2021/Capstone/SemanticLedger.lean:27` — "`modExpAt`, whose only proven value is one inner multiply-add block's". Nearest: `modExpAtBlock_matches_residue` @ `Modexp/AtMul/ShorModExpAt.lean:259` (per-block, 1cfg). Budget as NEW work. |
| gModExpRwLoaded | ancilla / cross-IR | ⚠ `mzOnly_rejects_mzRecord` @ `CircEGateBridge.lean:504`; BaseCom rail `mzRecord_toBaseCom` @ `CircBaseComBridge.lean:97`, `mzRecord_ctrl_reset` @ `CircRecordChannel.lean:73` | ∀ | ✔ | **Hard structural blocker.** The top fold calls `gExpWindowMeasure` = `Circ.mzRecord`, which `mzOnly` refuses (`by decide`), so `denote_eq_toEGate` does **not** reach it even though it reaches the three levels beneath. Three rails, three altitudes: Gate ≤ `gRunwayAdd`; EGate for `gLaRwAt … gMultiplicationRw`; BaseCom for `gModExpRwLoaded`. |
| gModExpRwLoaded | cross-IR (two Interps) | `denote_eq_applyNat` @ `Instances/CircIR.lean:152`; `functionalCorrect_transport` `:280`; `returnsZero_transport` `:292` | ∀ | ✔ | ⚠ `denote_eq_applyNat` holds **only at `aenv = []`** (its own docstring). The GE2021 chain runs at `aenv = arrs`. See **A-6**. |
| gModExpRwLoaded | wiring | `Circ.wellScoped` @ `GateLang.lean:789` — currently `#guard` only @ `GE2021Paper.lean:718–723` | 1cfg | ✔ | One-line upgrade: `theorem …_wellScoped : (…).wellScoped … = true := rfl`. `#guard` creates no declaration and `#verify_clean` cannot see it. |
| ACCEPTANCE | resource targets | `rwPredicted` @ `GE2021Paper.lean:614`; `phaseupToff` `:607`; `rwLookupAddCount` `:872`; `rwPerLookupAdd2048` `:893`; `rwTotalToffoli` `:901` | 1cfg, **`#guard` only** | ✔ | Two of three terms already proved (`gRunwayAdd_toff`, `unlkAt_toff_eq_phaseupToff`); missing only `2^w − 1`. ⚠ `lookupAddCount` (503808, paper prose) ≠ `rwLookupAddCount` (514140, shipped) **on purpose**, guarded at `:987`. Prove against the shipped one. |
| §2/§2b existing welds | cross-IR | ⚠ `flatC` @ `Shor/Program/GidneyWeld.lean:136` | 1cfg | ✔ | **None of these are proofs.** `partial def` is kernel-opaque; `#guard` is an untrusted interpreter run creating no declaration. The four LEVEL welds (`GE2021Paper.lean:470–496`) hold at one toy tuple (w=3,W=5,bits=5) and at `ctrl = 0`, where `:716–728` admits the AND-tree never fires. Kernel-clean replacement pattern exists one level down: `gRunwayAdd_toGate` @ `Runway/Functional.lean:44`. |

**Notes for Arm A**

- **A-1 (⚠ the ctrl wire).** The proposed footprint set omits the control. Verified from source: `gLaRwAt` forwards `v "ctrl"` (`GE2021Paper.lean:225`) → `gLaRunwayAt` (`:143`) → `unaryQROMSeg`, whose body is `CCX (v "ctrl") …` (`GidneyPrograms.lean:156`) and `CX (v "ctrl") …` (`:163/:168/:177`), and `Circ.wires` lists CX/CCX operands (`GateLang.lean:707–708`). Without a `x = ctrl` disjunct the goal is **FALSE** at `ctrl = 40` (`GE2021Paper.lean:1360–1363`) and at `ctrl = 900` (`:1458–1464`). No `cb` disjunct is needed (`mz`/`ge2021Unlookup` measure into slot = wire).
- **A-2 (⚠ wrong measurement cited).** `CircSyntax.lean:534`'s "14 wires in four disjoint blocks, hull 202" measures **`gLaRunwayAt`**, not `gLaRwAt`, and omits the ancilla block, the control and the runway accumulator (18 wires alone at the file's own toy params). Re-measure with `Circ.footprint` (`GE2021Paper.lean:783–784`) before writing any Prop. Also `confinedIn_of_confinedTo` **does not exist** (grep: 0 hits) — it is 2 lines (`fun w hw => h w hw`) but must be written; `confinedIn_mono` is monotone in the SET with the circuit held fixed and cannot swap `rwAdder` for `gLaRwAt`.
- **A-3 (⚠ crossing the `.call`).** `gLaRwAt`'s body is one `Circ.call`, and `Circ.wires` has no `.call` arm, so `confinedIn env aenv S c body` is provable with `S := fun _ _ => False`. Two roads: **(A, recommended)** split the QROM out as a **named hypothesis** and discharge the other two stages with `confinedIn_seq`, then prove the QROM separately by induction under `Circ.instantiate`. **(B)** write the one missing lemma `Circ.wires_substE` — confirmed absent (only the def `Circ.substE` @ `GateLang.lean:373` and the GExpr-level `eval_subst` family @ `CircSyntax.lean:424/:440/:455`). Never assemble by `expand` + `confinedIn_seq` and stop: a residual `.call` emits zero wires, so the certificate passes while blind to the whole QROM stage.
- **A-4 (⚠ bare-variable spellings).** `ppBody_confinedIn` concludes about `ppBody (.var "k") (.var "addrBase") (.var "ppBase")` (`Unlookup/Layout.lean:107`), but `unlkAt` applies the same bodies at **compound** GExprs — `ppBody (kLE wE) addrBaseE ppLowE` with `kLE wE = .div wE (.lit 2)` (`Unlookup/Cost.lean:431–433`). Different Lean terms; `confinedIn_seq` unifies syntactically. The repo states the rule twice and the COST column obeyed it while LAYOUT did not: `Bodies.lean:10–15`, `Cost.lean:419–424`. Fix = restate the three layout theorems over `GExpr` with `eval` hypotheses (proof bodies transfer nearly verbatim). Also missing: `measStage`/`flipStage`/`resetStage` footprints (`Cost.lean:435/:441/:447`) over a `qromOutSet` built from `posSeg` (`QROM/Layout.lean:42/:47/:71`).
- **A-5 (⚠ cost plug-in is impossible as stated).** `rwAdder` is closed over `.var "q"` at the 4-binding `rwEnvOf`; inside `gLaRwAt` the runway leg carries `.var "qStart"` in a 10-binding env, so `rw [gRunwayAdd_cost]` cannot fire and "matching `rwEnvOf` to `gLaRwAt`'s environment" is not an instantiation that exists. Cheapest fix: generalise `rwBaseE` (`Base.lean:83`) to an arbitrary `qE`. Second consequence: because `unaryQROMSeg` leaves a residual `.call` at every fuel, `cost?` is `none` for symbolic `w` — **`gLaRwAt`'s resource obligation is per-`w`, not ∀-parameter**, unless the QROM induction is done first.
- **A-6 (⚠ the aenv gap).** `denote_eq_applyNat` @ `Instances/CircIR.lean:152` is stated at `aenv = []`; the chain runs at `aenv = arrs`. Prove `denote env aenv c s = (applyNat env c s.1, s.2)` for `c.classicalFree && c.arrSyms.isEmpty` (same induction shape). Until then, adder certificates and measured-chain certificates live on different rails.
- **A-7 (⚠ windows overlap — verified arithmetically from source).** From `GE2021Paper.lean:199–224`: `addrBase k = qStart + regWidth + 1 + k·2w` and `ppLow k = addrBase k + 2w`, hence **`ppLow k = addrBase (k+1)` exactly**. Window `k`'s low power-product region overlaps window `k+1`'s address and ancilla registers. `confinedIn` is insensitive to this, but the fold (`gMultiplyAddRw`, `:230–233`) and any `RestoresBorrowed`/`PreservesInvariant` over `k` will break. Verify before building the fold columns.
- **A-8 (⚠ `restoresBorrowed_of_frame` is weaker than advertised).** Its proof term is the identity `fun c hc o ho => hframe c hc o ho` (`Transfer.lean:137`) and it consumes a hypothesis quantified over **arbitrary readings** `o : S → Nat`, strictly stronger than any wire-indexed `*_oob` lemma in the repo; and it hardcodes `borrowed := ¬ inFootprint`, which cannot express the adder's real role (`AdderContract.lean:109–114`: addend register **inside** the footprint ∨ the infinite frame). It has **zero call sites** repo-wide; both real discharges bypass it (`AdderContract.lean:132`, `QROM/Workspace.lean:47`). Prove `RestoresBorrowed` directly by `rintro` on a positively-stated role — 2–4 lines.

---

### Arm B — coset-prep

Gadgets in `FormalRV/Shor/Program/GidneyPrograms.lean`: `hadamards` `:73` · `cuccaroMAJ` `:436` · `cuccaroUMA` `:440` · `relocMajChain` `:494` · `relocUmaChainRev` `:502` · `relocAdder` `:511` · `accYSwapG` `:769` · `ctrlAddConst` `:884` · `addConstInto` `:890` · `mulAccConst` `:896` · `mulInPlaceConst` `:903` · `cosetPrepFromZero` `:911` (+ leaves `cPrepConst` `:672`, `cPrepMasked` `:676`). **Current adapter coverage of this arm is exactly zero** (`grep -rn "coset\|Coset" ProgramAdapters/` → nothing; `relocAdder\|cosetPrepFromZero\|mulInPlaceConst\|accYSwapG` → 6 files, all under `Shor/Program/`).

| gadget | obligation | reuse this (name @ file:line) | scope | live | adaptation needed |
|---|---|---|---|---|---|
| cuccaroMAJ / cuccaroUMA | cross-IR | `cuccaro_MAJ` @ `Arithmetic/Cuccaro/CuccaroAdderDef.lean:33`; `cuccaro_UMA` `:37` | ∀ | ✔ | `rfl`. `⨾` is `infixr:25 ⇒ Circ.seq` (`GateLang.lean:195`), so the gadget bodies are term-identical. Then `Represents` via `applyNat_eq_of_toGate_eq` @ `CircGateBridge.lean:314`. |
| cuccaroMAJ / cuccaroUMA | resource | ⚠ **NOT** `MAJ_meets_paper_claim` — use `cMajBodyB_cost` @ `GE2021/Runway/Cost.lean:47`, `cUmaBodyB_cost` `:50`, `cMajCost` `:45` `= {t:=7, toff:=1, cliff:=2}` (`#verify_clean` `:101–102`) | ∀ (env, aenv, symbolic `qE`) | ✔ | ⚠ **Wrong-metric refutation.** `Gate.tcount` scores `CCX ↦ 7` (`Core/Gate.lean:51`) — a T-count, not a Toffoli count; `Gate` has **no** Toffoli counter (`Core/Gate.lean` has only `tcount` `:47`, `gcount` `:55`, `depth` `:65`), and dividing by 7 is illegal (`GateLang.lean:1030–1034`). There is also **no** `tcount ∘ toGate` ↔ `cost?` bridge (grep → 0), and none can exist: `toGate` drops `ctrl` (`GateLang.lean:296`) while `costN?` raises the gate class under it (`:1102`, `xCtrlCost` `:1053`). The AST-native answer is already proved, gives the whole vector, and anchors to the shipped gadget via `cAdderB_expands` @ `Runway/Anchor.lean:47`. |
| relocAdder | cross-IR | ⚠ `relocatedAdderCircuit` @ `Arithmetic/Adder/RelocatedTransport.lean:106` | ∀ | ✔ | ⚠ **Object mismatch, four ways** — see **B-1**. This is a `relabelGate` of the *interleaved* adder; the gadget is written directly contiguous. Only evidence they agree: two `#guard`s @ `GidneyWeld.lean:330/:335` over `partial def flatC` @ `:136`. |
| relocAdder | semantics | `relocated_sumCorrect` @ `RelocatedTransport.lean:111` | ∀ | ✔ | ⚠ Do **not** "copy `libAdder_functionalCorrect` and substitute" — that theorem never mentions `sumCorrect` (`GE2021/Adder/Functional.lean:36–40` is one `functionalCorrect_transport` call). `relocated_sumCorrect` is already the `sumCorrect` **field** of the bundle `relocatedContiguousAdder` @ `:236`. See **B-2**. |
| relocAdder | ancilla | `relocated_addendRestored` @ `:147`; `relocated_ancRestored` @ `:162`; **plus** `relocated_frame` `:177` and `relocated_gap_frame` `:205` | ∀ | ✔ | ⚠ Roles must be **predicate-valued**, not `WorkspaceRoles.ofLists` — `ofLists` silently drops the frame, and `AdderContract.lean:39–43` states exactly why the repo chose predicates. You must also pick **either** `ReturnsZero` **or** `PreservesInvariant` for the carry, not both (the sibling's `returnsZero` is vacuous by design, `AdderContract.lean:152`). |
| relocAdder | wiring | ⚠ `relocated_wellTyped` @ `:221` only | ∀ | ✔ | ⚠ `relocated_frame`/`relocated_gap_frame` are **run-level** (`Gate.applyNat … = f p`) and belong to the **ancilla** column — `LayoutSafe` never mentions `run` (`Obligation.lean:224–226`). Prove the gadget's wiring at the Circ IR with `confinedIn`, where the gap falls out syntactically: the relabel that makes the gap hard does not exist in the gadget. See **B-3**. |
| relocAdder | resource | `tcount_relabelGate` @ `Arithmetic/Adder/ContiguousTransport.lean:92` + `tcount_cuccaro_n_bit_adder_full` @ `Cuccaro/CuccaroFull.lean:62` | ∀ | ✔ | Two-line corollary `= 14·n`; **nobody has written it** (`relocatedAdderCircuit` + tcount/cost → empty). ⚠ Two duplicate `tcount_relabelGate` copies exist (`Modexp/Runway/DivModNAt.lean:170`, `WindowPass/InPlaceMulDataAt.lean:159`) — use the `ContiguousTransport` one. Note this is a **T-count**, not the Toffoli ledger. |
| relocAdder | cross-IR | **BUILD — `relocAdder_expands` / `_represents` / `_sameAction`** | — | — | Grep `reloc.*(represents\|sameAction\|expands\|functionalCorrect)` → **0**. Blocked by **B-1(c)**: both chains use plain `forRange` (`GidneyPrograms.lean:494/:503`), the exact condition `GE2021/Adder/Anchor.lean:52–54` names as making `Equiv.adder_toGate` inapplicable. |
| relocMajChain / relocUmaChainRev | cross-IR (cells) | `relocate_carry` @ `RelocatedTransport.lean:56`; `relocate_augend` `:60`; `relocate_addend` `:69` | ∀ | ✔ | Cell-level agreement is **already proved** — do not re-derive the index algebra. What remains is only the loop SHAPE. |
| relocMajChain / relocUmaChainRev | cross-IR (loop shape) | `foldl_range_stride2` @ `ProgramAdapters/Equiv.lean:79`; `toGate_forRangeH` `:163`; `toGate_forRangeDown` `:359`; `foldr_range_stride2_desc` `:334` | ∀ | ✔ | ★ **The one real blocker in this arm, and it is small.** Both gadgets use plain `forRange`, and `relocUmaChainRev` hand-encodes descent as `n-1-k`, so neither loop lemma applies. Either (a) generalise `foldl_range_stride2` off the fixed `q+2k` family, or (b) the one-token source fix `forRange → forRangeH` / `forRangeDown`, which is the same edit that already closed this twice (`Equiv.lean:865–869`; `GidneyPrograms.lean:441–470`). **Read-only: recommend (b).** |
| addConstInto | cross-IR + semantics | `contigSubConstGate` @ `Audit/Gidney2025/Modexp/Loop2/RealModexpLoop2Contig.lean:352`; `_val` `:377` (non-vacuity `:877`) | ∀ | ✔ | Structurally identical to the gadget body (`prep ; relocAdder ; prep`). Generalise off the two's-complement constant — the proofs at `:377/:466/:490/:514` never use it except in the arithmetic statement. **Highest-value transplant in the arm.** |
| addConstInto | ancilla + wiring | `contigSubConstGate_addend_clean` `:466`; `_carry_clean` `:490`; `_frame_above` `:514` | ∀ | ✔ | Direct. Addend-clean is `prepConst_involutive` (`:327`) sandwiched around `relocated_addendRestored`. |
| cPrepConst / cPrepMasked | cross-IR | `prepConst` @ `RealModexpLoop2Contig.lean:118`; `prepMasked` `:111` | ∀ | ✔ | ⚠ **Name-collision trap**: `Equiv.cPrepConst` `:205` / `cPrepMasked` `:224` are DIFFERENT objects (interleaved Cuccaro read wire `q+2b+2`). The coset leaves are contiguous `addBase+i`. `toGate` proof = 5-line `toGate_forRange` (`Equiv.lean:145`). |
| cPrepConst / cPrepMasked | semantics + ancilla | `prepConst_at_gen` `:295`, `prepConst_frame` `:155`, `prepConst_involutive` `:327`; masked twins `:211/:136/:245` | ∀ | ✔ | None — six theorems, complete obligation set for both leaves. |
| ctrlAddConst | cross-IR + semantics | `contigGatedAddBackGate` `:363`; `_val` `:417`; ancilla twins `:541/:569` | **1cfg** (control hard-wired to `dlogBase+n`) | ✔ | Generalise the control index to a parameter; `prepMasked_frame` `:136` is already ∀ in `ctrlIdx`, so the generalisation is mechanical — the fixed control enters only `_val`. |
| mulAccConst | semantics | `modmult_const_gate` @ `Arithmetic/ModMult/ModMultDef.lean:50`; state/decode/clean @ `Internal/PrefixInvariant/CleanBundle.lean:120`, `StateEq.lean:300`, `CleanBundle.lean:173` | ∀ | ✔ | Transplant the **fold invariant**, not the step: `mulAccConst`'s step is strictly simpler (mod 2^bits, no compare-condsub-condadd). No direct shift-and-add mod-2^n counterpart exists (greps in `absent`). |
| mulAccConst | cross-IR | `cModMulConstG` @ `Equiv.lean:704`; `modMulConstG_toGate` `:710`; `noVar` `:283`; `eval_cons_of_noVar` `:295`; `prepConstG_toGate` `:453`; `prepMaskedG_toGate` `:475` | ∀ | ✔ | ★ Template for a `forRange` whose body mentions the loop variable inside a gadget ARGUMENT. `:718–741` is boilerplate index bookkeeping — copy line for line. The one new side condition is that the constant DOES mention the binder; `toGate_forRange` (`:145`) already allows `cell k` to depend on `k`, so this is supported. |
| mulInPlaceConst | cross-IR | `cModMulInPlaceG` @ `Equiv.lean:756`; `modMulInPlaceG_toGate` `:760`; target `modmult_inplace_candidate` @ `ModMultDef.lean:72`; capstone `:796–807` | ∀ | ✔ | ★ **Architectural blueprint — copy the module structure wholesale.** Same compute ; swap ; uncompute-with-inverse shape. Three substitutions: mod N → mod 2^bits, `cSwapAccMult` → `accYSwapG`, `cModMulConstG` → contiguous `mulAccConst`. |
| mulInPlaceConst | semantics | `modmult_inplace_candidate_target_decode/_mult_bit/_clean` @ `ModMult/Internal/AccumulatorRange/CleanBundleAndAdapter.lean:17/:30/:42` (state form `InverseAndInPlace.lean:87`) | ∀ | ✔ | Arithmetic core is `cinv·c ≡ 1 mod 2^bits`, true for all odd `c` — **strictly easier** than the mod-N unit condition. Reuse the three-leg induction structure, supply the easier fact. |
| mulInPlaceConst | semantics (2nd, independent) | `hInvSum_specialized_basis` @ `Shor/GidneyInPlace/InPlace/Def/GidneyTwoRegInPlace.lean:307`; `_basis_correct` `:202`; `_coset_basis_good_branch` `:331` | ∀ | ✔ | ⚠ **Composition mismatch**: that object is `pass1 ; reverse(pass2)` (`:49`) — no swap, uncompute by `Gate.reverse`. Reuse the pure arithmetic (`:307`) and the `RelocStepInv` machinery, **not** the reverse-leg composition. Its multiplier is table-lookup windowed, not shift-and-add. |
| accYSwapG | semantics | ★ `applyNat_cx_cascade_at` @ `Arithmetic/Windowed/WindowedCopySemantics.lean:58`; `applyNat_cx_cascade_frame` `:38` | ∀ (index functions free) | ✔ | **Best route.** Instantiate `ctrl := aBase + aStride·_`, `tgt := yBase + yStride·_`. ~60 lines of copy-edit, no new mathematics. Pair with `cxCascade` @ `WindowedInPlace.lean:327` (foldl-accumulate shape = `toGate`'s `forRange` arm). |
| accYSwapG | semantics (spec / do-not-use-directly) | `accYSwap_apply` @ `WindowedInPlace.lean:347`; `swapReg_idxA/_idxB/_frame` @ `GidneyInPlace/InPlace/Def/InPlace.lean:98/:118/:81` | 1cfg / ∀ | ✔ | ⚠ `accYSwap_apply` hard-wires `A.augendIdx` (aStride=2, Cuccaro); the coset call uses aStride=1 contiguous, and the only weld `#guard` (`GidneyWeld.lean:566`) is at the **Cuccaro** strides, so it does not cover this use. `swapReg` is ∀ but a **different gate term** (per-qubit SWAP triples vs three full-register cascades) — use as the spec to match. |
| accYSwapG | resource | `tcount_accYSwap` @ `Arithmetic/Windowed/WindowedModNInPlace.lean:484` | 1cfg | ✔ | `= 0`. Proof depends only on `tcount_cxCascade`, which is index-agnostic, so the general statement is two lines. AST side: `ToffFree` @ `Unlookup/Cost.lean:262` + `toffFree_forRange` `:294` + `toffFree_of_toff_zero` `:287`. |
| hadamards | semantics | **BUILD / NEGATIVE RESULT** | — | ✔ | ★★ **The arm's biggest trap.** All three basis rails erase H: `Circ.toGate` `.H ⇒ .I` (`GateLang.lean:284`), `Circ.denote` `.H _, s ⇒ s` (`:926`), `toEGate` `.H ⇒ .base .I` (`CircEGateBridge.lean:167`). Any `Represents`/`FunctionalCorrect` for `cosetPrepFromZero` on those rails is a true theorem about a circuit with **no Hadamards**. `basisDefined` is FALSE for it, so the established anchor pattern cannot even be stated. |
| hadamards | cross-IR (the one H-faithful rail) | `Circ.toBaseCom` `.H` arm @ `Shor/Program/GateLangLower.lean:64/:73`; `npar_H` @ `Core/UnitaryOps.lean:861`; `npar_H_succ` `:875`; `wellTyped_map_qubits_npar_H_off` @ `GidneyInPlace/Capstone/RunwayPrepClose.lean:227`; `interior_npar_H` `:69` | ∀ | ✔ | ⚠ `GateLangLower.lean` contains **three defs and zero theorems** (`comReady` `:48`, `toBaseCom` `:64`, `toBaseCom!` `:154`). First task on this route is a `toBaseCom (hadamards base n) = <npar_H shifted>` lemma. And `toBaseCom!` is `.getD Com.cskip` — a `none` becomes a silent SKIP. |
| cosetPrepFromZero | semantics (spec) | `cosetState` @ `GidneyInPlace/Primitives/Def/CosetState.lean:34`; `uc_eval_cosetStatePrep` @ `Capstone/RunwayPrepCore.lean:771`; `σ_k` `:159`; `σ_k_bijOn` `:181`; `uc_eval_npar_H_eq_cosetState0` `:294` | ∀ | ✔ | ⚠ Different circuit: `cosetStatePrep` `:405` is `npar_H ; permGate σ_k` — noncomputable, up to `2^(cm+rest)−1` transpositions, **no resource theorem**. Gives you the SPEC and the H leg for free; the obligation left is that the DSL circuit realises `σ_k`. |
| cosetPrepFromZero | semantics (third leg) | ★ `uc_eval_addConst_cosetState` @ `GidneyInPlace/Gate/Spec/GateAddConstBridge.lean:100` (+ `:91`, `:71`, `ApproxOp.lean:306`) | ∀, **generic in the gate** | ✔ | ★ Cheapest real win in the arm: it is a BRIDGE, not a statement about one circuit. Discharge the single hypothesis `gateToPerm g dim hwt = addPerm (2^dim) c` and the whole third leg is done with **no coset-state reasoning**. |
| ALL of Arm B | any Prop | ⚠ **nothing exists** | 1cfg | ✔ | Every current check is `#guard cmp!` over `partial def flatC` (`GidneyWeld.lean:136`): `relocAdder` @ `:330/:335` (two widths), `accYSwapG` @ `:566` (wrong strides), `cosetPrepFromZero` @ `GidneyPrograms.lean:1673` (`noCall` only) + a 40-value `runOn` fuzz @ `:1683–1699` explicitly "with the H's dropped". |

**Notes for Arm B**

- **B-1 (⚠ `relocAdder` — four independent problems).** (a) **Attribution**: it is *not* a GE2021 gadget. `GE2021Paper.lean` never mentions it (grep `reloc` → 0); its callers are Gidney-2025 `contig*` gadgets (`GidneyPrograms.lean:653/:681/:687/:840/:884/:890`) and all consumers of `relocated_*` live under `Audit/Gidney2025/`. Confirm it belongs in a GE2021 map before spending on it. (b) **Object**: `relocatedAdderCircuit = relabelGate (relocate …) (cuccaro_n_bit_adder_full n accBase)` (`RelocatedTransport.lean:106`) vs a directly-contiguous `Circ` — `GidneyWeld.lean:328–329` says so in the repo's own words, and asks "Same circuit?" answering only with two `#guard`s. (c) **Loop constructors**: `relocMajChain` (`:495`) and `relocUmaChainRev` (`:503`) both use plain `forRange`, the documented failure mode (`GE2021/Adder/Anchor.lean:52–54`). (d) **Contract shape**: `AddSite` is `{n, q, f}` (`AdderContract.lean:69`) with `impl := A.circuit c.n c.q` (`:86`); the relocated adder is a `TwoBaseBoundedAdder` (`TwoBaseBoundedAdder.lean:48`) indexed by `(n, accBase, addBase)`, and **no two-base contract instantiation exists** (grep `TwoBaseBoundedAdder` → 3 files, none under `Contract/`; only `Adder.toTwoBaseBounded` `:107`, the wrong direction).
- **B-2 (what `relocated_sumCorrect` reuse actually costs).** Step 0: use the bundle `relocatedContiguousAdder` @ `:236` (fields `:243/:245/:247/:249/:251`) plus the extra `relocated_gap_frame` `:205` the interface does not carry. Step 1: build a `TwoBaseAddSite` + a two-base `AdderContract` (mechanical, every field a bundle projection). Step 2: the anti-lookalike link (B-1c/d) — the real work. Step 3: only then does `functionalCorrect_transport` (`AdderContract.lean:209`) apply.
- **B-3 (⚠ the "irreplaceable gap frame" is an artefact).** `relocate` (`RelocatedTransport.lean:38`, branch `else if p ≤ addBase + n then p - n - 1`) maps the fill positions ONTO the gap, which is why the gap sits inside the coarse frame **there**. The gadget has no relabel: every wire is in `{accBase..accBase+n-1} ∪ {addBase..addBase+n}` (bodies at `GidneyPrograms.lean:495–510`), so gap-exclusion is a syntactic consequence of the wire lists. Use the **set** predicate `confinedIn`; the natural interval `[accBase, addBase+n+1)` **contains** the gap, and `CircSyntax.lean:535–541` already argues why such a certificate is "true and useless". Note the addend block must be **closed** at `addBase+n` (the k=0 arms touch the carry).

---

### Arm C — exponent / semi-classical QFT

Gadgets: `gExpWindowPrep` @ `GE2021Paper.lean:397–405` · `gExpWindowMeasure` @ `:409–413` · caller `gModExpRwLoaded` `:414–431` · readout `ge2021FullShor` `:1122`.

★★★ **Read the three structural findings (C-1, C-2, C-3) before proving anything in this arm.** They are facts about declaration bodies, and two of them mean a correctness proof of the shipped gadget would be a true theorem about an identity.

| gadget | obligation | reuse this (name @ file:line) | scope | live | adaptation needed |
|---|---|---|---|---|---|
| gExpWindowPrep | cross-IR (leaf) | `scCPhase` @ `QFT/SemiClassical/SemiClassicalQFT.lean:49` | ∀ | ✔ | `Circ.cphaseC c q k = .cif c (.Rz q k)` (`GateLang.lean:206`) lowers through `GateLangLower.lean:80–83` + `:74–76` to **exactly** `scCPhase (off+c) (off+q) (-(π/2^k))`. **No named theorem says so** (grep `cphaseC` → 6 hits, 0 theorems). Write `theorem cphaseC_toBaseCom … := rfl`. **One line, true as written, reorder-independent.** |
| gExpWindowPrep | cross-IR (weld target) | ⚠ **NOT** `scLadderAt`/`scStageAt`/`semiClassicalCountdownAt` — use `recycledLadderFold` @ `QFT/RecycledQFT/Support/RecycledLadderCapstone.lean:78`, or the non-degenerate `recStageFaithful` @ `Crux/RecycledFaithfulQFT.lean:58` | ∀ | ✔ | ⚠ **Refuted.** `ladderAngleAt` (`SemiClassicalTwoRegIQFT.lean:90`) computes the angle from the **wire distance** `jc-(base+k)` and folds over `List.range' (base+k+1) …` — the exponent **increases** along the fold. `gExpWindowPrep` has the exponent **decreasing** (`(g−t)+1`) with controls in a **disjoint** register. No instantiation of `scLadderAt` can match; it already fails at one term (`-π/2` vs `-π/4`). `recycledLadderFold` takes a free angle fn AND a free record-wire map — the shape that actually fits. Also: 4 of the 5 cited `SemiClassicalWeld` theorems are ladder+**measure**+countdown, and `gExpWindowPrep` contains no measurement. |
| gExpWindowPrep | semantics (deferral engine) | ⚠ **NOT** `scCPhase_fold_coherent`/`c_eval_fold_crz_eq` — use `scCPhase_recFold_coherent` @ `RecycledLadderCapstone.lean:229`; `c_eval_recFold_crz_eq` `:255`; `measFixed_recFold` `:208`; matrix `recCrzFold` `:200` (`#verify_clean` `:460–462`) | ∀, 0 hypotheses (`:255`) | ✔ | ⚠ The flat lemmas fold with the **element as control**; `gExpWindowPrep`'s control is the **map** `t ↦ recBase+t`. The repo says so itself at `RecycledLadderCapstone.lean:186–191` ("we cannot reuse `scCPhase_fold_coherent` / `c_eval_fold_crz_eq` verbatim") and built the control-map generalisations. Instantiate `g := fun t => recBase+t`, `tgt := expWire+i`, `a := fun t => -(π/2^((m·wExp+i−t)+1))`. |
| gExpWindowPrep | semantics (MeasFixed supply) | ⚠ **NOT** `measFixed_of_measure` @ `SemiClassicalQFTIQFTIdentify.lean:339` — use `measFixed_target_cnot_of_measFixed_ctrl` @ `Recycled/Interleaved/RecycledEHInterleavedDeferral.lean:1068`; `measFixed_target_recordResetBody` `:1128`; `measFixed_basis0` `:1828`; `measFixed_conj` @ `SemiClassicalQFTIQFTIdentify.lean:344` | ∀ | ✔ | ⚠ `measFixed_of_measure` gives MeasFixed only **after** an explicit `BaseCom.measure j`, and the record wires are **CNOT targets** (`Circ.mzRecord = measure q ; cif q (CX q rec; X q)`, `GateLang.lean:222`), never measured — the justification offered is also circular (it points at the very measurement being deferred). Bundle into a per-group invariant mirroring `RecordsMeasFixed` @ `Deferral.lean:86` with discharger `crossCtrls_measFixed` `:181`. |
| gExpWindowPrep | semantics (application template) | `crossWindowFFBit_coherent_under_measFixed` @ `RecycledEHInterleavedDeferral.lean:209` (application at `:216`); reshaping kit `crossCtrls` `:128`, `crossAngW` `:133`, `crossAngW_recWireFF` `:138`, `crossWindowFFBit_eq_flat` `:152` | ∀ | ✔ | The worked precedent for exactly this fold, `#verify_clean`. Copy verbatim rather than re-deriving. |
| gExpWindowPrep + Measure | cross-IR (the missing bridge) | **BUILD — a `Circ.toBaseCom` forRange lowering lemma** | — | — | The `.forRange` arm (`GateLangLower.lean:126–137`) is an **`Option`-valued** `List.foldl`, not `js.foldl (Com.useq …) cskip`. No parametric lemma turns one into the other. Existing welds are five `by rfl` theorems at **concrete numerals** over a **different** gadget set `scGadgets` (`SemiClassicalWeld.lean:52, :75/:81/:87/:93/:99`), gated by `#print axioms` not `#verify_clean`, with **zero consumers**. Prove by induction over `forRange`. **This — not the fold algebra — is the actual blocker.** |
| gExpWindowMeasure | cross-IR | ★ `mzRecord_toBaseCom` @ `ProgramAdapters/CircBaseComBridge.lean:97`; `_isSome` `:108`; `inner_eq_recordResetBody` @ `CircRecordChannel.lean:47`; `mzRecord_toBaseCom_record` `:55` | ∀ | ✔ | **DONE — the one finished `Circ gadget → BaseCom → existing density theorem` example in the repo.** The lowered `cif` body **IS** `recordResetBody` definitionally, so the ~27 gated theorems of `RecycledOutcomeRecord.lean` apply to the shipped program with no re-proving. Lift over the `forRange` by `List.foldl` induction. |
| gExpWindowMeasure | ancilla | `mzRecord_ctrl_reset` @ `CircRecordChannel.lean:73` (source `RecycledOutcomeRecord.lean:279`, `#verify_clean`) | ∀ | ✔ | This **is** the ResetSafe/ReturnsZero obligation for `expWire+i`. Fold template `recycledIterMeasRec_fold_ctrl_reset` @ `RecycledOutcomeRecord.lean:685` (+ `_right` `:702`). |
| gExpWindowMeasure | ancilla (non-vacuity) | `cnot_records_bit` @ `RecycledOutcomeRecord.lean:637` | ∀ (in the underlying CNOT lemma) | ✔ | Certifies the record band is not a no-op. Stated with ctrl fixed at wire 0; restating at `expWire+i` is a two-line copy. |
| gExpWindowMeasure | ancilla (recycling identity) | `recycledStageRec_factorization` @ `RecycledOutcomeRecord.lean:661`; `recycledIterMeasRec_factorization` `:732` | **1cfg** (ctrl = wire 0, dim = 1+t) | ✔ | Relocate rather than re-prove: `RecycledFaithfulBased.lean:57–115` (`recG`, `embRecG`, `pkRecG`, `distStageG`, `RecInvariantG`) + `SwapRelocation.lean` already generalise the base offset. |
| gExpWindowMeasure | cross-IR (routing constraint) | `mzOnly_rejects_mzRecord` @ `CircEGateBridge.lean:504` | 1cfg | ✔ | A Bool fact, not a semantics theorem (`CircRecordChannel.lean:17–20` says so). Consequence: `Represents`/`toEGate` are unavailable for this arm — `Gate` has no H/Rz/measure (`GateLang.lean:984`). `Circ.toBaseCom` is the only route. |
| both gadgets | wiring | `CircIR.confinedIn` family @ `CircSyntax.lean:543/:556/:565/:608/:634/:639/:652`; template `ppBody_confinedIn` @ `Unlookup/Layout.lean:101` | ∀ | ✔ | Mechanical. ⚠ the `cif` **control** wire counts as touched (`Circ.wires` cif arm, `GateLang.lean:712`), so the record band must be inside the set. |
| both gadgets | wiring (classical slots) | `CircIR.classicalSlotsOK` @ `CircSyntax.lean:118`; `Circ.classicalOK` @ `GateLang.lean:673–697` | ∀ | ✔ | **True as written.** ⚠ `classicalOK` returns FALSE on any `.call` (its own comment `:688–690`), so run it on `ge2021FullShorInst` (`GE2021Paper.lean:1220`) and close by `decide`. |
| both gadgets | resource | `ToffFree` @ `Unlookup/Cost.lean:262`; `toffFree_seq` `:265`; `toffFree_forRange` `:294`; `toffFree_of_toff_zero` `:287`; `cost_forRange_sum` @ `CircCostLoops.lean:98`; `cost_seq` `:171` | ∀ | ✔ | **True as written, reorder-independent.** Closes `GE2021Paper.lean:1069`'s prose "the semi-classical QFT is TOFFOLI-FREE" in a few lines. ⚠ `rzCost` files index k≥3 under `rot`, not `t` (`GateLang.lean:1060–1066`) — a T-count needs the AQFT-drop route, not this table. |
| whole arm | cross-IR (circuit counterpart) | `interleavedPerWindowRecycledFF` @ `Audit/GidneyEkera2021/Recycled/Interleaved/RecycledEHInterleaved.lean:541` (+ `crossWindowFFBit` `:490`, `crossWindowFF` `:503`, `windowPrepFF` `:509`, `windowMulUFF` `:515`, `windowRecyclePerBit` `:525`, `ffAngleAt` `:481`, `expBitPos` `:475`) | ∀ | ✔ | Five mismatches to close before any weld: (i) order P,M,FF,R,Z vs (FF+H),M,mzRecord; (ii) circuit splits cross-window from within-window feed-forward, the program merges them; (iii) `expBitPos` is MSB-first, the program LSB-first; (iv) angle = raw gap vs gap+1; (v) `windowRecyclePerBit` applies `recordResetBody` **bare**, `mzRecord` lowers **with** the outer `Com.meas` (the stronger form). |
| whole arm | wiring | `interleavedPerWindowRecycledFF_wellTyped` @ `RecycledEHInterleaved.lean:722`; `_qubitCount` `:763`; `_quantumHeldWidth` `:772`; `_heldWidth_eq_INC1` `:780`; `_recordBandWidth` `:787` (23 `#verify_clean` in file) | ∀ | ✔ | These are the **Props** for what the program asserts only by `#guard` (`GE2021Paper.lean:1493/:1506/:1517/:1533`). They are about `BaseCom`, so they discharge the **lowered** program. |
| whole arm | semantics (payoff) | `interleavedFF_eq_coh` @ `RecycledEHInterleavedDeferral.lean:1776`; `_fromZero` `:1869`; ~60 MeasFixed-propagation lemmas `:548–1250`; success `interleavedRecycled_success_fromZero_of_marginal` @ `…Tier4.lean:183` | ∀ | ✔ | Nothing to re-derive — this is what a corrected program-side weld unlocks. Tier4 rests on `EHNoWrap` + one named open Prop `RecycledPhiTwinMarginal` (`:148`), threaded as a hypothesis, not an axiom. |
| readout (`Circ.mz` loop @ `:1122`) | cross-IR | `denote_eq_toEGate` @ `CircEGateBridge.lean:293`; `_of_mzFragment` `:416`; `mzFragment` `:142`; `mzOnly_accepts_general_record_bit` `:507` | ∀ | ✔ | ★ The **only** part of this arm with a live cross-IR route today. `decide` the guard on the instantiated readout ⇒ SameAction/Refines for free. Can be done in parallel by another agent. |
| readout | semantics (endpoint) | `partialMeasDensity_outer` @ `Shor/MeasuredQPE.lean:103`; `partialMeasDensity_eq_fibre_sum` @ `Oracle/Measured/EHMeasuredUnarySemiClassical.lean:88`; `scTwoRegIQFT_partialMeasDensity_eq` `:159`; `semiClassicalTwoRegIQFT_bornMarginal_lifted_holds` @ `SemiClassicalTwoRegIQFT.lean:1226` | ∀ | ✔ | Finished at the circuit layer. ⚠ stated about the **full-width** `scTwoRegIQFT` — the opposite of the recycled program; reachable only through `recordWiresEquiv` @ `RecycledOutcomeRecord.lean:798` / `recTupleEquiv` `:858`. ⚠ also needs a channel-PURITY certificate (`c_eval C ρ₀ = pureDensity φ`), which is a second real obligation — see §3(b). |
| whole arm | existing evidence | ⚠ `#guard`s @ `GE2021Paper.lean:1493/:1506/:1517/:1533` | 1cfg | ✔ | Not proofs. `:1533` additionally routes through `partial def flatC`, so **no tactic can prove anything about it**. Restate the first three as Props over `ge2021FullShorInst`. |
| gExpWindowPrep / Measure | any Prop | **none exists** | — | — | `grep -rn "gExpWindow" FormalRV --include=*.lean` → 7 hits, all in `GE2021Paper.lean`: `:397`, `:409` (declarations), `:424`, `:429` (call sites), `:1092` (comment), `:1520`, `:1533` (inside `#guard`). Zero declarations anywhere name either gadget. |

**Findings for Arm C (read before proving)**

- **C-1 ★ The phase corrections are applied to a `|0⟩` wire and are therefore IDENTITIES.** `gExpWindowPrep` runs the whole `cphaseC` fold **before** the `H` (`GE2021Paper.lean:400–405`). The target `expWire+i` is `|0⟩`-supported there (fresh at m=0; reset by the previous group's `mzRecord`, which is exactly what `mzRecord_ctrl_reset` proves), and `Rz` on `|0⟩` is a global phase. The repo has already diagnosed this exact defect on its own object: `RecycledLadderCapstone.lean:62–72` carries a live "⚠️ ABANDONED — DEGENERATE" banner, repeated at `RecycledTwoRegCapstone.lean:952–963`. Worse, the ordering means group `m` reads record slots `t ∈ [m·wExp, m·wExp+i)` that `gExpWindowMeasure` writes only **afterwards** (`GE2021Paper.lean:412–414`, order fixed by `:424–430`): at the file's own `wExp=2`, **100% of group 0's corrections read an unwritten wire**. The `#guard` @ `:1517–1527` is counting exactly these dead reads.
- **C-2 The read Hadamard is missing.** `gExpWindowMeasure`'s body is `forRange i (Circ.mzRecord …)` and nothing else — no basis change, so the exponent wire is read in the **computational** basis despite the docstring at `:406` saying "frequency basis". The correct stage is `recStagePaperOrder` @ `Crux/RecycledFaithfulPaperOrder.lean:72`: **H0 ; fold ; pk ; H0 ; meas** — two Hadamards. The program has one, in the wrong place, i.e. a **third** order that neither side of `recStageFaithful_eq_paperOrder` (`:318`) / `recCountdownFaithful_eq_paperOrder` (`:337`) covers. Those theorems are the **spec** and a freedom to exploit **after** the fix — not a certificate that the shipped order is fine.
- **C-3 The angle index is off by one.** `Circ.Rz q k` lowers to `-(π/2^k)` (`GateLangLower.lean:74–77`); the repo convention (`ladderAngleAt` @ `SemiClassicalTwoRegIQFT.lean:90`, `inverse_qft_phase_ladder` @ `QPE/QPE.lean:60`) uses index = the **gap**. `gExpWindowPrep` passes `(g−t)+1` (`GE2021Paper.lean:404`), a factor-2 phase error, and its own docstring (`:395–397`) claims `2π/2^(g−t+1)` while the code emits `2π/2^(g−t+2)`. Resolve before any weld; every downstream deferral lemma is stated at `ladderAngleAt`'s convention.
- **C-4 `recStageFaithful_eq_paperOrder`'s hypotheses.** `hctrl` (proj 0 commutes with `pk k`) is **not** dischargeable by wire-disjointness — wire 0 is the reused control that `pk` must be controlled on, and the cited `proj_comm_controlled_Rz` (`SemiClassicalQFTIQFTIdentify.lean:68`) holds only because **both operands are diagonal** (its own docstring `:64–66`). No general "control projector commutes with controlled-U" lemma exists (all 21 `proj_comm*` declarations are diagonal / wire-disjoint / band-disjoint / map-qubits variants). `hpk_rec` **is** dischargeable by disjointness (records 500+, multiply on 0..40 ∪ 900).

---

## 4. TEMPLATES — one best module to copy per obligation column

| column | copy this module | why this one |
|---|---|---|
| **anchor** (anti-lookalike) | `FormalRV/Shor/ProgramAdapters/GE2021/Unlookup/Bodies.lean` (theorems `:86/:90/:94`, defs `:33–:80`) | Two imports only (`GidneyPrograms` + `ProofGate`). One `rfl` theorem per gadget: `(gidneyGadgets.find "powerProduct").map (·.body) = some (ppBody …)`. It is the guarantee that the certified object IS the shipped gadget, and it keeps the cost/layout columns at SYNTAX tier. |
| **anchor** (whole-loop variant) | `GE2021/Runway/Base.lean` (`rwAdder` `:71`, `rwAdder_eq` `:92`, four Bool facts `:98–101`) | When you need a base-symbolic re-parameterisation of an entire loop rather than a body. Its docstring records the key observation: `Circ.expand` produces one fixed AST independent of the parameters, so `basisDefined`/`classicalFree`/`ctrlFree`/`hasCall` are ∀-parameter by `rfl`. |
| **cost** (constant-cost body) | `GE2021/Runway/Cost.lean` (`cMajCost` `:45`, `cMajBodyB_cost` `:47`, `cAdderB_cost` `:57`, `gRunwayAdd_cost` `:64`, `_toff` `:80`, `_cliff` `:90`; 6 `#verify_clean` `:101–106`) | Cleanest ∀-parameter cost column in the repo, no `decide`. Three imports (`Runway/Base` + `CircCostLoops` + `ProofGate`) — SYNTAX-tier pure, so it cannot regress the layering check. |
| **cost** (index- or data-dependent, multi-stage) | `GE2021/Unlookup/Cost.lean` (`ToffFree` `:262`, `toff_seq` `:248`, `toffFree_forRange` `:294`, payoff `unlkAt_toff_eq_phaseupToff`); the stage ASTs `measStage`/`flipStage`/`resetStage`, the composite `unlkAt` and the anchor `unlkAt_is_expansion` now live in `GE2021/Unlookup/Bodies.lean` | The only worked composite: 7 stages → exact Toffoli count at every width, ending in a theorem that **retires a `#guard` family** (`GE2021Paper.lean:617–623`). Copy the 5-step shape verbatim. |
| **cost** (loop algebra — do not rebuild) | `ProgramAdapters/CircCostLoops.lean` (`costScale` `:40`, `Cost_add_def` `:43`, `foldl_optCost_sum` `:85`, `cost_forRange_sum` `:98`, `foldl_toff` `:126`, `cost_forRange_const` `:141`, `cost_seq` `:171`) | Imports only `GateLang` + `Mathlib.Tactic.Ring` + `ProofGate` — deliberately sees no Contract, no semantics, no paper. Keep it that way. ⚠ every rule fixes `costN? 0`; nothing covers a gadget under `Circ.ctrl`. |
| **wiring** (contiguous footprint) | `GE2021/Runway/Layout.lean` (`majBody_wires` `:46`, `umaBody_wires` `:54`, `gRunwayAdd_confined` `:65`, `gRunwayAdd_layoutSafe` `:96`) | ∀-parameter footprint with **no `decide`**, descending three nested loops, ending at the `LayoutSafe` obligation itself. Three imports. |
| **wiring** (multi-block footprint) | `GE2021/Unlookup/Layout.lean` (`ppSet` `:46`, `ppBody_confinedIn` `:101`, `relBody_confinedIn` `:170`, `mpfSet` `:247`, `mpfBody_confinedIn` `:251`) | The `confinedIn` set idiom, plus explicit handling of k=0 degeneracy. ⚠ restate over `GExpr` before copying (note **A-4**) — the cost column already obeys that rule (`Cost.lean:419–424`), the layout column does not. |
| **wiring — ANTI-TEMPLATE** | `GE2021/Adder/Layout.lean` | Source of **all three** baselined tier violations (`scripts/check_layering.py:239`): SYNTAX importing CERTIFICATE, SYNTAX importing TRANSLATION, SYNTAX reaching a SEMANTICS module. Do not imitate. |
| **ancilla** (reversible, full column) | `FormalRV/Arithmetic/AdderContract.lean` (`AddSite` `:69`, `roles` `:109`, `restoresBorrowed` `:133`, `preservesInvariant` `:144`, `ancInv_seq` `:184`, `frame_seq` `:194`; 12 `#verify_clean`) | The only place in the repo where the whole vocabulary is instantiated end-to-end over an arbitrary backend, and the only `ReturnsZero` (`:152`) and `SpaceBound` (`:172`) instances. ⚠ `returnsZero`/`resetSafe` there are **documented-vacuous** (clean role = `False`) — the load-bearing facts are `:133` and `:144`. |
| **ancilla** (measured, real reset role) | `GE2021/QROM/Workspace.lean` (`readerRoles` `:39`, `restoresBorrowed_reader` `:47`, `address_preserved` `:56`, `resetSafe_reader` `:64`; `#verify_clean` `:74–76`) | The first non-vacuous `reset` role on a real gadget, unconditional (`Pre = True`). Copy its four-line proof shape: declare the reset role, `rintro` the witness, `rw` the `*_anc_cleared` lemma, `rfl`. |
| **ancilla** (loop invariant) | `Arithmetic/ObliviousRunwayAdder/RunwayAdderMultiAdd/Preserve.lean` (`IterReady` `:47`, `segAdd_preserves_IterReady` `:137`, `runwayAddK_prefix_preserves_IterReady` `:159`, `runwayAddK_preserves_IterReady` `:178`) | The repo's **one** worked example of a workspace invariant surviving a whole k-fold adder loop, splitting own-segment restoration from other-segment framing. This is the induction to transplant for the missing ancilla loop rule. |
| **semantics** (measured Circ program) | `GE2021/QROM/Shipped/{Lowering,Functional,Workspace}.lean` (`LowersToReader` `:86`, `denote_eq_reader_of_lowersToReader` `:90`, `functionalCorrect_of_lowersToReader` @ `Functional.lean:63`, `restoresBorrowed_of_lowersToReader` / `resetSafe_of_lowersToReader` @ `Workspace.lean:72/:93`) | Fully **generic** despite the folder name: quantified over an arbitrary `Cfg`. Prove one `LowersTo…` relation and three obligations transfer with no new induction. This is the architecture to imitate for every other gadget. |
| **cross-IR** (measured rail) | `ProgramAdapters/CircEGateRail.lean` (`simulatesVia_toEGate` `:102`, `inState_proj` `:112`, `*_of_egate` `:126/:138/:150/:161`, `restoresBorrowed_frame_of_boundedBy` `:230`, retrofit instance `:267–:312`) | The whole measured cross-IR column from **one Bool side condition** `mzFragment (prog c) = true`. `:230` is the best trade in the layer: a `by decide` layout fact buys an infinite-role `RestoresBorrowed` with zero circuit evaluation. ⚠ the classical register is outside the rail by construction (`:364`, `CircEGateBridge.lean:467`). |
| **cross-IR** (Gate rail, symbolic base) | `GE2021/Runway/Anchor.lean` (`cAdderB_lit` `:42`, `cAdderB_expands` `:47`, `adder_toGateB` `:60`, `noVar_k_rwBaseE` `:90`) | Shows the `noVar` side condition (`Equiv.noVar` `:283`, `eval_cons_of_noVar` `:295`) that lets a symbolic base survive the loop-variable extension — and shows why keeping this **out** of `Base.lean` keeps Layout/Cost at SYNTAX tier. |
| **cross-IR** (BaseCom rail — the finished example) | `ProgramAdapters/CircRecordChannel.lean` (`inner_eq_recordResetBody` `:47`, `mzRecord_toBaseCom_record` `:55`, `mzRecord_ctrl_reset` `:73`; 3 `#verify_clean` `:87–89`) + `CircBaseComBridge.lean` (`cphase_toBaseCom` `:64`, `mzRecord_toBaseCom` `:97`) | The one end-to-end `Circ gadget → BaseCom → existing density theorem` chain in the repo. Its **module split is load-bearing**: `CircBaseComBridge`'s import closure is 4 modules, `RecycledOutcomeRecord`'s is 284 — keep raw lowering theorems light, density identification heavy. |
| **cross-IR — MANDATORY companion** | `CircBaseComBridge.lean` (`comReady_not_sound` `:134`, `ctrlH_toBaseCom_bang_is_cskip` `:144`, `ctrlH_comReady` `:126`, `ctrlH_toBaseCom_none` `:129`) | A kernel falsification: `Circ.comReady` is **not** a totality guard. Never justify a density statement with it. Pair every `toBaseCom!` use with an `isSome = true` fact, or your theorem is about `Com.cskip`. |
| **density semantics** | **BUILD** — `FormalRV/Contract/Instances/BaseComIR.lean`; template = `Contract/Instances/CircIR.lean:119–131` (`denoteInterp` + `denoteSequential`) | ~15 lines, no new mathematics. ⚠ both defs must be `noncomputable` (`c_eval` is, `Core/DensitySem.lean:36`) — copying `CircIR.lean:76/94` verbatim fails to compile. See §3(b). |
| **witness / anti-vacuity** | `GE2021/Runway/Witness.lean` (`witF` `:63`, `wit_kClean` `:65`, `wit_operands` `:72`, `gRunwayAdd_witness_value` `:77`, `gRunwayAdd_nonvacuous` `:85`, `gRunwayAdd_nonidentity` `:40`) | Fuller than the Adder one — it also proves the gadget is **not the identity**. Mandatory: `#verify_clean` cannot see vacuity, and this repo has shipped vacuous flagship theorems before. COMPOSITION tier, so it may import anything. |
| **file naming / layering** | `scripts/check_layering.py` (`TIER_ORDER` `:154`, `TIER_PATTERNS` `:173–207`, `TREE_PREFIXES` `:149`, `KNOWN_TIER_VIOLATIONS` `:239`) | The tier is the **obligation**, not the gadget. Name files `<Gadget>/Bodies.lean`, `/Cost.lean`, `/Layout.lean` (SYNTAX); `/Functional.lean`, `/Workspace.lean` (CERTIFICATE); `/Witness.lean` (COMPOSITION). An unlisted violation FAILS the build; a listed edge that stops firing prints `[tighten]`. The script self-tests ~20 rules on synthetic graphs every run, so a green run has teeth. |

---

## 5. THE CRUX ANSWERS

### (a) Does a workspace sequential-composition lemma exist?

**PARTLY. Two of the five workspace obligations have one; the two the milestone needs do not; and no loop/fold rule exists for any of them, in any IR.** Verified this session by direct grep over `FormalRV/**/*.lean` for `restoresBorrowed_seq|resetSafe_seq|ancillaRestored_seq|returnsZero_seq|preservesInvariant_seq|functionalCorrect_seq` — **9 hits total**, all accounted for below; there are no others.

**EXISTS** (all in `FormalRV/Contract/Transfer.lean`, `namespace Sequential` `:385–451`, all `theorem`, all kernel-clean):

| lemma | line | form | note |
|---|---|---|---|
| `Sequential.out_seq` | `:391` | `φ.out (fun c => Sq.seq (i₁ c) (i₂ c)) c = φ.run (i₂ c) (φ.out i₁ c)` | the engine every §4 lemma runs on; `simp only [Interp.out, Sq.run_seq]` |
| `Sequential.functionalCorrect_seq` | `:399` | two-stage, explicit `mid` | |
| `Sequential.functionalCorrect_seq_of_stages` | `:414` | `hrun` + `hlink` + stage-2 cert | the form a caller actually has |
| `Sequential.returnsZero_seq_of_stages` | `:427` | **one-sided**: `hrun : ψ.run = φ.run`, `hlink : ∀ c, Pre c → φ.out i₁ c = ψ.inState c`, `h₂` | sound **only** because `ReturnsZero` is a property of the exit state alone |
| `Sequential.preservesInvariant_seq` | `:442` | **two-premise**, arbitrary `i₁ i₂` | the only two-premise workspace rule in the repo |

`Sequential` instances exist for every IR and are all `run_seq _ _ _ := rfl`: `GateIR.sequential` `Instances/GateIR.lean:75`, `EGateIR.sequential` `Instances/EGateIR.lean:107`, `CircIR.sequential` `Instances/CircIR.lean:94` (applyNat), **`CircIR.denoteSequential` `Instances/CircIR.lean:129`** (denote — the one the measured chain needs).

**DOES NOT EXIST:** `restoresBorrowed_seq*`, `resetSafe_seq*`, `ancillaRestored_seq*`, and **any loop/fold rule for any ancilla obligation** (`Contract.Sequential` is binary only, `Obligation.lean:363`). For contrast the other two columns are complete: layout has `confinedIn_seq/forRange/forRangeH/forRangeDown` (`CircSyntax.lean:556/:565/:574/:583`), cost has `cost_seq` + `cost_forRange_sum/H/Down` (`CircCostLoops.lean:171/:98/:108/:116`). `Contract/README.md:194` "Known gaps" does **not** list the missing seq rule — this is an **undocumented** gap. `returnsZero_seq_of_stages` itself has **zero consumers** repo-wide, so `hlink` has never been produced for a real gadget.

**Cost to close, precisely:**

1. **`resetSafe_seq_of_stages`** — a **verbatim copy** of `:427` with `ReturnsZero → ResetSafe` and `o (…) = 0 → = v`; proof body (`intro c hc o v hov; rw [Sq.out_seq, hlink c hc]; have := h₂ c hc o v hov; rwa [Interp.out, hrun] at this`) unchanged. The adversarial pass **compiled both the literal-verbatim and the renamed version** against the built oleans: `success: true, diagnostics: []`. ≈8 lines.
2. **`restoresBorrowed_seq_of_stages`** — **NOT a copy.** `RestoresBorrowed` (`Obligation.lean:190`) compares the exit reading to `o (φ.inState c)`, not to a constant, so it needs **both** stages' certificates plus `hlink`; and the one-sided `hrun/hlink` pattern is actively **unsound** for it because `hlink` pins `ψ.inState c = φ.out i₁ c`, exactly the state you must compare *away from*. Shape: `(hrun) (hlink) (h₁ : RestoresBorrowed φ Pre roles i₁) (h₂ : RestoresBorrowed ψ Pre roles i₂) : RestoresBorrowed φ Pre roles (fun c => Sq.seq (i₁ c) (i₂ c))`, proved by the chain `o(out) = o(ψ.inState) = o(φ.out i₁) = o(φ.inState)`. ≈7 lines.
3. **The loop rule** — `preservesInvariant_forRange` over `Circ.denote`'s own `List.foldl` (`GateLang.lean:938–946`), transplanting the induction from `runwayAddK_prefix_preserves_IterReady` (`Preserve.lean:159`). On the EGate side the plumbing exists: `applyNat_foldl_eseq` / `applyNat_foldr_eseq` (`CircEGateBridge.lean:264/:275`) turn a loop's circuit into a `List.foldl` of actions. **Without this, items 1–2 buy two-gadget composites only, and every GE2021 gadget is a loop.**

**Available today without writing anything:** restate the borrowed goal as an invariant `inv c s := ∀ o, roles.borrowed c o → o s = o (φ.inState c)` and use `preservesInvariant_seq`; that restatement is `Iff.rfl` (same move as `returnsZero_iff_preservesInvariant` @ `Transfer.lean:96`). ⚠ **Price:** `h₂` demands stage-2 restoration **from an arbitrary state**, not merely from its own `inState`. Frame-shaped lemmas satisfy it (`Adder.frame` @ `Arithmetic/Adder.lean:59` is ∀-state — which is exactly why `frame_seq` @ `AdderContract.lean:194` works); register-shaped ones do not (`A.addendRestored` is used at `c.f` under `Pre = A.ancClean …`, `AdderContract.lean:137/:89`). **Triage each gadget's frame lemma for ∀-state-ness first — that, not the composition lemma, is the work.**

⚠ **Two corrections to the survey's framing, both from refutations.** (i) `frame_seq` (`AdderContract.lean:194`) is **not** "the missing `restoresBorrowed_seq`, hand-encoded", and is **not** the template: the generalisation it supposedly needs — `preservesInvariant_seq` at two independent `i₁ i₂` over any IR — **already exists** at `Transfer.lean:442`, and `frame_seq` is its specialisation at `i₁ = i₂ = impl A` (same backend, same `n`, **same base offset `q`**), so it cannot even state "adder at q₁ then adder at q₂". Its invariant is also over raw wire **positions** with Bool equality rather than `roles.borrowed` **readings** with Nat equality, and it covers only the frame disjunct of `roles A` (`:111–113`). Its `#verify_clean` gates are at `AdderContract.lean:235/:236` — **both** are gated (the survey said `frame_seq` was not). (ii) `returnsZero_iff_preservesInvariant` (`:96`) is `Iff.rfl` at **one fixed invariant** and transports nothing between two different invariants; the lemma actually needed to consume `libAdder_preservesInvariant` (`GE2021/Adder/Workspace.lean:43`, stated at the opaque `ancInv`/`ancClean`) is invariant **weakening**, `PreservesInvariant.imp`, which **does not exist** (grep `PreservesInvariant.imp|.mono |.weaken|preservesInvariant_of_` → 0; `:87` is `mono_pre`, the *precondition*). It is ~3 lines; add it.

---

### (b) Is Contract's `Interp` shape compatible with a superoperator, or is a different obligation needed?

**YES — compatible, exactly, with no coercion. No new obligation is required. What breaks is the three reading-based workspace roles, and the fix is `PreservesInvariant`.**

Verified this session by reading the declarations:

- `abbrev Superoperator (dim) := DensityMat dim → DensityMat dim` @ `FormalRV/Core/DensitySem.lean:25`
- `noncomputable def c_eval {dim} : BaseCom dim → Superoperator dim` @ `:36`

so `c_eval` unfolds to `BaseCom dim → DensityMat dim → DensityMat dim`, which is **literally** `Interp.run : C → S → S` (`Contract/Obligation.lean:73`) at `C := BaseCom d`, `S := DensityMat d`. A superoperator is a deterministic total map on densities — the nondeterminism is already inside the state, not in the arrow. **`Interp`'s shape is not the obstruction.** (Confirmed no density `Interp` exists today: the only four constructions repo-wide are `GateIR.lean:53`, `EGateIR.lean:85`, `CircIR.lean:77`, `CircIR.lean:120`, plus two `Cfg`-specialised reuses.)

The `Sequential` law is free: `@[simp] theorem c_eval_useq {dim} (c₁ c₂ ρ) : c_eval (Com.useq c₁ c₂) ρ = c_eval c₂ (c_eval c₁ ρ) := rfl` @ `DensitySem.lean:98` (companions `c_eval_meas` `:102`, `c_eval_embedU` `:109`, both `rfl`). The adversarial pass elaborated the instance plus three §4 consumers against the built oleans: **success, 0 errors**, `#print axioms` = `[propext, Classical.choice, Quot.sound]`.

**Deliverable (~15 lines, new file `FormalRV/Contract/Instances/BaseComIR.lean`):**

```
noncomputable def interp (dim) (inState : Cfg → DensityMat dim) :
    Interp Cfg (BaseCom dim) (DensityMat dim) where
  run := c_eval
  inState := inState
def seqOp (dim) : SeqOp (BaseCom dim) := { seq := Com.useq }
noncomputable def sequential (dim) (inState) : Sequential (interp dim inState) where
  toSeqOp := seqOp dim
  run_seq := c_eval_useq          -- or `fun _ _ _ => rfl`; both verified
```

⚠ **Both defs must be `noncomputable`** — `c_eval` is (`DensitySem.lean:36`), and copying the `CircIR.lean:76/94` shape verbatim fails with "consider marking it as 'noncomputable'". That is the single thing that makes the naive copy not compile.

**What survives at `S := DensityMat d`:**

- **`FunctionalCorrect`** (`Obligation.lean:98`) — `V` is arbitrary, so `V := DensityMat d`, `decode := fun _ ρ => ρ`, `eval := fun c => pureDensity (ψ_out c)`. At those settings it **is** the repo's `_channel` theorem shape `c_eval C ρ₀ = pureDensity φ`, so every existing `_channel` theorem becomes an instance by `fun c hc => <the theorem>`, no new mathematics. Live examples: `measuredUnaryPipeline_channel` @ `Oracle/Measured/EHMeasuredUnaryPipeline.lean:349` (`#verify_clean` `:386`), `expWindowStepOfAtMulMeasuredUnary_channel` @ `Modexp/WindowPass/EHWindowStepMeasuredUnary.lean:271`, ~20 more in `Arithmetic/PowerProductLookup/` including the composition workhorse `c_eval_seqOf_map_channel` @ `SplitLookup6Semantics.lean:74`.
- **`PreservesInvariant`** (`Obligation.lean:211`) — `inv : Cfg → S → Prop` is arbitrary, so it expresses **both** (i) ancilla cleanliness `inv c ρ := proj q d false * ρ = ρ`, verbatim `recordMeas_ctrl_reset`'s conclusion (`RecycledOutcomeRecord.lean:279`), and (ii) **success bounds** `inv c ρ := bound ≤ ∑ x ∈ good, partialMeasDensity (2^kctrl) x.val ρ`, verbatim `good_outcome_density_transport`'s conclusion (`Oracle/OracleWeld/EHBennettOracleWeld.lean:122`, `#verify_clean` `:153`).
- **`Sequential`** by `rfl` ⇒ all of `Transfer` §4 at the density level for free.
- **Cost column** without instantiating semantics: `SeqOp` is trivial and `Additive.eval_seq` is discharged verbatim by `comRVecComponentwiseUpper_useq` @ `Resource/BaseComResourceVector.lean:465` over `:448`.

**What BREAKS — do not paper over it:** `ReturnsZero` / `RestoresBorrowed` / `ResetSafe` are stated through **readings** `o : S → Nat` (`WorkspaceRoles` fields `Obligation.lean:135/:140/:144`). There is no `Nat`-valued reading of a density matrix expressing `proj q d false * ρ = ρ`. **Do not invent a Nat encoding.** Use `PreservesInvariant`, and record `WorkspaceRoles.empty` (`:149`) as the honest witness that the reading-based slots are unused — exactly what `empty`'s docstring is for. Second limit: `FunctionalCorrect` states **equality only**, so a success *lower bound* cannot be phrased with it — the other reason `PreservesInvariant` is the density workhorse.

**⚠ `SimulatesVia` is NOT the classical→density lift.** With `π := fun f => pureDensity (f_to_vec d f)` the *hypothesis* is exactly `eGate_toCom_basis` (`Shor/EGateToUnitaryBridge.lean:180`, ∀-parameters, live) — but **every** transport in `Transfer.lean:239–301` runs φ₂ (coarse) ⟶ φ₁ (fine), i.e. carries a **density** certificate **down** to a Boolean one. Here π is an *embedding*, not a projection; `Transfer` has no along-an-embedding lemma and `SimulatesVia` has no `symm` (only `SameAction.symm` `:149`). Two further blockers on that route: `baseComInterp` does not exist until you build it, and the GE2021 gadgets are `Circ` not `EGate`, so you would additionally need `simulatesVia_toEGate` (`CircEGateRail.lean:102`) plus a `SimulatesVia.trans` that also does not exist. **Conclusion: prove the density column at the density level from the start; do not plan to inherit it.** The `_channel` family is the repo's answer and it is large.

**Three caveats to carry.** (i) `DensityMat dim := Square dim = Matrix (Fin (2^dim)) (Fin (2^dim)) ℂ` (`MatrixFoundations.lean:61`) — a bare matrix abbrev with **no** PSD and **no** trace-1 constraint; nothing is vacuous, but "density" carries no physicality, so do not read a `partialMeasDensity` conclusion as a probability without separately establishing normalisation. (ii) `d` and `kctrl` **cannot be `Cfg` fields**: `Interp Cfg C S` fixes `C` and `S` independently of `Cfg` while `BaseCom d`/`DensityMat d` depend on `d`, so the Contract wrapper is per-`(d, kctrl)` and the `∀d ∀kctrl` quantification stays outside the Contract layer (the underlying theorems keep full generality). (iii) `partialMeasDensity_outer` (`MeasuredQPE.lean:103`) and `good_outcome_density_transport` speak only about **pure** `φ · φᴴ`; a measured channel's output is generically **mixed**, so the channel-purity certificate `c_eval C ρ₀ = pureDensity φ` is a **second real obligation** (`MeasuredQPE.lean:37–44` flags it as un-discharged there). Transplant `measuredUnaryPipeline_channel` for new gadgets; do not budget purity as free. `good_outcome_density_transport` also needs a second load-bearing hypothesis `h_rev`, the reversible Born bound.

**Falsification test — run before building anything on top.** Restate three existing theorems as one-liners: `good_outcome_density_transport` (`EHBennettOracleWeld.lean:122`) as `PreservesInvariant`; `measuredUnaryPipeline_channel` (`EHMeasuredUnaryPipeline.lean:349`) as `FunctionalCorrect`; `recordMeas_ctrl_reset` (`RecycledOutcomeRecord.lean:279`) as `PreservesInvariant`. If any fails to typecheck as `fun c hc => <existing theorem>`, the `Interp` is shaped wrong and everything above it is wasted.

---

## 6. ORDERING — dependency order, cheapest real value first

**Step 0 (no code, ~1 h). Read the traps.** Four facts change what you should build, and three of them mean a proof written today would be a true theorem about an identity:

- `Circ.wires` (`GateLang.lean:705`, catch-all `:723`) and `Circ.costN?` (`:1085`, `.call ⇒ none`) are **blind to `.call`**. Every fold theorem must be about `expand`/`instantiate` + `hasCall = false`.
- Three rails, three altitudes: **Gate** ≤ `gRunwayAdd` (blocked above by `segProg_not_classicalFree` @ `CircEGateBridge.lean:548`); **EGate** for `gLaRwAt … gMultiplicationRw`; **BaseCom** for `gModExpRwLoaded` (blocked on EGate by `mzOnly_rejects_mzRecord` @ `:504`).
- **H is erased on all three basis rails** (`GateLang.lean:284`, `:926`, `CircEGateBridge.lean:167`) — this kills Arm B's `cosetPrepFromZero` and Arm C's whole QFT column on those rails.
- Arm C's `gExpWindowPrep` phases a `|0⟩` wire and reads in the wrong basis (findings **C-1, C-2, C-3**). The repo already banners this exact defect on its own object (`RecycledLadderCapstone.lean:62–72`).

---

### Tier 1 — mechanical, high leverage, unblocks whole columns

1. **`toEGate_forRange_fixed`** in `CircEGateBridge` — ≈20 lines, verbatim `Gate → EGate` copy of `CircGateBridge.lean:284–303`. Re-verified absent this session. **Unblocks:** the cross-IR obligation of all four Arm-A fold levels at once, because `toEGate`'s `forRange` arm (`CircEGateBridge.lean:167`) is definitionally `WindowedComposed.seqAll` (`:34`), which is exactly how `multiplyAddAt`/`modExpAt` are built. Converts the four `#guard` welds (`GE2021Paper.lean:470–496`) into kernel-checked ∀-parameter theorems.
2. **`resetSafe_seq_of_stages` + `restoresBorrowed_seq_of_stages`** in `Transfer.lean` §4 (after `:442`) — ≈15 lines; the first is a verified-compiling verbatim copy of `:427`. **Unblocks:** every composite's ancilla column in all three arms. Add `ancillaRestored_seq_of_stages` (4 lines) and `PreservesInvariant.imp` (3 lines, §3a(ii)) while you are there.
3. **`FormalRV/Contract/Instances/BaseComIR.lean`** — ≈15 lines (`noncomputable`!), then immediately run the three-theorem falsification test from §3(b). **Unblocks:** the entire measured/density semantic column, which today has no vocabulary at all.
4. **Leaf lowerings and cost facts that are TRUE AS WRITTEN and survive any Arm-C reorder** — `theorem cphaseC_toBaseCom … := rfl` (1 line); `ToffFree` for both QFT gadgets via `Unlookup/Cost.lean:262/:265/:294/:287` + `CircCostLoops.lean:98/:171`, retiring `GE2021Paper.lean:1069`'s prose; `classicalSlotsOK` on `ge2021FullShorInst` by `decide`.
5. **Arm-A cost, level 2 then level 3** — `gMultiplyAddRw` via `cost_forRange_const` (`CircCostLoops.lean:141`), a line-for-line clone of `gRunwayAdd_cost` (`Runway/Cost.lean:64–78`); then `gMultiplicationRw` by one `cost_seq`. ≈25 lines total; two of §3d's grid points become theorems.
6. **Arm-B Tier 0** — `cuccaroMAJ`/`cuccaroUMA` `toGate` by `rfl`; `cPrepConst`/`cPrepMasked` against `RealModexpLoop2Contig.lean:118/:111` via `toGate_forRange` (`Equiv.lean:145`), which hands you six finished obligation lemmas for free; the two-line `tcount (relocatedAdderCircuit …) = 14·n` corollary nobody has written. ⚠ use Loop2Contig's contiguous `prepConst`, **not** the interleaved homonyms `Equiv.lean:205/:224`.
7. **Arm-C readout** — `decide` the `mzFragment` guard on the instantiated `Circ.mz` loop (`GE2021Paper.lean:1122`) and take `denote_eq_toEGate_of_mzFragment` (`CircEGateBridge.lean:416`). The only piece of that arm with a live cross-IR route today; **parallelisable to a second agent.**

### Tier 2 — needs Tier 1

8. **The ancilla loop rule** (`preservesInvariant_forRange` over `Circ.denote`'s `List.foldl`, `GateLang.lean:938–946`), transplanting `runwayAddK_prefix_preserves_IterReady` (`Preserve.lean:159`). **Requires 2.**
9. **`gRunwayAdd`'s missing `Workspace.lean`** — **requires 8**, then it is assembly: `gRunwayAdd_confined` (`Runway/Layout.lean:65`) for disjointness, `kCleanAt` (`ValueGate.lean:65`) as the invariant, `runwayAddKAt_fixes_above` (`:91`) + `segAddAt_fixes_below` (`:80`) as frames, `libAdder_preservesInvariant` (`Adder/Workspace.lean:42`) as the per-piece step. Converts two lying docstrings (`Runway/Layout.lean:64`, `Config6.lean:104`) into theorems. **Highest value-per-line in Arm A.**
10. **Arm-A wiring for the folds** — `confinedIn_forRange`/`_seq`. **Requires** the **A-1** ctrl fix and a decision on **A-3** (named-hypothesis split vs writing `Circ.wires_substE`). Check **A-7** (`ppLow k = addrBase (k+1)`, verified from source) before committing to a footprint/role design.
11. **`gModExpRwLoaded` cost** via `cost_forRange_sum` + `foldl_toff`. **Requires 5** so the summand is already a theorem. Trap: do **not** reach for `cost_forRange_const` — only the `.toff` projection is constant.
12. **Arm-B blocker: the loop-constructor mismatch.** `relocMajChain` `forRange → forRangeH` (`GidneyPrograms.lean:494`) and `relocUmaChainRev` `forRange → forRangeDown` (`:502`, deleting the `n-1-k` encoding). This is the ONE thing between the gadget and the fully-proved obligation set at `RelocatedTransport.lean:111/:147/:162/:177/:205/:221`; the cells already match (`relocate_carry/_augend/_addend` `:56/:60/:69`). **Read-only: recommend the edit**; additive alternative is generalising `foldl_range_stride2` (`Equiv.lean:79`) off the fixed `q+2k` family. ⚠ First confirm `relocAdder` belongs in a GE2021 map at all (**B-1a**).
13. **Arm-B constant-add pair** — `addConstInto` against `contigSubConstGate` (`RealModexpLoop2Contig.lean:352/:377/:466/:490/:514`), then `ctrlAddConst` against `contigGatedAddBackGate` (`:363/:417/:541/:569`) generalising the hard-wired control. **Requires 12.**
14. **Import the runway orphans** (§5) — `RunwayNoOverflow` + `RunwayFold`/`RunwayMulCorrect`. ~500 lines you must not rewrite. Then generalise `segPadded` from `2^(gSep+1)` to `2^pieceLen`.
15. **Arm-A ancilla for the folds** — port `multiplyAddAt_consumed_fold` + M1/M2/M3 (`ModExpAtFullOutput.lean:154–327`) to the runway layout. **Requires 8, 10 and the A-7 check.**

### Tier 3 — genuine new proof, no template

16. **Arm-B Tier 3** — `accYSwapG` via the generic cascade engine (`WindowedCopySemantics.lean:58/:38`), ~60 lines copy-edit; then `mulAccConst`, then `mulInPlaceConst` following `Equiv.lean:704/:710` and `:756/:760` as the module blueprint.
17. **The QROM's two missing leaves** — ∀-`d` Toffoli count and the footprint. **No template exists.** If you need a result sooner, carry both as named hypotheses and state the fold cost/footprint relative to them; that is honest and unblocks everything above.
18. **Arm-C reorder, then semantics** — reshape `gExpWindowPrep`/`gExpWindowMeasure` to `recStagePaperOrder`'s five steps (`RecycledFaithfulPaperOrder.lean:72`), fix the angle to the gap, **then** build the missing `Circ.toBaseCom` forRange lowering lemma, **then** apply `scCPhase_recFold_coherent` (`RecycledLadderCapstone.lean:229`) + `c_eval_recFold_crz_eq` (`:255`) with MeasFixed from `Deferral.lean:1068/:1128/:1828`, copying `crossWindowFFBit_coherent_under_measFixed` (`:209`) as the template. **Do not prove semantics before the reorder.**
19. **Arm-B `cosetPrepFromZero`, split** — arithmetic core on the Gate rail (it is `basisDefined`), feed to `uc_eval_addConst_cosetState` (`GateAddConstBridge.lean:100`, generic in the gate — the cheapest real win in that arm) and `σ_k_bijOn` (`RunwayPrepCore.lean:181`); handle the H column separately on the UCom/BaseCom rail. **Write the H-erasure caveat into the module docstring before writing the theorem.**

### Do LAST — treat as new work, not transplant

20. **Multiplication-level and modexp-level semantics** (chaining pass-1's output into pass-2's precondition, then the QPE-iterate induction over `m`). Nothing in the repo does this at any level; `SemanticLedger.lean:27` says so. **Do not start here.**
21. **Arm-C weld to `interleavedPerWindowRecycledFF`** (`RecycledEHInterleaved.lean:541`). Everything downstream of the equality is already done and `#verify_clean` (`Deferral.lean:1869`, `Tier4.lean:183`); the five mismatches are the work.

### Which rows unblock which

- **1** → all four Arm-A cross-IR rows; the four `#guard` welds.
- **2** → 8 → 9, 15; every `gMultiplicationRw`/`gModExpRwLoaded` ancilla row; Arm-B `relocAdder` ancilla; Arm-C `gExpWindowMeasure` fold.
- **3** → the Arm-C semantics endpoint, the readout Born marginal, and every `_channel` theorem's Contract phrasing.
- **5** → 11 (the summand must be a theorem first).
- **12** → 13 → the whole Arm-B reloc column; nothing else in Arm B is blocked by it.
- **17** is the only hard prerequisite of a *complete* `rwPredicted` proof; everything else can proceed against it as a named hypothesis.

**Throughout:** run `python scripts/check_layering.py` after every new file (must stay at exactly the 3 baselined `Adder/Layout` edges, exit 0); put `#verify_clean` on every theorem (315 exist in `ProgramAdapters`, 0 in `Contract` by design); never `decide` a composite (`CircSyntax.lean:137–153` measures the wall at 2364 wire touches ≈ 1 GB kernel stack); never `simp only [GExpr.eval]` — use the explicit set at `CircSyntax.lean:377–408`.

---

## 7. ORPHANED-BUT-USEFUL

Computed by walking `import` edges from the build root `FormalRV.lean`. **⚠ the survey passes disagree on the totals** (1548 / 1549 / 1560 / 1561 / 1564 live of 1665–1667; 105–118 orphans). The spread is between passes, not between claims — **recompute the closure before relying on a count.** Every individual module below was reported *not* reachable from `FormalRV.lean`.

### A. The runway VALUE stack — the big one; import, do not re-derive

Orphaned: `FormalRV.Shor.RunwayWindowed.` `RunwayFold` · `RunwayMulCorrect` · `RunwayNoOverflow` · `RunwayShift` · `Capstone` · `GateShift`. **LIVE counterpart:** `RunwayWindowed.RunwayLayout` only — i.e. the circuit **defs** and `wellTyped` are in the build and **every runway value proof is outside it**.

| what you get | file:line | why you want it |
|---|---|---|
| `runwayWindowedMul_residue_of_segPadded` | `RunwayNoOverflow.lean:314` | ★★ the runway fold's residue `= (a·y) % N` |
| `runwayWindowedMul_value_ready_of_segPadded` | `RunwayNoOverflow.lean:294` | the full value theorem with **no free no-overflow hypothesis** |
| `segPadded` / `hno_of_segPadded` / `contiguousDecode_eq_zero` | `RunwayNoOverflow.lean:236 / :248 / :279` | the deterministic, per-state-quantifier-free runway-sizing side condition — the honest form of GE2021's `deviation_padding`, and the right `Pre` for a fold-level `FunctionalCorrect` |
| `RunwayReady` + `runwayWindowStep_preserves_ready` | `RunwayMulCorrect.lean:612 / :628` | a **named `def`** six-part structural invariant, reusable directly as `PreservesInvariant`'s `inv`, proved preserved by every window step with no no-overflow hypothesis |
| `windowIO_frame` / `windowStep_fixes` | `RunwayMulCorrect.lean:297 / :541` | the per-conjunct frame lemmas the invariant is built from |
| `runwayAddKAt_fixes_below` | `RunwayMulCorrect.lean:522 / :531` | the below-block frame `gLaRwAt`'s ancilla column needs |
| `runwayAddKAt_eq_shiftBy` | `RunwayShift.lean` | the shift form of the runway add |

**Cost of re-adding:** one `import` line plus a compile check — nothing forbids it and the modules compiled when written. **Cost of NOT re-adding:** `runwayFold_value_ready` alone is ~500 lines of induction.

**The repo's own precedent for the decision:** `ProgramAdapters/GE2021/Runway/ValueGate.lean:15–19` states that `RunwayShift.runwayAddKAt_eq_shiftBy` "is in a module outside the build's import closure, so this section re-bases the induction directly" — i.e. **re-derive when small (~60 lines), import when large**. `RunwayNoOverflow`/`RunwayMulCorrect` are firmly in the "import" bucket.

**After importing:** generalise `segPadded` from `< 2^(gSep+1)` (one runway bit) to `< 2^pieceLen` — GE2021's actual padding is `runway_sep + deviation_padding = 1060` (`GE2021Paper.lean:842`), not `gSep+1`. A small genuine generalisation, not a transplant.

### B. Gidney-2025 density weld — orphaned AND wrong-paper; prefer the GE2021 twins

| object | file:line | verdict |
|---|---|---|
| `ourCoherentDensityCircuit_channel` | `Audit/Gidney2025/Capstone/Density/MeasuredDensityWeld.lean:207` (+ `gidney2025_measured_factors_of_channel` `:418`) | a `_channel` theorem of the right shape, but **orphaned**, so nothing about it is currently checked by the default build |

**Do not mine it.** The LIVE, `#verify_clean`-gated GE2021 equivalents are `measuredUnaryPipeline_channel` @ `Oracle/Measured/EHMeasuredUnaryPipeline.lean:349` (gate `:386`) and `good_outcome_density_transport` @ `Oracle/OracleWeld/EHBennettOracleWeld.lean:122` (gate `:153`).

### C. `Loop4MzDensityChannel` — orphaned, but carries the exact gate you want

| object | file:line | note |
|---|---|---|
| `measuredEGate_basis_channel` | `Audit/Gidney2025/Modexp/Loop4Coh/Loop4MzDensityChannel.lean:148` | a **`#verify_clean`-gated** (`:318`) restatement of `eGate_toCom_basis`; body is `rw [pureDensity_f_to_vec, pureDensity_f_to_vec]; exact eGate_toCom_basis dim g h_wt f` |
| `pureDensity_f_to_vec` | `:138` | `pureDensity (f_to_vec dim f) = f_to_vec dim f * (…)ᴴ := rfl` — machine-checks the exact defeq a density `Interp` needs |

**Cost of re-adding:** an `import` line that drags in the whole Gidney2025 Loop4 chain. **Cheaper:** copy the 3-line proof into a live file. Its source `Shor/EGateToUnitaryBridge.lean:180` (`eGate_toCom_basis`) **is live** but carries **zero `#verify_clean`**.

### D. Live-but-UNGATED — a gating gap, not a soundness gap

Three places where the survey's "kernel-clean" reads stronger than the evidence: `measUncompute_eq_reread_on_loaded` @ `Shor/MeasuredCoherentUncompute.lean:71` (★ the **only** object in the repo carrying a measured gadget's semantics on a *superposition* — the template for `powerProductRelease`), `eGate_toCom_basis` @ `Shor/EGateToUnitaryBridge.lean:180`, and the whole of `Arithmetic/Adder/RelocatedTransport.lean`. All are sorry-free (the only `sorry` grep hits are the word inside header docstrings at `MeasuredCoherentUncompute.lean:26` and `EGateToUnitaryBridge.lean:34`), but none has been machine-checked for axioms. Run gates before citing any of them as certified.

### E. GHOSTS — cited but deleted or never written; do not plan around them

| cited as | reality |
|---|---|
| `RecMarginalScratch.recCrzFold_id_of_wire0_support`, described as "KERNEL-PROVEN (`#verify_clean`)" in **four** docstrings — `RecycledLadderCapstone.lean:66`, `RecycledTwoRegCapstone.lean:955` and `:1634`, `SemanticLedger.lean:2262` | **the file does not exist.** Glob `**/RecMarginal*.lean` → no files; the string appears only inside those docstrings; it is in neither the live nor the orphan list. The `|0⟩`-degeneracy argument must be **re-proved** if you need it as a Prop. |
| `Circ.expandAt`, recommended by `GateLang.lean:433` as the way to expand recursive gadgets | **does not exist** — re-verified this session. Repo-wide grep returns only that docstring line; the nearest real function is `Circ.pevalAt` @ `GateLang.lean:486`. |
| `toEGate_forRange_fixed` / any EGate loop rule | **does not exist** — re-verified. Only the Gate analogue `toGate_forRange_fixed` @ `CircGateBridge.lean:284`. The single highest-leverage missing lemma (§4 item 1). |
| `Circ.wires_substE` / any `substE` transport lemma | **does not exist** — re-verified. Only the def `Circ.substE` @ `GateLang.lean:373` and the GExpr-level `eval_subst` family @ `CircSyntax.lean:424/:440/:455`. This is the lemma that would retire "layout theorems stay at bare variables" repo-wide. |
| `confinedIn_of_confinedTo` | does not exist (0 hits). Trivial (`fun w hw => h w hw`) but must be written; `confinedTo_of_confinedIn` @ `CircSyntax.lean:546` goes the other way. |
| `PreservesInvariant.imp` (invariant weakening) | does not exist (`Transfer.lean:87` is `mono_pre`, the *precondition*). ~3 lines; required to consume `libAdder_preservesInvariant` at the opaque `ancClean`. |
| `restoresBorrowed_seq_of_stages` / `resetSafe_seq_of_stages` / `ancillaRestored_seq_of_stages` | do not exist — re-verified this session (9 total `*_seq*` hits, all listed in §3a). Undocumented in `Contract/README.md:194` "Known gaps". |
| `RestoresBorrowed.mono_roles`, `ExactCost.mono_pre`, `SpaceBound.mono_pre`, `SameAction.mono_pre`, `SimulatesVia.mono_pre`, `Refines.mono_pre`, `Refines.preservesInvariant`, `SimulatesVia.trans` | all absent; all one-liners. `ExactCost.mono_pre` first — `CircEGateRail.lean:327/:333/:337` already carry three `ExactCost … (fun _ => True) …` certificates with no way to move them to a real call-site `Pre`. |
| `EGate.wires` / `EGate.wireBound` / `EGate.width`, and `namespace EGate` | absent **by design** — `Contract/Instances/EGateIR.lean:256` and `Contract/README.md` record the empty slot rather than inventing a width. Look in **both** `EGateIR.lean` and `ProgramAdapters/CircEGateRail.lean:177–256` before concluding an EGate counter is missing. |
| `SpaceBound` at the Circ level | machinery exists and is **unused**: `CircIR.width` `:122`, `spaceBound_seq` `:696`, `width_seq_le` `:219`, `width_forRange_le` `:354`; zero instances in `ProgramAdapters` (grep → 0). The only instance repo-wide is `AdderContract.lean:173`, at the Gate IR. A new Circ-level space column would be the first. |


---

## 8. Traps — each cost real time, more than once

1. **An unexpanded `.call` contributes ZERO wires and NO cost** (`Circ.wires` catch-all
   `GateLang.lean:723`; `costN? .call ⇒ none` `:1085`). Every fold theorem must be about an
   expanded/instantiated term **paired with a `hasCall = false` obligation**, or it is a true
   statement about the identity circuit. This is the "loop4 is an identity" defect class.
2. **`Cost_add_def` rewrites inside a fold's lambda**, making the fold unmatchable and `omega` see
   unrelated atoms. **Obtain composite sub-costs opaquely** (`obtain ⟨P, hP⟩ : ∃ P, … = some P`)
   before any such `simp`.
3. **Never `simp` an eval you intend to match against a hypothesis.** `simp only [GExpr.eval]`
   sometimes leaves `.var` folded and sometimes unfolds it to a `List.find?`. Use `show` — `.add`,
   `.div`, `.sub`, `.lit` are definitional. Hit in three separate proofs.
4. **Goal environments appear in both normalised and unnormalised form.** Put `eval_lit` (and
   `Nat.zero_add`) FIRST in every simp set — it normalises the environment inside the list.
5. **A `set`-bound variable blocks `subst`.** Extract Nat-subtraction case splits to a standalone
   lemma over a genuine variable.
6. **`#guard` is not a proof, and a build that "succeeds" with a `sorry` is not a pass** — `sorry`
   only warns; the `#verify_clean` gate is the signal. Grep for `sorry` before claiming done.
7. **Never run two `lake build`s at once** (8 GB/worker; this machine has OOM'd twice).
   `LEAN_NUM_THREADS=2`. Iterate with `lake env lean <scratch>`.
8. **Use `Write`/`Edit` for multi-line edits, not shell heredocs** — content with mixed quotes,
   backticks and Unicode loses several attempts to escaping before it loses one to Lean.
9. **`git add` every new file; do not commit.** `FormalRV.lean` is the build root and untracked
   imports have broken CI three times.

---

## 9. Object defects — the program, not the proofs

No amount of proof fixes these; they are decisions.

⚠ **Corrected 2026-07-28.** An adversarial check of this section against the working tree found
items 1 and 3 as originally written to be **stale** and item 2 **overstated in scope**. What follows
is the corrected text; the reachability facts come from `docs/GE2021_PROGRAM.md` §7.2, which is
computed from the AST, not grepped.

1. **The unlookup fixup is Gidney-2025's construction, not GE2021's.** ⚠ It is no longer
   `phaseupPP` — `gLaRunwayAt` stopped calling it, and `GE2021Paper.lean:150` records the
   replacement by `ge2021Unlookup`; `phaseupPP` is **not reachable** from `ge2021FullShor`.
   **The defect survives the rename.** `ge2021Unlookup` (`GidneyPrograms.lean:574`) calls
   `powerProduct` (`:278`), `maskedPhaseFlips` (`:335`) and `powerProductRelease` (`:318`) directly
   — all three are Gidney-2025's power-product phaseup, per that file's own section header at
   `:248-250` ("THE PAPER'S PHASEUP … Gidney 2025 §Phaseup Operation, main.tex:1455-1462"), and
   `GidneyPrograms.lean:389-390` states that GE2021 "contains NO phaseup at all (zero occurrences of
   phaseup / power product / masked phase)". It still allocates `2^(w/2) + 2^(w−w/2)` fresh wires
   where GE2021's own fixup (main.tex:595-598) recycles the measured output register at essentially
   zero net ancillae. **The count now proved is Gidney-2025's, not GE2021's** — and
   `GE2021Paper.lean:938-946` reconciles against the paper's `estimate_costs.py` only via two
   opposite-signed substitutions (`+2` adder excess, `−10` phaseup saving).
2. **`mzDescending` measures in the Z basis** (`GidneyPrograms.lean:548-551`; `Circ.mz` =
   `measure ; cif → X`, `GateLang.lean:209`) while Gidney2019 (1905.07682:200, which GE2021 cites)
   requires the X basis. ~20 call sites repo-wide — but ⚠ **none reachable from `ge2021FullShor`**;
   its four in-`env` callers (`babbushLookupAdd` `:642`, `contigWindowAddStep` `:653`,
   `measModNLookupAddStep` `:995`/`:999`) are all unreachable. Scope: the Gidney-2025 programs and
   the unreachable GE2021 gadgets, not the live program.
3. ~~The fixup is full-width, not split~~ — ⚠ **CLOSED, this item was wrong.** `ge2021Unlookup`
   splits the address at `w/2` (`GidneyPrograms.lean:588-590`), and `GE2021Paper.lean:943-946`
   measures `phaseupToff 10 = 52` against `2·⌊√(2^10−1)⌋ = 62` — i.e. **below** Gidney2019's `2√L`,
   not above. `grayWalkOneHot` is superseded, not pending (`GidneyPrograms.lean:274`).

---

## 10. What this refactor does NOT deliver

State this plainly in any summary. Completing every milestone still leaves **no end-to-end Shor
correctness theorem** for GE2021:

* the semantic column would cover leaves and the QROM, not the composites;
* the exponent/QFT arm's per-gadget semantics is separate work even after the `BaseCom` instance
  exists;
* the paper's own Assumption 1 (`EHNoWrap`) and Assumption 2 remain named hypotheses, as they do in
  the existing circuit-level capstone `ge2021_from_zero_end_to_end`.

The realistic headline on completion: *"the GE2021 modexp arm's Toffoli count and wire footprint
are certified at all parameters against the frozen program, its QROM read and adders are
functionally correct, and the measured stages have a density-channel semantics."* That is a real
result and it is not end-to-end correctness. This repo has a history of headline claims that turned
out vacuous; do not add one.
