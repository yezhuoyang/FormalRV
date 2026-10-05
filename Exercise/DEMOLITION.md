# DEMOLITION MANIFEST — legacy rails and legacy constructs

**Status: PROPOSAL. Nothing has been deleted or edited. This document is the only file written.**
Produced read-only on `refactor/vanilla-shor-program-layer` @ `b3f662864f49fcd8e161faf247986333f98dcbd7`,
2026-08-14. Every number below was measured on this tree, not inherited from the briefs — where a
brief's figure was wrong, the correction is marked ⚠**CORRECTION**.

---

## 0. ⚠ THE COST, IN ONE PLACE — read this before the plan

> **Executing this manifest in full destroys 270 proved theorems and 334 `#verify_clean` gates
> (the whole `Audit/GidneyEkera2021/Recycled/` semi-classical column, 8,676 lines), and ~250
> `#guard`s that constitute the ONLY gate-for-gate differential test of the shipped `Circ` programs
> against the published GE2021 / Gidney-2025 listings.**
>
> **NO paper claim stops being proved.** The Recycled column has ZERO capstone theorems (grep for
> `^theorem .*(end_to_end|capstone|succeeds|factors)` over all 34 modules returns nothing), is
> unreachable from all four GE2021 headlines, and its central observable is *proved wrong* in its
> own defect register. The four verified headline theorems — `ge2021_from_zero_end_to_end`,
> `ehMul_from_zero_measured_density_success_BennettRev`,
> `ge2021_measuredUnaryPCSC_fused_factors_at_paper_count`,
> `ge2021_realCircuit_multiRun_separating_end_to_end_phys` — do not import one line of it.
>
> **The one thing genuinely at risk is paper-FAITHFULNESS evidence, not correctness proof.**
> Deleting the weld harness removes the check that our `ge2021Gadgets` emit the same gate sequence
> as the paper. Standing rule `never-prove-a-paper-unfaithful-program` says that check is the point
> of the exercise. Group D3 is therefore proposed as **DEFERRED** — see §1.D3.

**Verdict: mostly SAFE, with one real and one deferred cost.** Detail in §7.

---

## 1. THE DELETE LIST

Each group is independently deletable and independently buildable. Groups are ordered so no group
is deleted while anything still imports it (§4 gives the interleaved order with SALVAGE).

### D1 — `Circ.runOn?`  ·  1 declaration · 2 lines · **zero blast radius**

| item | at |
|---|---|
| `Circ.runOn?` | `FormalRV/Shor/Program/GateLang.lean:989-990` |
| its allowlist line | `FormalRV/QParam/SEMANTICS_ALLOWLIST.txt` (`…GateLang::Circ.runOn?`) |

**REASON.** A `Circ → Option (List Bool)` semantics with **zero consumers repo-wide**.
`grep -rn "runOn?" FormalRV/ FormalRV/QParamSpec/` returns exactly one line: its own definition.
**EVIDENCE — DEAD.** Nothing names it. No theorem, no `#guard`, no docstring.
**BLAST RADIUS.** Nothing stops being proved. The checker requires the allowlist line to go with it
(the ratchet FAILS on a stale entry), which is the whole cost.

⚠ **DO NOT extend this to its neighbours.** `Circ.runOn` (:973) and `Circ.runOnC` (:981) look like
the same thing and are not:

> ⚠**CORRECTION to the RAILS CENSUS.** It lists `runOnC` among the eight "genuinely DEAD,
> `#guard`-only" rails. That is **false**. `runOnC` is the subject of
> `runOnC_eq_denote` (`FormalRV/Shor/ProgramAdapters/Semantics/Core/CircRunAtDenote.lean:416`,
> `#verify_clean`-gated at :482) — it is **proved equal to `Circ.denote`**, i.e. it is a derived
> *view*, not a rival semantics. It is also what every frozen-program `#guard` is written in
> (`CircBaseComFF.lean:868-880`, `:1012-1013`). Deleting it kills a proved theorem. **KEEP.**

### D2 — `FormalRV/Descent/CoherentPPM.lean`  ·  1 file · 35 defs · 41 `#guard`s · 730 lines

| item | at |
|---|---|
| the whole module | `FormalRV/Descent/CoherentPPM.lean` |
| its one import edge | `FormalRV.lean:1357` |
| 5 allowlist lines | `lower`, `lowerPooled`, `oldRoute`, `newRoute`, `Circ.toPPMSymN` |

**REASON.** A **second `Circ → PPM` compiler** for the coherent fragment, standing beside the
existing `Descent.Parametric::Circ.toPPMSym` / `Descent.PPMCompile::Circ.toPPM?` family. It is a
pure leaf: **imported only by the build root**, by nothing else in 2,310 modules.
**EVIDENCE — DEAD (as a rail).** `grep -c "^theorem\|^lemma"` = **0**. It contains no proof at all;
its entire output is 41 `#guard`s. Nothing can depend on it.
**BLAST RADIUS.** No theorem. **But four real findings live only here** — see §3 S1–S4. This group
is BLOCKED on salvage.

### D3 — the weld harness  ·  3 whole files + 4 excisions · ~40 defs · ~250 `#guard`s · ~3,677 lines

⚠ **STATUS: DEFERRED — do not execute without an explicit owner decision.** See the blast radius.

⚠**CORRECTION to the RAILS CENSUS.** It treats "the whole weld family `flatC`/`ours`/`oursG`/`oursP`"
as deletable files. Measured: `GE2021Paper.lean` has **20 importers**, `Gidney2025Paper.lean` has 5,
`Gidney2025Direct.lean` has 14 (three of them under `FormalRV/Audit/`). Those files are **the
PROGRAM**, not the harness. The deletable unit is a set of **declarations and file suffixes**, not
files.

| # | item | at | note |
|---|---|---|---|
| D3a | `FormalRV/Shor/Program/ProgramFuzz.lean` (whole, 305 ln, 12 defs, 19 guards, **0 theorems**) + `FormalRV.lean:1328` | — | **zero importers** |
| D3b | `FormalRV/Shor/Program/GidneyChain.lean` (whole, 76 ln) + `FormalRV.lean:153` | — | **zero importers**; exists only to pull the weld chain into the default build |
| D3c | `wireSupport` + its 5 `#guard`s | `…/GE2021/IdealQFT/SpecContentTest.lean:299-320` | the file's **34 theorems survive** |
| D3d | `flatShor` (:305), `flatL1` (:386) + dependent guards | `…/Gidney2025/Program/DenoteErasureAudit.lean` | the file's ~20 theorems survive |
| D3e | `instG`, `oursG`, `rep`, `cmp`, §2→EOF (lines **588-2078**, 112 guards) | `FormalRV/Shor/Program/GE2021Paper.lean` | ⚠ lines **1-587** are `ge2021Gadgets` / `env` / 68 program defs — **MUST STAY** |
| D3f | `instP`, `oursP`, §weld→EOF (lines **349-1189**, 50 guards) | `FormalRV/Shor/Program/Gidney2025Paper.lean` | same split |
| D3g | `FormalRV/Shor/Program/GidneyWeld.lean` (whole, 904 ln, 20 defs, 61 guards, **0 theorems**) | — | only after D3a-D3f; then zero importers |
| D3h | 4 allowlist lines: `flatC`, `ours`, `oursG`, `oursP` | — | |

**REASON.** `flatC` is a `partial def` `Circ → List Instr` flat-listing interpreter — a genuine
fifth semantics. It is structurally **incapable of supporting a proof**: being `partial`, its
environment value is `DefKind.opaque` and the body exists only as `flatC._unsafe_rec`
(documented at `…/Semantics/Gate/CircGateBridge.lean:19-26`). Confirmed by grep: 90 `flatC` word
occurrences, **not one inside a `theorem` or `lemma`**.
**EVIDENCE — `#guard`-only, verified.** `GidneyWeld.lean`, `GE2021Paper.lean`,
`Gidney2025Paper.lean`, `ProgramFuzz.lean` all have `theorem` count **0**.

⚠ **BLAST RADIUS — THE REAL ONE.** These ~250 `#guard`s are the **only gate-for-gate differential
test of our `Circ` programs against the published paper listings.** They are evidence, not proof —
but standing rule `never-prove-a-paper-unfaithful-program` makes them the check that stops the whole
audit being an audit of the wrong circuit. Concretely lost: the GE2021 adder/lookup/unlookup/runway
welds (112), the Gidney-2025 loop1-4 welds (50), `ProgramFuzz`'s randomised differential run (19),
and `SpecContentTest`'s wire-support **refutation** (`#guard … .inter … = []`, the proof that
Cuccaro pieces share no carry wire).
★ **BONUS if executed:** D3g also removes a live **layering violation** — `Shor/Program/GidneyWeld.lean`
imports 11 modules from `FormalRV/Audit/Gidney2025/…` (the R8 question flagged at `FormalRV.lean:152`).

**RECOMMENDATION.** Do not delete. Either (a) keep the harness until the `FormalRV/QParamSpec/Core` surface can
re-emit the listings, or (b) delete `flatC` and rebuild the listing check on `Circ.toBaseCom` +
`comUnitary` so it lands on the canonical path. (b) is the merge-the-good-part move.

### D4 — `FormalRV/Audit/GidneyEkera2021/Recycled/`  ·  **30 of 34 files** · 69 defs · **270 theorems** · 8,676 lines

| item | at |
|---|---|
| the 30 files listed below | `FormalRV/Audit/GidneyEkera2021/Recycled/Interleaved/` |
| 30 of the 32 import lines | `FormalRV/Audit/GidneyEkera2021.lean:200-306` |

**REASON.** A **second rail** for GE2021 — the semi-classical / "Route B" recycled program —
standing beside the coherent-QFT line that is the actual attack on the paper's resource undercount.
Three independent signals:

1. **UNREACHABLE.** The import closure from all four GE2021 headlines reaches 93 of 95
   `GidneyEkera2021` audit modules and **not one** of these. The only importer outside the subtree
   is the column aggregator `FormalRV/Audit/GidneyEkera2021.lean`, which has **0 theorems** of its own.
2. **OWNER DIRECTIVE**, 2026-08-12 (`only-the-coherent-qft-circuit-may-exist`): the semi-classical
   recycled GE2021 program and its whole proof path are to go.
3. **ITS CENTRAL OBSERVABLE IS PROVED WRONG** — `RecycledBandDefect.lean` is a defect register
   showing `RecycledEHInterleavedTier4.recycledGoodMassOf` marginalises over WORK wires and never
   reads the exponent records.

**EVIDENCE — DEAD RAIL.** Zero capstones: `grep '^theorem .*(end_to_end|capstone|succeeds|factors)'`
over all 34 modules → **0 hits**. The column never closed.

⚠**CORRECTION to the AUDIT CENSUS — the 11 / 23 split is not executable.** The census says "only 11
of 34 files name the semi-classical program objects; the other 23 are program-AGNOSTIC fibre/ladder
algebra and are SALVAGE." The *naming* claim is roughly right (8 files name the objects directly).
The *executable* claim is wrong. Measured intra-subtree import graph: **30 of the 34 files
transitively import `RecycledEHInterleaved`** — the program definition. Deleting the 8-11 named
files leaves 19-23 files that **do not build**.

**Exactly four files are independent roots** (zero intra-Recycled imports, or rooted outside the
program): `ApproxPrepTransfer` (6 thm, 150 ln), `ApproxPrepGoodSet` (8, 225),
`LadderFibreMarginal` (3, 146), `RecycledFibreDirect` (3, 169) — **20 theorems, 690 lines. KEEP.**

The 30 to delete, as a topological order (leaves first; the last line is the program itself):

```
RecycledRefAdvance · RecordBandTopBand · BridgeFreeAudit · LadderFibreControlMass
WindowResetRepair · RecordBandSeparation · MatchedProgramSetting · PhiTwinMarginalPort
RecycledFoldEquality · RecycledDiagonalRefGuard · RecordBandObligationCollapse
LadderSemiClassicalFibre · SmallMatchedSetting · RecycledDiagonalFoldInv
SemiClassicalFibreMarginal · RecordFibreClosure · DimensionMatchedWitness
RecycledDiagonalFold · RecycledFlatBridge · WindowErrorBound · RecycledHperReduction
BandDefectAtWitness · RecordBandReduction · RecycledFibrePhysicsOnly
RecycledDirectSuccess · RecycledEHInterleavedTier4 · WindowResetDefect
RecycledEHInterleavedDeferral · RecycledBandDefect · RecycledEHInterleaved
```

**BLAST RADIUS.** 270 theorems and 334 `#verify_clean` gates stop existing. **No paper claim stops
being proved** (see §0). The largest single loss is `RecycledEHInterleavedDeferral` (68 theorems,
2,103 lines) — deferral algebra for the interleaved ladder. If any of that algebra is wanted, it is
a MIGRATE job (§2 M5), not a file move: it imports the program.

---

## 2. THE MIGRATE LIST — live-audit content on legacy constructs

⚠**CORRECTION, repo-wide, to LANGUAGE.md §5 and both censuses.** The headline "`embed` 2199
mentions / 269 files" **conflates `Com.embed`/`Com.embedU` — the `BaseCom` constructors ON the
canonical rail — with `Circ.embed`.** Measured on this tree: 4,907 total `embed` tokens under
`FormalRV/`, of which **2,697 are `embedU`**. Actual **`Circ.embed` construction sites = 232**;
`.embed` match arms in traversal functions = 142; files touched = **94, not 269**. The `Circ.embed`
migration is roughly **1/10 the size the design document states.**

| # | construct | real scope | waits on | status of that theorem |
|---|---|---|---|---|
| **M1** | `Circ.embed` → wire map | 232 constructions, 142 arms, 94 files | `pushEmbed_toBaseCom` | **does not exist**; the migration *function* does |
| **M2** | `forRangeH` → `for` | 634 mentions, 106 files | `toBaseCom_forRangeH_c_equiv_forRange` | **does not exist**, but is ~1 lemma (see below) |
| **M3** | `forRangeDown` → `for i < n: b[n-1-i]` | 730 mentions, 121 files | index-reversal + `CostExpr.sumDown` collapse | **does not exist**; two theorems, not one |
| **M4** | `Circ.prim` → defined oracle | 29 mentions, 37 files | nothing — lowering already refuses it | free; smallest of the four |
| **M5** | Recycled fibre algebra (optional) | ≤ 23 files | de-programming, per-lemma | not started; only if the algebra is wanted |
| **M6** | `denoteU` / `denoteProbU` / `denoteFactorU` / `denoteShorProgram` | 4 rails, 13/6/1/3 files | `denoteU_eq_circUnitary` | **does not exist** |

### M1 — `embed`: the pass already exists; one theorem is missing

`Circ.pushEmbed : GExpr → Circ → Circ` (`FormalRV/Descent/PushEmbed.lean:116`) **is** the
`embed` → wire-map pass, with post-condition `pushEmbed_embedFree` (:457), capture guard
`Circ.pushSafe` (:147) and opacity guard `Circ.embedOpaqueFree` (:178). Two of its three semantic
bridges are already proved: `pushEmbed_toGate?` (:536), `pushEmbed_applyNat` (:825).

**The missing one is the canonical-path one:**

```lean
theorem pushEmbed_toBaseCom {dim : Nat} (aenv : ArrEnv) :
    ∀ (c : Circ) (off : GExpr) (env : VarEnv) (base : Nat),
      Circ.pushSafe off c = true →
      (c.pushEmbed off).toBaseCom aenv dim env base
        = c.toBaseCom aenv dim env (base + off.eval env aenv)
```

At `base = 0` this **is** the migration statement: the embed-free program lowers to the same
`BaseCom` **term**, so every downstream `c_eval` / `uc_eval` / `comUnitary` theorem transports by
`rw`. Difficulty: 17-arm structural induction, exact twin of `pushEmbed_toGate?`, ~200 lines.

The **resource half is free and unconditional** (`costN?` / `costSymN` never evaluate a wire
expression, so no `pushSafe` is needed): `costSymN_pushEmbed`, `costN?_pushEmbed`, ~25 lines each,
neither exists today.

⚠ **THE MANIFEST MUST NOT PROMISE A `runAt` / `denote` VERSION — IT IS FALSE.** The classical-slot
convention splits the rails, and this is already pinned as theorems in
`FormalRV/Shor/ProgramAdapters/SignedSlotConvention.lean` (`runAt_cif_slot_is_not_shifted` :53,
`toBaseCom_cif_address_is_shifted` :68, `the_two_rails_name_the_same_conditional_differently` :89).
Under `embed o`, `runAt` and `denote` do **not** shift the classical slot; `toBaseCom` and
`pushEmbed` do. Witness: `Circ.embed 5 (Circ.cif 2 (Circ.X 0))` with slot 2 pre-set from outside —
under `runAt` the `cif` fires, after `pushEmbed 5` it reads slot 7 and does not. So
`pushEmbed_toBaseCom` is TRUE and `pushEmbed_runAt` is FALSE, not merely differently numbered.

### M2 — `forRangeH`: **★ far cheaper than stated. One lemma, one rail.**

⚠**CORRECTION.** The brief says the only equivalence support is `circLayerDepth_forRangeH_eq`
(`FormalRV/QParam/ExE_Loops.lean:1174`), depth-only, and calls that "the migration's real cost".
Measured against the actual definitions, **four of the five rails are already `rfl`:**

| rail | `forRange` arm | `forRangeH` arm | equal? |
|---|---|---|---|
| `Circ.runAt` | `GateLang.lean:959-961` | `:962-964` | **byte-identical bodies ⇒ `rfl`** |
| `Circ.denote` | `GateLang.lean:1016-1018` | `:1019-1021` | **byte-identical bodies ⇒ `rfl`** |
| `Circ.costN?` | `GateLang.lean:1197` | *same arm* — `\| .forRange … \| .forRangeH … =>` | **`rfl`** |
| `Circ.costSymN` | `CostSym.lean:131` → `CostExpr.sum v lo hi` | `:132` → **the same `CostExpr.sum v lo hi`** | **`rfl`** |
| `Circ.toBaseCom` | `GateLangLower.lean:147-153`, **`foldl`** from `some Com.cskip` | `:155-161`, **`foldr`** | ⚠ **THE ONLY DIFFERENCE** |

So the entire migration cost of `forRangeH` is **one lemma on one rail**, and it is not a term
equality (the two `BaseCom` terms differ in `Com.useq` association) but a `c_equiv`:

```lean
theorem toBaseCom_forRangeH_c_equiv_forRange {dim} (aenv) (v : String) (lo hi : GExpr)
    (b : Circ) (env : VarEnv) (off : Nat) :
    ∀ x y, (Circ.forRangeH v lo hi b).toBaseCom aenv dim env off = some x →
           (Circ.forRange  v lo hi b).toBaseCom aenv dim env off = some y →
           c_equiv x y
```

**And its ingredient already exists:** `c_useq_assoc` at `FormalRV/Core/DensitySem.lean:70`
(`c_equiv (useq (useq c₁ c₂) c₃) (useq c₁ (useq c₂ c₃))`), with the reverse direction at :77.
The proof is an induction turning a right-nested fold into a left-nested one by iterated
re-association. **Difficulty: EASY-MODERATE, ~80 lines.** LANGUAGE.md §2's claim that `forRangeH`
"differed only in `seq` nesting" is exactly right, and the machinery to discharge that is in the tree.

### M3 — `forRangeDown`: **two theorems, not one — the brief names only the first**

The index-reversal side is standard. The part nobody has costed is the **resource** side:
`Circ.costSymN` gives `forRangeDown` its **own `CostExpr` constructor**, `CostExpr.sumDown v hi`
(`FormalRV/Shor/Program/CostSym.lean:70`, used at :133). Deriving `forRangeDown` therefore also
requires a collapse lemma on the cost algebra:

```lean
CostExpr.sumDown v hi body  =  CostExpr.sum v (.lit 0) hi (body[v := hi - 1 - v])
```

i.e. a **substitution lemma inside `CostExpr`**, plus `CostExpr.eval` preservation. That is a second,
independent obligation on the RESOURCE half of the canonical path, and `costSymN_sound`
(`CostSym.lean:~250`) must be re-proved through it. **This is the most expensive of the four
constructs, not `embed`.**

### M4 — `prim`: nearly free

29 mentions / 37 files, and the canonical lowering already **refuses** `prim`
(`toBaseCom` returns `none`; `basisDefined` refuses it; `Circ.toPPMSymN`/`toPPMSym` return `none`).
It has no semantics on any rail to preserve — `call_and_prim_are_identity_on_both_rails`
(`CircRunAtDenote.lean:448`) proves both bit-value rails send it to the identity. Migration is:
define the oracle, delete the `prim` node. **★ Side benefit:** `Circ.pushEmbed` declines `prim`
(obstruction 2, `PushEmbed.lean:1018`) — `shorProgram` fails `embedOpaqueFree` and
`shorProgramExpanded` passes. **Doing M4 first removes a side condition from M1.**

### M6 — the vanilla-Shor probability rails

`denoteU` is flagged **RETIRABLE** in the allowlist itself: it "existed because there was NO
`Com → BaseUCom` extractor. ⇒ THAT GAP IS NOW CLOSED (`FormalRV/QParam/Unitary.lean`)". But
`DenoteU.lean` carries **24 theorems**, and `denoteProbU` is the subject of `vanillaManifest_holds`
(`VanillaManifest.lean:147`) and `vanillaManifest_witness` (:157). **This is MIGRATE, not DELETE.**
Restate `denoteU` as `circUnitary?`-composed, prove `denoteU_eq_circUnitary`, transport the 24
theorems, then remove 4 allowlist lines.
✅ Confirmed safe to touch: **zero files under `FormalRV/Audit/` mention any of these four rails.**

---

## 3. THE SALVAGE LIST — re-home BEFORE deleting D2

All four live only in `FormalRV/Descent/CoherentPPM.lean`. Each is a `#guard` cluster with a
discriminating negative control; the control is what makes it evidence rather than decoration, so
**move the controls with the guards or do not move them at all.**

### S1 — ★★★★★ the `crzCost` UNDER-COUNT · a live defect ON the canonical resource path

**At:** `CoherentPPM.lean:680-729` (§8).
**The defect:** `crzCost` (`FormalRV/Shor/Program/GateLang.lean:1159-1160`) is
`rzCost (k+1) + rzCost (k+1) + {cliff := 2}`, citing `CRz(θ) = Rz(θ/2)·CX·Rz(−θ/2)·CX`. That
identity realises controlled-`Rz`; `Circ.cphase = ctrl a (Rz b k)` is controlled-**PHASE**
`diag(1,1,1,e^{−iπ/2^k})`. They differ by an `Rz` on the **control**, so the true count is **THREE**
rotations at index `k+1`, not two.
**Why it matters:** `crzCost` is consumed by `Circ.costN?` (`GateLang.lean:1182`) and by both
`CostSym` arms (`CostSym.lean:85`, `:323`) — the **RESOURCE half of the one canonical proof path**.
Theorems already inherit the number: `crzCost_of_two_le` (`…/IdealQFT/Cost.lean:79`,
`#verify_clean`-gated at :112), `crzCost_rot_eq_two_rzCost` (:92), `costN?_cphase` (:104). The error
is **one-directional — an UNDER-count — in a repo whose deliverable is a Toffoli/T count.**
**★ Independently corroborated in a file nobody is deleting:** `FormalRV/QPE/ControlCompileAdequacy.lean`
header FINDING (:27-50), plus `oneQCountU_framework_controlled_Rz = 3` (:118) vs
`cnotCountU_… = 2` (:125). **So the FINDING survives D2. Only the numeric pins die.**
**RE-HOME TO:** `FormalRV/Shor/ProgramAdapters/GE2021/IdealQFT/Cost.lean`, beside `costN?_cphase`
(:104) — the two single-rung `#guard`s at `CoherentPPM.lean:718-721` (`cost?` says 2 T for one `CS`;
the PPM lowering says 3, which is `CS`'s known T-count) **plus** the `CZ` control at :726-729
(k = 0 AGREES in both models — this is what proves the models do not simply disagree everywhere).
Name it as a deficit theorem so the resource column carries its own error bar.
**OR** repair `crzCost` at `GateLang.lean:1159` (3 rotations at `k+1` + 2 Cliffords) — owner decision;
`ControlCompileAdequacy.lean` deliberately did not silently fix it.

### S2 — ★★★★ the `Rz` ANGLE-CONVENTION PIN

**At:** `CoherentPPM.lean:489-506` (`rzTarget`, `rotDiag`, `close`; guards at :502, :506).
**What it pins:** `Circ.Rz q k` really is rotation depth `k+1` with `neg := true`, checked against
`Float` at six depths — **with the adjacent-depth negative control that depth `k` and depth `k+2`
are BOTH wrong** (:506).
**Why:** a factor-2 error in a rotation angle is invisible to every type, every structural check and
every gate count in this repo. This is the only numerical pin of `Circ.Rz`'s asymmetric convention
`diag(1, e^{−iπ/2^k})`. The same convention collision is what produced S1 one level up.
**RE-HOME TO:** `FormalRV/QParam/Unitary.lean` beside `circUnitary?` (:295), or beside the `Rz` arm of
the canonical lowering, `FormalRV/Shor/Program/GateLangLower.lean:62-76`.
⚠ **Keep the adjacent-depth control** — without it the guard is not attributable and would pass for
any compiler emitting a fixed offset.

### S3 — ★★★★ `poolTake` / `allocPool` — the BOUNDED-FOOTPRINT ancilla allocator

**At:** `CoherentPPM.lean:385` (`poolTake`), `:391` (`allocPool`), `:425` (`lowerPooled`);
`stmtTop` :649, `wireTop` :659; guards at :663, :666, :670, :673, :676.
**Why:** **nothing on the canonical path bounds WIDTH.** `Circ.costN?` counts gates; `Circ.wireBound`
reports whatever the program happens to name. This is the only object in the tree that turns an
ever-rising ancilla counter into a **declared constant device footprint**. It ships with exactly the
controls that stop a footprint claim from being satisfied by emitting less work: same statement
count (:670), same `countMagicT` (:673), `poolTake` never leaves its window at every cursor × block
size (:676). `stmtTop` covers **every branch of every `PPMStmt` constructor**, so a wire hidden in an
else-axis cannot escape the bound — that is the reusable piece.
**RE-HOME TO:** `FormalRV/Descent/LowerRotN.lean` as the footprint statement of the PPM lowering;
put `wireTop` next to `Circ.wireBound` in `GateLang.lean` as its PPM-side counterpart.

### S4 — ★★★★ `Census` / `rotCensus` / `census` — T-count and UNPRICED deep magic as separate columns

**At:** `CoherentPPM.lean:442` (`structure Census`), `:465`, `:473`; depth-4 escape guard :601-604.
**Why:** `countMagicT` is a **proved** under-count of total magic consumption —
`exactShorPPM_magic_is_not_all_T` (`FormalRV/Descent/ExactShorPPM.lean:1232`, `#verify_clean` :1362).
The canonical `Cost` record has **no field** for the depth-≥4 states `lowerRotN`'s cascade consumes
without a `useT`, so a T-count read off the canonical path silently omits them. `Census`
(`tCount` / `deepRots` / `deepMagic` / `maxDepth`) is the only structure that makes the omission a
**visible column**, and its :601 guard is the resource-side statement of
`ExactSynthesisImpossible.QFTinv_not_exactly_cliffordT`.
**RE-HOME TO:** add a `deepMagic` field to the canonical `Cost` record (`GateLang.lean`) so
`Circ.costN?` cannot report a magic budget that omits it; or, if `Cost` is frozen, host `Census` in
`FormalRV/Descent/LowerRotN.lean` beside `deepMagicDepths` (:227) and require it wherever a T-count
is quoted.

### S5 — the two-compiler commuting square (`oldRoute == newRoute`, `CoherentPPM.lean:556-562`)

Four `#guard`s asserting the shipped reversible compiler `Circ.toPPM?` and the new coherent route
agree on `shorArith` at four parameter points, one of them >10,000 instructions (:562, the
anti-vacuity control). **This is the only differential test between two `Circ → PPM` compilers.**
If D2 executes, either re-home it against `Circ.toPPMSym` in `FormalRV/Descent/Parametric.lean`, or
accept that the coherent route is unwitnessed.

---

## 4. THE ORDER — the build is never red between steps

Each numbered step leaves a buildable tree. **Salvage strictly precedes the deletion it unblocks.**

| # | step | why it is safe here |
|---|---|---|
| **0** | `LEAN_NUM_THREADS=2 lake build FormalRV Exercise` — establish a green baseline | ⚠ see §6: the tree is **currently not green** |
| **1** | **S1** — crzCost deficit theorem + 4 guards → `…/IdealQFT/Cost.lean` | additive only |
| **2** | **S2** — Rz convention pin + negative control → `FormalRV/QParam/Unitary.lean` | additive only |
| **3** | **S3** — `poolTake`/`allocPool`/`stmtTop`/`wireTop` + 5 guards → `Descent/LowerRotN.lean` | additive only |
| **4** | **S4** — `Census` + depth-4 guard → `Descent/LowerRotN.lean` (or `Cost` field) | additive only |
| **5** | **S5** — re-home or consciously drop the two-compiler square | additive only |
| **6** | **D1** — `Circ.runOn?` + 1 allowlist line | zero consumers, verified by grep |
| **7** | **D2** — delete `CoherentPPM.lean`, drop `FormalRV.lean:1357`, 5 allowlist lines | only importer is the root; salvage done in 1-5 |
| **8** | run `python scripts/checks/check_semantics_rails.py` | must report 33 rails, 33 allowlisted, EXIT 0 |
| **9** | **D4** — delete the 30 Recycled files **and** their 30 import lines in `FormalRV/Audit/GidneyEkera2021.lean` in **one commit** | atomic; nothing outside the subtree imports them; the aggregator has 0 theorems |
| **10** | rebuild `FormalRV`; confirm the 4 GE2021 headlines still `#print axioms` clean | they never imported D4 |
| **11** | **M4** (`prim`) — smallest, and it removes a side condition from M1 | |
| **12** | **M2** (`forRangeH`) — prove `toBaseCom_forRangeH_c_equiv_forRange` via `c_useq_assoc`; 4 rails already `rfl` | |
| **13** | **M1** (`embed`) — prove `pushEmbed_toBaseCom` + the two free resource lemmas, then move the 232 sites | |
| **14** | **M3** (`forRangeDown`) — index reversal **and** the `CostExpr.sumDown` collapse; re-prove `costSymN_sound` | |
| **15** | **M6** (`denoteU`) — restate on `circUnitary?`, transport 24 theorems, 4 allowlist lines | |
| **—** | **D3** — ⚠ **DEFERRED. Owner decision required.** If taken: D3a → D3b → D3c → D3d → D3e → D3f → D3g → D3h, in that order (each removes the last importer of the next) | |

⚠ **Two ordering traps.**
* Step 9 must be **one commit**, not 30. Deleting a file without its import line makes
  `FormalRV/Audit/GidneyEkera2021.lean` fail immediately.
* Step 7 must not precede steps 1-5. If `CoherentPPM.lean` goes first, S1-S5 become prose in a
  deleted file and the `crzCost` under-count reverts to an unpinned note.

---

## 5. THE COUNT

| group | files deleted | declarations deleted | theorems lost | `#guard`s lost | lines |
|---|---:|---:|---:|---:|---:|
| D1 `runOn?` | 0 | 1 | **0** | 0 | 2 |
| D2 `CoherentPPM.lean` | 1 | 35 | **0** | 41 | 730 |
| D4 `Recycled/` (30 of 34) | 30 | 69 + 270 thm | **270** | 0 | 8,676 |
| **EXECUTABLE TOTAL** | **31** | **375** | **270** | **41** | **9,408** |
| D3 weld harness *(deferred)* | 3 + 4 excisions | ~40 | **0** | ~250 | ~3,677 |
| **IF D3 ALSO TAKEN** | **34** | **~415** | **270** | **~291** | **~13,085** |

Also removed: **10 lines** from `FormalRV/QParam/SEMANTICS_ALLOWLIST.txt` (6 executable + 4 with D3),
taking the rails count **39 → 33** (→ 29 with D3). The allowlist ratchet is one-directional and
**FAILS on a stale entry**, so each deletion forces its line — that is the enforcement mechanism.

**MIGRATE, by scope** (files, measured — not the brief's figures):

| construct | mentions | files |
|---|---:|---:|
| `forRangeDown` | 730 | 121 |
| `forRangeH` | 634 | 106 |
| `Circ.embed` (constructions) | **232** ⚠ *not 2,199* | **94** ⚠ *not 269* |
| `Circ.embed` (match arms) | 142 | — |
| `Circ.prim` | 29 | 37 |

Against a tree of **2,310 `.lean` files / 772,584 lines** (398 files under `FormalRV/Audit/`), the
executable demolition is **1.3% of files and 1.2% of lines.** New theorems required by the
migration: **6** (M1 ×3, M2 ×1, M3 ×2), plus M6 ×1.

---

## 6. ⚠ TWO CAVEATS THE MANIFEST MUST CARRY

1. **THE REFINED CORE IS UNGUARDED BY THE RATCHET.** `scripts/checks/check_semantics_rails.py` sets
   `SCAN_DIRS = ["FormalRV"]` (line 65). It **never scans `FormalRV/QParamSpec/`**, even though `Exercise` is in
   `defaultTargets` (`lakefile.toml`). A new semantics introduced under `FormalRV/QParamSpec/Core/` is invisible
   to the one-semantics guard. **Fix before the migration lands, not after.**
   ✅ Verified today, EXIT 0: *"2285 module(s), 509 in the `Circ` import closure; 39 semantic rail(s)
   detected, 39 allowlisted."* Zero stale, zero new.
   ✅ And the good news holds: **`FormalRV/QParamSpec/Core` introduces ZERO new rails.**
   `elabCore : List (String × GExpr) → SCirc → Except ElabErr (Circ × List (String × GExpr))`
   (`FormalRV/QParamSpec/Core/Elab.lean:401`) lands in the existing `Circ`, exactly as LANGUAGE.md §5 promised.

2. **THE TREE IS NOT GREEN AT THIS HEAD — VERIFIED, not inherited.** I did not build (three other
   workflows are building), but I checked the build artifacts, and two `.olean` files that should
   exist do not:
   * `.lake/build/lib/lean/FormalRV/Shor/ProgramAdapters/Semantics/BaseCom/CircBaseComCongr.olean` — **MISSING**
   * `.lake/build/lib/lean/FormalRV/Shor/Program/Gidney2025Direct.olean` — **MISSING**

   `FormalRV/QParamSpec/Norm.lean:52-56` records the cause: `CircBaseComCongr.lean` has `unsolved goals` at
   `:144:66` and `:421:66`, git-clean, **attributed to this very HEAD `b3f66286`**. Only two source
   files are newer than the 2026-08-13 23:01 olean set — `FormalRV/Shor/Program/GateLang.lean` and
   `…/Semantics/BaseCom/CircBaseComBridge.lean` — i.e. the in-flight `Circ` refactor on this branch.

   **Consequence for this plan:** step 0's green baseline **does not exist yet**, and any "green"
   reading of the `toBaseCom` column is currently invalid. Fix `CircBaseComCongr` first, or the
   never-red-between-steps guarantee in §4 has no starting point. It also means
   `ge2021_idealQFT_succeeds` and `gidney25_succeeds` are **not re-verifiable today** — their axiom
   status must be treated as UNVERIFIED, not clean.

---

## 7. HONEST HEADLINE

**Mostly SAFE, but not free, and the safety is unevenly distributed.**

* **D1 + D2 (32 declarations, 732 lines) are pure dead scaffolding.** Both have **zero theorems**
  between them. `runOn?` has zero consumers in 2,310 modules; `CoherentPPM.lean` is imported only by
  the build root. Nothing stops being proved. **But D2 is not free**: four real findings — including
  a live one-directional **under-count on the canonical resource path** (`crzCost`) — exist only as
  `#guard`s in that file. Delete it before salvaging and a defect on the deliverable's own critical
  number reverts to prose in a deleted file.

* **D4 (270 theorems, 8,676 lines) genuinely costs proved results — and costs no proved CLAIM.**
  This is the real number and it should not be softened: 270 theorems and 334 `#verify_clean` gates
  stop existing. But the column has **zero capstones**, is **unreachable from all four GE2021
  headlines**, its central observable is **proved wrong in its own defect register**, and the owner
  directive of 2026-08-12 already condemned it. It is 270 theorems of a rail that proves nothing at
  the top. **The census's proposed 11-delete / 23-salvage split does not execute** — 30 of 34 files
  transitively import the program. Only 4 files (20 theorems) can be kept as-is.

* **D3 (~250 `#guard`s) is the one I would NOT take today**, and it is the group most likely to be
  mistaken for scaffolding. `flatC` is a genuine fifth semantics and it is `partial`, hence opaque to
  the kernel, hence provably incapable of supporting a theorem — a textbook demolition candidate on
  the letter of the rule. But those `#guard`s are the **only gate-for-gate check that our programs
  are the paper's programs**, and `never-prove-a-paper-unfaithful-program` makes that check the thing
  the audit rests on. Delete it and the correctness proofs survive intact — of a circuit nothing any
  longer ties to GE2021 or Gidney-2025. Rebuild the listing check on `toBaseCom` + `comUnitary`
  first, then delete.

* **The migration is cheaper than the design document says, in two specific places, and more
  expensive in one.** `Circ.embed` is **232 sites across 94 files, not 2,199 across 269** — the
  headline conflated it with the canonical `Com.embedU`. `forRangeH` is **four-fifths already `rfl`**
  and needs **one** `c_equiv` lemma whose ingredient (`c_useq_assoc`) is already in
  `Core/DensitySem.lean:70`. `forRangeDown` is the expensive one nobody costed: it needs a
  substitution lemma inside `CostExpr` because `costSymN` gave it a dedicated `sumDown` constructor.

* **Last caveat, and it is load-bearing:** none of this can start until the tree builds. Two oleans
  are missing at this HEAD and `FormalRV/QParamSpec/Norm.lean` names the failure and blames this commit.

---

## 8. REVERSIBILITY

Everything is under git. **Restore point:**

```
branch : refactor/vanilla-shor-program-layer
HEAD   : b3f662864f49fcd8e161faf247986333f98dcbd7
        "refactor(gidney2025): restructure the G25 adapter column and the Circ semantic rails"
date   : 2026-08-14
```

⚠ The working tree at that HEAD has **377 modified/added paths** (`git status --porcelain | wc -l`).
Three other workflows are writing under `FormalRV/QParamSpec/` concurrently. **Before step 1, tag the exact
tree, do not rely on the commit alone:**

```
git stash list                 # confirm nothing pending
git tag pre-demolition-2026-08-14 b3f66286
git checkout -b demolition/legacy-rails
```

Recovering any single deleted file thereafter is
`git checkout pre-demolition-2026-08-14 -- <path>`. Recovering the whole D4 subtree is
`git checkout pre-demolition-2026-08-14 -- FormalRV/Audit/GidneyEkera2021/Recycled/`
plus restoring the 30 import lines in `FormalRV/Audit/GidneyEkera2021.lean`.

**Nothing in this document has been executed.** No file was deleted, edited, or committed.
