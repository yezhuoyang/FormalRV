# M0 — survey, adversarial audit, and assumption ledger for the Gidney-2025 circuit project

Authored 2026-08-02. Companion to `PLAN_G25_CIRCUIT.md` / `HANDOFF_G25_CIRCUIT.md`, **which are
claim sets, not facts**. Where a claim disagreed with the source, the source won and it is recorded
below. Method: 4 read-only survey agents + 4 adversarial audit agents, then every non-cosmetic
finding handed to an independent agent instructed to REFUTE it. 24 findings went to verification;
**11 reproduced, 13 were refuted.** Only the 11 are stated as defects here.

No build was run. Everything cites `file:line`.

---

## 1. THE HEADLINE — the plan's rail decision is right in principle and unavailable in practice

`PLAN §1` says the density rail "is the only semantics in this repo that can express phase
kickback, interference, and mask correctness." That is true of the **type** `c_eval` / `BaseCom`.
It is **false of the column that is built**, and the column proves so itself.

Every G25 **gadget** channel theorem in the `dFrag` column factors through one rule,
`CircMzFragment.dFrag_channel_dSem:1473`, whose conclusion is (verified verbatim at that line)

```lean
∀ f : Nat → Bool, c_eval C (pureOf dim f) = pureOf dim (dSem aenv off c env f)
```

— the computational-basis **diagonal**. (Checked independently: no `c_eval` theorem *declaration*
in `Gidney2025/Direct/` states a conclusion without `pureOf`; the phase-carrying Kraus results in
`Release.lean` listed in §1.1 are stated about channels on an arbitrary ρ, not via this rule.)
And the diagonal provably erases phase:

| fact | where | form |
|---|---|---|
| `dSem (Circ.Rz q k) = dSem Circ.skip` | `DensityParametric.lean:4403` | `rfl` |
| `dSem (Circ.CZ a b) = dSem Circ.skip` | `DensityParametric.lean:4408` | `rfl` |
| top level is **outside** the fragment | `DensityParametric.lean:4382` | `rfl` |
| …because of the **scatter Hadamard band** (the mask) | `DensityParametric.lean:4373` | `rfl` |

`Circ.CZ` is the form the vent actually emits. The file states the consequence at `:4395-4400`:
"⚠ THIS IS NOT A GAP THAT MORE OF THE SAME WORK CLOSES. Closing it means a different target
semantics (one that tracks phase) and a different theorem shape."

**Consequence for the plan.** M5 (vent closure) and M6 (`PreparesMaskedState`) cannot be built on
the `dFrag`/`dSem` column that most shipped density work lives in. They need the full `c_eval`
channel on a non-diagonal input, or the unitary rail. The plan does not distinguish the two, and
19/19 gadgets in `dFrag` plus ∀-layout wire conditions reads like semantic coverage and is not.

The bit-value rails are closed for the same objects, for an independent reason:

* `Circ.denote` is blind to `H` **and** to `Rz` (`GateLang.lean:936-937`, `denote_blind_to_H`
  `Inline.lean:1207`), so it cannot see the vent phases either.
* `hasH` is **not call-transitive**. Nine gadgets that are H-free as bodies acquire an `H` once
  inlined — `gLoop1 gLoop3Step gLoop3 gLoop4Step gLoop4 gUnloop3Step gUnloop3 lookupPP ventPhaseup`
  — machine-checked at `Inline.lean:2735-2742`. That is exactly the set `PLAN M4` targets, and
  `Inline.lean:2701-2719` concludes: "No `denote`-level value theorem may be attempted for those
  nine."
* `Circ.applyNatDefined = false` by `rfl` for all six shipped composites, attributed three ways
  (`DensityStepChannels.lean:795-810`).

### 1.1 What IS available and phase-carrying

Not diagonal-only, and not yet used for vent closure:

| asset | where | why it matters |
|---|---|---|
| `mxChan_kraus` | `Direct/Release.lean:189` | X-basis release as a Kraus channel |
| `mxCorrChan_kraus` | `Direct/Release.lean:306` | **arbitrary** fixup `U`, **arbitrary** ρ |
| `c_eval_trace_preserving` | `BaseComCPTP.lean:96` | channel-ness for free |
| `uc_eval ∘ Gate.toUCom` Born marginal | `CFS/CoherentMaskedMeasure.lean:215` | a real Born marginal on genuine unitary semantics |
| `toBaseComFF` + `lowerReady_soundFF` | `CircBaseComFF.lean:97`, `:463` | the FF lowering is TOTAL on the whole frozen program (`DensityFF.lean:62/69`) |

---

## 2. TABLE A — the 41 gadgets × rail

`g25Ranks`, `Inline.lean:319-342`, `#guard … == 41` at `:365`.

| bucket | count | names |
|---|---|---|
| **value on some rail** | 15–17 | `cxCascade finalCxCascade loadConst prepMaskedP powerProduct mzDescending mxDescending accYSwapG gidneyForwardProp gidneyForward lookupPP gidneyAddNoCarry conditionalAddPNC gidneyAddMeasured addConstMeasured` (+ `gLoop2Step gUnloop2Step`) |
| **partial value (one limb/prefix)** | 5 | `gLoop1 gLoop3 gLoop3Step gLoop4Step gUnloop3Step` |
| **wire-safety only** (`dSafe`/`dFrag`, no value) | 18 | `gidneyFirst gidneyInterior gidneyLast gidneyMeasFirstRev gidneyMeasInteriorRev gidneyMeasLastRev maskedPhaseFlips ventCorrectAt ventPhaseup gidneyCompareRaw gidneyCompare gidneyModAddSub gidneyModAddBack powerProductRelease gLoop2 gLoop4 gUnloop2 gUnloop3` |

**Gadget contracts complete (value + frame + ancilla-clean + phase-clean, density rail): 0 / 41.**
No gadget has all four, and the fourth is unavailable on the built column (§1). `Direct/Contracts.lean`
is not a contract record — see §4.

⚠ **CORRECTION to `HANDOFF §D`.** "Only 14 of 41 are `basisDefined`" is a correct *count*
(`Inline.lean:908`) attached to a wrong *description*. `Circ.basisDefined` (`GateLang.lean:566-571`)
rejects only `.H/.call/.inv/.prim`; **`.measure` falls through to `true` and `.cif` merely recurses.**
At least four of the 14 are built from `Circ.mz` (= `measure ⨾ cif`) — verified at source:
`gidneyMeasFirstRev` is `CX ⨾ CX ⨾ Circ.mz n2` (`GidneyPrograms.lean:120`) and `mzDescending` is
`forRange (Circ.mz …)` (`:679`), plus `gidneyMeasInteriorRev`/`gidneyMeasLastRev`. `applyNat` is
blind to all of them (`applyNat_blind_to_mz` `Inline.lean:935`). The honest guard is
`applyNatDefined` (`GateLang.lean:795`), whose `classicalFree` conjunct is what rejects measurement.

⚠ **Do not substitute a corrected number.** `applyNatDefined` is never evaluated across the 41
bodies anywhere in the repo — `Inline.lean` uses it only as `rfl` for `loadConstBody`/
`prepMaskedPBody` (`:3426`, `:3542`) and as a carried hypothesis `hAND` elsewhere (`:3979`, `:4061`,
`:4217`, …). So the size of the applyNat-honest set is **unmeasured**; all that is established is
that it is strictly smaller than 14. Measuring it is a one-line `#guard`.

---

## 3. TABLE B — the analysis layer vs the four facts the paper PROVES

| # | paper fact | status | where |
|---|---|---|---|
| P1 | `Δ_N(S − (S̃≪t)) ≤ O(A·2^−f)` and the mod-`L` variant | **PROVED, twice** — pure-ℕ core *and* on the actual `Gate.applyNat` read-out, with the paper's own `A·Δ_N(L)` term **derived**, not assumed away | `CFS/TruncatedDeviation.lean:135`, `CFS/Gidney25DeviationBridge.lean:401` |
| P2 | `1 − |⟨ψ₁|ψ̃₁⟩|² ≤ ε/S` | **PARTIAL.** Geometry proved on real ℂ vectors; but the boxed inequality is a pure-ℚ statement with **no state in it**, its constant is `2·(ε/S)`, and every welded N-space instantiation is **proved vacuous in-tree** | `CFS/MaskedAmplitude.lean:95/:129`; vacuity at `CFS/MaskVacuityCertificates.lean:96/:289` |
| P3 | `E(|β_k|²) = (P−w)/(P(P−1))` by binomial counting | **ABSENT.** No expectation over subsets, no `Nat.choose`/`Finset.powersetCard` in any success argument, no `w/P` anywhere | — |
| P4 | `P_deviant ≤ 2√ε` at `S = √ε` | **HALF, and in the wrong direction.** `2√ε ≤ S + ε/S` (AM–GM) is proved; the paper's union bound `P_deviant ≤ S + ε/S` is a **hypothesis field** | `CFS/SuccessMinimization.lean:22`; hypothesis at `CFS/EHWeldedAssumption2.lean:196` |

⚠ `MaskVacuityCertificates.lean:12-15` states that the 7 quotient-form + 4 N-space-form vacuous
theorems are **in the default build today**. Check any ε/S masked-deficit result against `:96`/`:289`
before quoting it. Repaired shapes exist and are proved satisfiable (`:208`, `:218`,
`EHQuotientLegA.lean:60`) and were never propagated to the four call sites.

---

## 4. TABLE C — the 2026-08-02 output, classified

Only the 11 findings that survived independent refutation. 13 further findings were **refuted** —
including every "unsatisfiable hypothesis bundle" allegation: `CascadeCircuitValue.lean`'s `hdisj`
is bounded at all 15 sites, `gLoop1_window_read_hypotheses_are_satisfiable:1766` exhibits layout and
state jointly, and `unbounded_disjointness_is_unsatisfiable:1618` is a correctly-executed
anti-vacuity check. **The 2026-08-02 output is logically sound; its defects are of altitude and
reach, not of truth.**

| # | file:line | shape | verdict |
|---|---|---|---|
| 1 | `CascadeCircuitValue.lean:1567` | prose-above-lean | `cascadeCirc_instantiates_ground` proves only `ground = true`; `ground_denote_eq_applyNat` needs `basisDefined` **and** `classicalFree` too, neither established. The applyNat→denote transport exists **only in the docstring**. | **retarget** (missing lemma, probably true) |
| 2 | `CascadeCircuitValue.lean:1058` | prose-above-lean | `gLoop1_lookupPP_reads_logical_table` — the statement's address is `addrNat` of the **raw input band**; `WindowedArith.window` does not occur in it. And "ends holding" is refuted by the file's own §6: `gLoop1`'s factor 4 `mxDescending` **releases that very band** (`:1709-1724`). | **retarget** |
| 3 | `CascadeCircuitValue.lean:1148` | one-sided-frame | The §6 release guard is written for `gLoop1` only; `gLoop3Step` and `gLoop4Step` have the identical hazard **unguarded** (`Gidney2025Direct.lean:905`, `:978` clear exactly the claimed bands). Theorems true, titles read as step-level claims the enclosing gadget destroys. | **retarget** |
| 4 | `CascadeCircuitValue.lean:1075` | trivial-hypothesis | Every `_reads_logical_table` corollary supplies `lpArr (moebiusBlock w L)`, a **uniform-width** transform. The frozen array `tableAt` recomputes `addrWidthAt` per entry; that fact is discharged at exactly one toy config (`:1663`) and **fails one entry later** (`:1691`). `L` is never instantiated at `logicalAt`. | **retarget** |
| 5 | `CircGround.lean:30` | prose-above-lean | Calls `Circ.denote` "the **density-facing** rail" (1 hit repo-wide) and titles §5d "the rail those 27 need". `denote` sends `H` and `Rz` to the identity; `CircTwoRailBridge.lean:15-18` classifies it as a bit-value rail. Many of the 27 are off `applyNat` **because they contain H** — `denote` is equally blind. | **discard the framing**, keep the lemmas |
| 6 | `CircGround.lean:32` | prose-above-lean | "…licence to state a value theorem on `applyNat ∘ instantiate` and have it mean something about **the frozen program**." The bridge needs `classicalFree` — the frozen program is measurement-bearing by construction. It licenses value theorems only on measurement-free sub-circuits. | **retarget** |
| 7 | `CircGround.lean:1341` | prose-above-lean | `cascade_shape_is_not_ground`'s exhibited model drops **both `Circ.call` factors**, the inner `jOut` loop, the `tOff` offset and the strided target. Those calls are what give the real `lookupPPBody` `hasCall = true`, placing it outside `ground_instantiate`'s own hypothesis. | **retarget** |
| 8 | `CircGround.lean:1351` | negative-control-not-attributable | `applyNat_on_uninstantiated_cascade_is_identity` — the statement has **no `ArrEnv` at all** (`applyNat` takes only a `VarEnv`), and at `a = 2` the four `CX 5 7` cancel, so a *correct* semantics also returns `f`. The equation separates nothing. | **discard** |
| 9 | `Shipped.lean:79` | decide-in-real-theorem | `shipped_correct … := by decide`, plus `:71 :88 :94`. Inherited by every headline in the file. **17 `decide`s in real theorems** across the audited set (Shipped 4, Certified 1, Forall 12) and **14 more in `Inline.lean`** (`:452 :456 :459 :484 :486 :487 :499 :505 :1173 :1234 :1242 :3935 :3939 :4512`). `sorry`: 0. `native_decide`: 0. | **violates `PLAN §4.4`** |
| 10 | `Shipped.lean:146` | prose-above-lean | "A REAL VALUE CLAIM ON THE FROZEN PROGRAM'S ACTUAL KEYSTONE." **No theorem ties `trioP` to `Gidney2025Direct`.** `trioP` is hand-transcribed; there is no `_is_library` `rfl` anchor; `envD`/`directGadgets`/`gLoop4Step` appear nowhere in the file except prose. Program sites pass `base`/`bits`/`modulus` as **variables**; `trioP` pins `base=0, bits=3, p=5`. | **retarget** |
| 11 | `Contracts.lean:44` / `:68` | prose-above-lean + dead code | 52 lines of ★-rated header describing `AddressesInLayout`, which is **not in the file** (it is `Spec.lean:594` / `Layout.lean:124`). The module's entire content is `def Pre (c : LoopOneCfg) : Prop := c.Valid`. **Zero consumers repo-wide.** | **discard** |

**Distinct consumers.** `CascadeCircuitValue.lean` has **zero** external consumers (only
`FormalRV.lean:190`, the import, and one docstring cross-reference). The whole
Keystone/Shipped/Forall/ForallCertificates/Certified set has **zero** external consumers across 21
headline names grepped. The standing `l6-discharged-theorems-have-no-consumers` warning applies.

---

## 5. THE ASSUMPTION LEDGER (M0.4)

Named `Prop`s already exist for A1 and A2. **Do not write new ones — quote these.**

| id | paper | status in repo | object |
|---|---|---|---|
| A1 | `main.tex:346` (numbered Assumption 1) ✔ cite correct | **defined + hypothesized, never asserted** | `CFS/Assumptions.lean:39 SmallPrimeRNSModulusExists`. Weaker than the paper: existence only, the `O(2^f·poly)` **findability is deliberately dropped** (`:9`). Load-bearing for the deviation at `Gidney25AssumptionBridge.lean:173`. |
| A2 | `main.tex:789-790` (numbered Assumption 2) ✔ cite correct | **defined + hypothesized**, in four graded forms | `CFS/EHWeldedAssumption2.lean:190 Gidney25PaperAssumption2EH` (literal paper shape). ⚠ **This repo's A2 assumes MORE than the paper's**: its `transfer` field directly lower-bounds the actual welded good-pair Born probability — the quantity the semantic capstone concludes. Defensible packaging (`:16-19`), but it means `gidney25_welded_EH_semantic_success_under_Assumption2` is "1/8 minus a deviation, **granted the success**". |
| A3 | ⚠ **cite in `PLAN:68` is WRONG** — `main.tex:614` is `\label{eq:beta_k}`. The conjecture is **`main.tex:569`**; the uniform-`R` hypothesis `:628`; the Monte-Carlo evidence `:784` | **absent, and structurally unreachable** | P3 (the randomized analysis A3 would transfer) does not exist, so there is nothing for A3 to transfer. The repo routes around the whole limb via Ekerå/EH good-pair combinatorics (`ekera_lemma7_unconditional`, `EHMultiRunSeparating.lean:688`). |
| A4 | `main.tex:538-545` ✔ cite correct (Coppersmith at `:543`) | **absent, and not needed on this route** | The repo works directly at modulus `2^m` (`QPEPeakLaw.lean:82`) instead of pretending the modulus is `MP`, paying the error as the `4/π²` Dirichlet constant rather than assuming it away. |
| A6 | ⚠ **cite in `PLAN:70` is off** — `main.tex:860` is the *silent-gate-error* failure mode. Correct: **`main.tex:853-854`** | **mostly PROVED — assume less than the paper** | The recovery logic is a theorem: `EHMultiRunSeparating.lean:133 ehMultiRecover_eq_d` and `:688` (≥1/2 of good `s`-tuples separating, **unconditionally** in the regime `m + 2s + 2 ≤ sℓ`). What remains assumed is only the 0.99 numeric rate (`EHExpectedShots.lean:102`). |
| A5 | — | **does not exist** | The paper has exactly two numbered Assumptions (`:346`, `:789`). `PLAN §0.3`'s note that A5 is *not* on the list is correct but the label is unused. |

⚠ The quote in `PLAN §0.2` is verbatim and its reading is exactly right, but its cite is wrong:
the simulator passage is **`main.tex:1294-1295`**, not `:1300`. Add **`:1293`**, which names the guard
M5 is the formal analogue of: `qpu.verify_clean_finish()`.

✔ All four `PLAN §0.4` citations land inside their stated ranges and can be quoted as written.

---

## 6. WHAT THE FROZEN PROGRAM HAS, AND DOES NOT

✔ **`PLAN` claim 1 CONFIRMED — nothing is missing.** `gApproxModexp` (`Gidney2025Direct.lean:1332`)
has the scatter mask (`:1344`), the per-prime six in Python order (`:1315-1329`, `#guard` at
`:1400-1410`), `loop1 × (|P|+1)` (`:1345` + `:1347`), `del_by_equal_to(0)` as `mzDescending`
(`:1350`), and the closing per-window vent phaseup loop (`:1352-1357`). Independently pinned by
`callNames_gApproxModexp` (`Inline.lean:445`, `rfl`).

✘ **There is no top-level object in any metric.** `g25Ranks` is by construction the call-closure of
`gOnePrime`'s six (`Inline.lean:309`); `gApproxModexp` is a bare `Circ`, never a `GadgetEnv` member,
so it can never appear in a `k/41` count. Everything that exists for the top level is
structural/lowering only — `callNames`, `noCall`, `splits`, `not_in_fragment`, `expand_lowersFF`.
**The outer prime loop's cross-iteration behaviour and the final vent discharge have no theorem of
any kind.** Add an explicit top-level row or M6 has no counter that can move. Also note `k/41` and
`k/6` double-count six objects (all six stage names are members of the 41).

⚠ **`Inline.lean:340`'s comment "rank 6 — the six `gOnePrime` stages" lists five names.** `gLoop1` is
real and present at **rank 3** (`:333`), because loop1 is lookups + adds with no modular-reduction
sub-chain. `PLAN` and `Inline` do not disagree; the comment is off by one.

⚠ **Unstated side condition for any ∀-`P` loop2/unloop2 theorem.** The Python passes
`compressed_len = p.bit_length()`, a **per-prime** value (`detailed_example_code.py:47`, `:80`), while
`gOnePrime` passes the scalar `v "cl"` (`Gidney2025Direct.lean:1318`, `:1329`) even though the
modulus in the same call is per-prime. Currently discharged — all six shipped primes are 16-bit
(`Gidney2025Residue.lean:121`) — but a general theorem must carry `∀ p ∈ P, p.bitLength = cl`.

---

## 7. EXPRESSIVENESS — a PRICE, not an OBSTRUCTION

`Circ` (`GateLang.lean:142`) has 18 constructors. Against Gidney's nine `scatter_script` primitives:

* **Directly expressible (5):** `mx_rz` (`H;measure;cif;X`), `del_measure_x`, `ghz_lookup`,
  `qpu.cz(reg,mask)`, and `qpu.z(V[addr])` when `V` is a static `ArrEnv` entry.
* **Expressible only through a re-encoding (3):**
  * `venting_into(V)` needs a **mutable** classical table; `ArrEnv` is `List (String × (Nat → Nat))`
    (`GateLang.lean:34`), immutable, and nothing writes it. **But the vent is discharged by parity,
    and parity is LINEAR in the outcome bits**: `parity(m & T[a]) = ⊕_j m_j · T[a]_j`, so
    `qpu.z(V[addr])` becomes a sequence of `cif(m_j) { static phase table for bit j }`. That
    decomposition already exists — `MeasuredLookupUncompute.lean:296 measWordUncompute_qrom`.
  * `push/pop_uncompute_info` is a **compile-time LIFO discipline** over a fixed unrolled program,
    already discharged by hand into static `GExpr` offset arithmetic
    (`Gidney2025Direct.lean:1126-1135`) — with correctness argued **only in prose**. The gap is that
    the push↔pop pairing is *unproven*, not that it is inexpressible.
  * `del_by_equal_to(0)` — `Circ` has no alloc/dealloc/assert constructor (grep over
    `GateLang.lean`: no matches). The measure-and-reset half is `Circ.mz`; the assert becomes a
    proof obligation and the dealloc a fixed-`dim` band convention.

None of these is an obstruction. Each is a stated price, and §1's phase blindness — not
expressiveness — is the real constraint.

---

## 8. RECOMMENDED RE-SCOPING

1. **M2.4 is already done.** The plan says the clearing-fold lemma was "left unbuilt". False:
   `mzDescBody_channel_clears` (`CircMeasuredRailBridge.lean:248`), `mxDescBody_channel_clears`
   (`:557`), `mxDescendingG_channel_clears` (`:664`, ∀ caller expressions, bounded `hband`), each
   re-anchored onto the frozen bodies at `Release.lean:976/:991/:1019/:1048`. What is *not* proved
   is any of them on a general ρ — that is flagged as numerically-checked-only at
   `Release.lean:156-169`.
2. **M5 must target `mxCorrChan_kraus`-shaped statements on a general ρ**, not `dFrag`/`dSem`.
   Budget a new theorem shape, per `DensityParametric.lean:4395-4400`.
3. **Drop `denote` as the auxiliary rail for the stage gadgets.** It is closed for all nine of them
   by `Inline.lean:2735-2742` — an existing theorem-backed measurement, not a guess.
4. **Define the M6 interface `Prop` now**, and add a top-level row to the metrics, or nothing ever
   moves off `none`.
5. **Fix the three wrong citations** (A3 → `:569`; A6 → `:853-854`; the simulator quote →
   `:1294-1295`, adding `:1293`).
6. **Classify the 17 + 14 `decide` sites** rather than restating the rule; several (e.g.
   `Certified.lean:127`, a closed numeric evaluation) would take `rfl`.

---

## 8b. ⚠★★★★★ A DEFECT IN THE PAPER — `eq:max-infidelity` is FALSE AS BOXED

`.recycle_design/validate_g25_analysis_claims.py`, exact enumeration, not sampling.

`main.tex:504` boxes

```
    1 - |<psi_1 | psi_1~>|^2  <=  eps / S
```

**This is false.** 16 of 16 parameter points violate it, ratio → 2 as the deviation shrinks. Worst
observed: `N=1000, S=0.1, eps=0.001` ⇒ window `W=100`, offset `d=1`, actual infidelity
**0.019900** against the claimed bound **0.010000**.

The error is one line of the paper's own derivation (`main.tex:497-500`). Its two ingredients are
right: the conditioned ranges are offset by `d ≤ N·eps`, and the window is `W = ceil(S·N) ≥ S·N`,
so `x := d/W ≤ eps/S`. The overlap is then `(W-d)/W = 1-x`. But the paper *squares* it and keeps
the same bound:

```
    1 - (1-x)^2  =  2x - x^2   >  x     for every 0 < x < 1
```

**The correct bound is `2·eps/S`.** (The paper's number is exactly right for the UNSQUARED deficit
`1 - |<.|.>| = x` — so this reads as a squared/unsquared slip, not a modelling error.)

### Propagation

`P_deviant ≤ S + eps/S` (`main.tex:802`) becomes `S + 2·eps/S`; the optimum moves from `S = √eps`
to `S = √(2·eps)`; and the boxed `P_deviant ≤ 2√eps` (`main.tex:814`) becomes **`2√(2·eps)`** —
optimistic by exactly `√2 ≈ 1.4142`.

### Impact on the paper's own cost table — real but negligible

`E(shots) = (s+1)/(1 − P_deviant)/0.99` (`main.tex:1124`), and `P_deviant` is a tabulated column of
`assets/gen/logical-cost-table.tex`:

| n | tabulated `P_deviant` | corrected | `E(shots)` | corrected | Δ |
|---|---|---|---|---|---|
| 1024 | 2.87 % | 4.06 % | 9.360 | 9.476 | **+1.24 %** |
| 2048 | 1.25 % | 1.77 % | 9.206 | 9.255 | +0.53 % |
| 8192 | 0.40 % | 0.57 % | 9.127 | 9.143 | +0.17 % |

Worst case across the whole table: **+1.24 % shots**. `P_deviant` is far below 1 everywhere, so a
`√2` inflation barely moves `1/(1−P_deviant)`. **The paper's headline Toffoli and qubit counts are
unaffected.** The inequality is wrong; the engineering conclusion survives.

⚠ **Caveat on the impact figure, stated because I could not close it.** The `√2` is the correct
scaling of the *bound*. But I could **not reproduce the table's `P_deviant` column** from the
paper's own formulas: at `n=2048` (`ℓ=21, f=33, m=1280`), `L ≥ N^m` forces `|P|·ℓ ≥ m·n`, so
`A = |P|·ℓ ≈ 2.6e6` and `2√(A·2^−f) ≈ 3.5 %`, against the tabulated **1.25 %**. So the table is
computed by something tighter than `2√ε` — presumably the cost script on the Zenodo upload, which
is not in this repo. The table above therefore scales the paper's *own* values by `√2`; it is
indicative, not derived. Whether the tighter model inherits the same squaring slip is **unresolved
and worth checking against the Zenodo script** before anyone quotes a corrected shot count.

### ✔ The repo is already right, and should stop apologising for it

`CFS/MaskedAmplitude.lean:129 masked_infidelity_sq_le` proves exactly `≤ 2·(eps/S)`, and its
docstring (`:123-128`) treats the factor 2 as a *deficiency versus the paper*. It is not — **it is
the correct constant and the paper's is wrong.** Retarget that docstring, and never "repair" the
Lean to match the paper's `eps/S`, which is unprovable.

### The other three of the four

* **P3** (`E(|β_k|²) = (P−w)/(P(P−1))`) — **CORRECT as stated.** Verified by exact enumeration over
  every `C(P,w)` subset for `P ≤ 8`; max deviation `6.7e-16`; normalisation `Σ_k E|β_k|² = 1` holds
  at every `(P,w)`. It is also the one fact with **no Lean counterpart anywhere** (§3).
* **P4** — the AM–GM half `2√eps ≤ S + eps/S` and its attainment are correct. The union bound
  `P_deviant ≤ S + eps/S` itself is **asserted, never proved** — in the repo it is the hypothesis
  field `hpd_paper` (`CFS/EHWeldedAssumption2.lean:196`).
* **P1** — correct as written, because the paper writes `O(·)`. But the implied constant is **2**,
  not 1: measured worst ratio `1.498`, and `Δ_N ≤ 2·A·2^−f` holds. The 2 comes from `N` not being a
  power of two (`N ∈ [2^{n−1}, 2^n)` ⇒ `2^t/N ∈ (2^{−f}, 2·2^{−f}]`). The repo pins it correctly in
  un-normalized form at `CFS/TruncatedDeviation.lean:135`. A formalization must carry the 2.

---

## 8c. GAP REGISTER — everything the paper leaves unproved, unstated, or unquantified

The scope rule permits circuit-independent hypotheses **provided they are named**. This is that
list. Ordered by how much a formalization has to do about each.

| # | gap | where | status |
|---|---|---|---|
| G1 | `eq:max-infidelity` is **false as boxed**; correct constant `2ε/S` | `main.tex:504` | **DEFECT** — §8b. Repo already proves the right one. |
| G2 | `P_deviant ≤ S + ε/S` is a union bound the paper **asserts and never proves** | `main.tex:802` | **unproved**. In the repo it is the hypothesis field `hpd_paper` (`EHWeldedAssumption2.lean:196`). Only the AM–GM half is a theorem. |
| G3 | **A3** — that the randomized-`R` analysis applies to the deterministic `R` of an actual factoring | `main.tex:569` (⚠ not `:614`) | the paper **calls it a conjecture**; Monte-Carlo evidence only (`:784`). Must be a named hypothesis. |
| G4 | **A4** — mod-`2^m` approximates mod-`MP` | `main.tex:542-544` | cited to Coppersmith; the paper gives only `≈ sinc²(…)` (`:551`), **an approximation sign, not a bound**. Unquantified. |
| G5 | **A1** — findability of the prime set in `O(2^f·poly)` | `main.tex:346` | numbered Assumption 1. The repo's `SmallPrimeRNSModulusExists` deliberately drops findability and keeps only existence (`Assumptions.lean:9`) — i.e. the repo assumes *less*, but also proves less. |
| G6 | **A2** — masking costs `1/(1−S)` shots | `main.tex:789` | numbered Assumption 2. ⚠ this repo's A2 assumes **more than the paper's**: `transfer` directly lower-bounds the actual welded good-pair Born probability. |
| G7 | the implied constant in `O(A·2^−f)` is **2**, not 1 | `main.tex:324` | not an error (`O(·)`), but a formalization must pin it. Measured worst ratio `1.498`. |
| G8 | the frequency-measurement rounding failure bound `n·π/2^g` | `main.tex:1615` | **asserted, not derived.** It equates a summed *angle* error with a *probability*. The natural bound is quadratic in the angle, so the claim is conservative and probably true — but there is no derivation, and `main.tex:1666` then drops the term from the cost model entirely. M7 is genuinely new content. |
| G9 | the mask width is a **power of two** in the code, but `⌈SN⌉` in the analysis | code `:27` `scatter_range=1 << conf.mask_bits` vs `main.tex:455` | so `S` is **quantized** to `2^mask_bits/(N≫t)`; the optimum `S=√(2ε)` is reachable only within `√2`, costing ≤ 6 % in `P_deviant`. The infidelity argument itself is width-agnostic, so this is a constraint to state, not an error. |
| G10 | five `ExecutionConfig` well-formedness conditions the Python never checks | — | `2^mask_bits ≤ trunc`; `max S_i < (p−1)·2^(len_dlog−ℓ)` (loop2's input bound); `max S_i < 2^len_dlog`; `∀p∈P, len p = ℓ`; `∀p,k, M_k mod p ≠ 0`. All five are checked and reported by `validate_g25_vent_phase.py`. Violating any of the first three leaves the circuit **reversible and clean but computing the wrong value**. |
| G11 | `compressed_len` is **per-prime** in the Python, **scalar** in the Lean | code `:47`, `:80` vs `Gidney2025Direct.lean:1318`, `:1329` | currently discharged (all six shipped primes are 16-bit) but any ∀-`P` loop2/unloop2 theorem must carry `∀ p ∈ P, p.bitLength = cl`. |
| G12 | the push/pop uncompute pairing is discharged **by hand into static offset arithmetic, argued only in prose** | `Gidney2025Direct.lean:1126-1135` | the LIFO discipline is expressible; what is missing is a theorem that the transcription's offsets realize it. |
| G13 | the paper's own verifier **cannot see interference or masking** | `main.tex:1295` | ✔ **now covered numerically** — see §9. This was the largest suspected gap and it closed clean. |

---

## 8d. M2 STARTED — the phase-carrying rail now exists

`FormalRV/Shor/ProgramAdapters/SignedBasisAction.lean`, in the build root.
`lake build FormalRV.Shor.ProgramAdapters.SignedBasisAction` → **1998 jobs, exit 0**. 14 theorems,
all `#verify_clean`, no `sorry` / `decide` / `native_decide`.

```
SignedBasisAction u σ π   ↔   ∀ f, uc_eval u * |f⟩ = (-1)^(σ f) • |π f⟩
```

`π` is what `dSem` already records; `σ` is what `dSem` discards. Leaves reused, not re-derived:
`f_to_vec_X_uc_eval`, `f_to_vec_CNOT_proved`, `f_to_vec_CCX_proved` (sign-free) and
`f_to_vec_Z_uc_eval` (`PhaseGateEntries.lean:193`) — the sign leaf. `signed_seq` composes them with
`σ_seq f = σ₁ f ⊕ σ₂ (π₁ f)`, which is literally the vent's accumulation rule.

**The headline is a negative theorem, and it is general.** `pureOf_is_blind_to_the_sign`:

```
SignedBasisAction u σ π  →  c_eval (Com.embedU u) (pureOf dim f) = pureOf dim (π f)
```

For **every** signed action, the `pureOf` channel sees only `π`. So any theorem whose conclusion has
the shape `c_eval C (pureOf dim f) = pureOf dim g` is *structurally* incapable of constraining a
vent phase — §1's warning is now a theorem, not prose. The two attributable controls sit either
side of it: `sign_is_invisible_to_pureOf` (the diagonal cannot separate `Z` from `skip`) and
`sign_is_visible_on_a_superposition` (the same `Z` maps a two-branch sum to the difference).

### The measured half — `SignedRelease.lean`, also green

`lake build FormalRV.Shor.ProgramAdapters.SignedRelease` → **2000 jobs, exit 0**; 8 theorems, all
`#verify_clean`.

```
release_branch_basis :  proj q dim b * (uc_eval (H q) * |f⟩)
                          = ((-1)^(b ∧ f q) · √2/2) • |f[q := b]⟩
```

On outcome `b`, Gidney's X-basis measure-and-reset forces the wire to `b` — the reset half `dSem`
already records — **and** multiplies the branch by `(-1)^(b ∧ f q)`, the kickback `dSem` discards.
`release_branch_superposition` transports it across a superposition by pure linearity, with no
hypothesis; `release_sign_is_a_relative_phase` exhibits the sign between two *distinct* images.

⚠ **Two honesty notes, both paid for during this increment.**
1. A first version of §2 took the two branches to be `f[q:=0]` and `f[q:=1]` and claimed the release
   "maps their sum to their difference". That is **false** — such an input is a `|+⟩` eigenstate,
   the two images coincide, and the `b = true` amplitude is exactly **zero**. Kept as
   `release_on_a_plus_eigenstate`, correctly named, as a sanity check on §1.
2. `release_then_correction_is_phase_clean` is mathematically **trivial** (`a = c → xor c a = false`).
   Its entire value is that it *names* the remaining obligation as a hypothesis rather than
   assuming it. **All the content is in that hypothesis**, and it is not proved.

### The obligation this isolates — stated so it cannot be smuggled

```
hvent :  τ (x[q := b])  =  (b ∧ x q)
```

*The vent table equals the kickback of the release that wrote it.* In the paper that is
`venting_into(V)` recording `V[a] ^= parity(m & T[a])` and `qpu.z(V[Q_addr])` discharging it. It is
**table arithmetic about `Gidney2025Direct`, and it must be proved** — it is not one of the paper's
assumptions, so it may not become one of ours. `omitting_the_vent_is_not_phase_clean` shows the
hypothesis carries weight; `release_vent_obligation_is_satisfiable` shows it is not unsatisfiable.

A second obligation, deliberately not needed by anything above but required at every release site:
**the released wire must be a function of the rest of the machine** ("the wraparound qubit really is
the borrow"). It is what makes `f ↦ f[q := b]` injective on the support, hence what rules out two
branches colliding. `validate_g25_vent_phase.py` checks its exact consequence — every measurement
outcome distribution uniform to machine precision, which holds iff that property does — but
numerics are evidence, not proof.

### M6 — the interface, PROVED as a composition (`SignedMaskedState.lean`)

`lake build … SignedMaskedState` → **2001 jobs, exit 0**; 6 theorems, all `#verify_clean`.

```
PreparesMaskedState u enc E W M V c  :=  uc_eval u * maskedInit = maskedFinal
```

`maskedInit` is the paper's `|ψ₀⟩` (`main.tex:466-473`), `maskedFinal` its `|ψ̃₁⟩` (`:478-484`).

**`preparesMaskedState_of_phaseClean`** derives the interface from a signed action that is
value-correct (`hval`) and phase-clean (`hclean`) on the support. Both remain **hypotheses of the
lemma** — they are proof obligations about the frozen program, and neither may become an assumption.

**`maskedFinal_by_outcome`** regroups it into the paper's `|ψ₂⟩` (`:532-538`): for every measured
value `v`, the surviving exponents are *exactly*

```
R(v) = { e < E | ∃ s < W, (s + V e) mod M = v }
```

and every survivor carries the **same coefficient** `c`. That "same coefficient" is the whole point,
and it rests on two theorems rather than on any assumption:

* **no interference** — `output_fibre_inj`: `s ↦ (s + V e) mod M` is injective on `[0,W)` when
  `W ≤ M`, so no two mask values collide into one output and no amplitudes add. This is where the
  paper's mask-fits condition earns its keep. `output_fibre_not_inj_without_hWM` shows it is
  load-bearing by exhibiting a collision at `M = 2, W = 3`.
* **no relative phase** — inherited from `hclean` through `signed_superposition_of_phaseClean`.

Together these are precisely the two properties `main.tex:1295` says the author's own simulator
cannot check: *"isn't sufficient to verify interference effects, or to verify that information
wasn't incorrectly revealed (e.g. it can't verify that masking was done correctly)"*.

### ⚠ WHAT IS AND IS NOT CLOSED

**Closed** — the circuit-side *chain*, from a signed action to `|ψ₂⟩`, phase and interference
included, with every step machine-checked and no new assumption.

**NOT closed, and not to be reported as closed:**
1. **Instantiation.** No `Circ`/`toBaseComFF` → `SignedBasisAction` bridge exists, so none of this
   yet applies to `Gidney2025Direct`. The three modules never mention `Circ`.
2. **`hval`** — the value obligation. This is what the 41 gadget contracts add up to. `0/41`.
3. **`hclean`** — the phase obligation, i.e. the vent equation of §8d, per release site.
4. **The released wire is a function of the rest** — needed for injectivity at each release site.
5. **The analysis half is blocked on P3**, which does not exist anywhere in the repo (§3). Since P3
   is something the paper *proves*, it may not be assumed, so a circuit→factoring capstone is not
   honestly available today. The repo's route substitutes Ekerå–Håstad good-pair combinatorics,
   which is a different analysis from Gidney's.

---

## 9. M1 — the vent numerics spike REPORTED SEPARATELY, AND IT PASSED

`.recycle_design/validate_g25_vent_phase.py`. Exact state vector, whole superposition, three
configurations. **The deferred phase corrections DO all cancel** — `0.00e+00` turns of relative
phase — together with value, exact measurement-outcome uniformity, and the `|ψ₂⟩` masking property.
See that file's docstring for the two transcription hazards it found and the proven no-op it
identified. M5 is therefore a proof problem, not a defect hunt.
