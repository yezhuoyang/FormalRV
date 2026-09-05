# CHAIN THE `outcomes` COLUMN — AND MAKE A BROKEN SPEC BREAK THE PROOF

**Read this file, then `MEMORY.md`'s standing rules. Do not quote a number you have not run.**
**Everything below was measured on 2026-09-04 by a 12-agent census. Where it says UNVERIFIED, it is.**

```
PYTHONIOENCODING=utf-8 python scripts/check_chain_rules_enforced.py   # 20/20 gated, exit 0
./compiler/_build/default/bin/main.exe progc --check                  # 22 byte-identical, 0 differ
```

---

# §0. THE GOAL, AND THE ONE SENTENCE THAT DESCRIBES THE TREE

**GOAL.** On top of the Hoare rules, chain the specs so that **if every gadget spec holds then the
top `outcomes` row holds** — and **conversely, breaking any gadget spec must break the proof**. No
duplicate proof paths. Fix the `.prog`/specification bugs found below.

**THE STATE, IN ONE SENTENCE:**

> **No claim about any lane in this repository is currently backed by a compile, and every green
> anyone quotes predates the 2026-09-04 20:26 `QParamMeaning` semantics change.**

| file | src mtime | olean mtime |
|---|---|---|
| `FormalRV/QParamSpec/QParamMeaning.lean` | 09-04 **20:26** | 09-04 20:27 |
| `Audit/Vanilla/ChainOutcomes.lean` | 09-04 19:43 | **09-03 19:45** |
| `Audit/Vanilla/ChainGate.lean` | 09-03 01:30 | **09-03 19:45** |
| `Audit/GidneyEkera2021/Semantic/OutcomesChain.lean` | 09-04 18:51 | 09-04 18:53 |
| `Audit/CainXu2026/Semantic/OutcomesChain.lean` | 09-04 21:19 | **NO OLEAN** |
| `Audit/Gidney2025/Semantic/OutcomesChain.lean` | 09-04 19:50 | **NO OLEAN** |
| `QParamSpec/Basis/CosetPrepBasis.lean` | 09-01 15:52 | **NO OLEAN** |

⚠ The vanilla chain gate's green is from **09-03 19:45** — a day before the source it gates was
edited, and a day before the semantics it depends on were redefined. **Recompile before believing
anything, including this document.**

⚠ `HEAD` is `ab44c79e`, dated **2026-08-30**. `git status --porcelain` reports **2363 paths**.
Five days of tree reorganisation are uncommitted. **COMMIT A WIP BASELINE BEFORE YOUR FIRST EDIT.**

---

# §1. ★★★★★★★★ THE FRAMING ERROR — THE CLOSED LANE AND THE BRIDGED LANES ARE DISJOINT

`vanillaShor_outcomes_via_chain_at_blockCtx` (`Audit/Vanilla/ChainOutcomes.lean:454`) is the only
top row that is closed. **It has exactly one consumer in the tree, and that consumer is the gate
that inspects it** (`ChainGate.lean:72`). Nothing downstream reads it.

Meanwhile the headline factoring theorems exist for the **other three** lanes and not for vanilla:

* `Audit/ShorSucceedsWithBoundedProbability.lean:90 / :103 / :116` — gidney2025 / ge2021 / cainxu2026
* `Audit/SpecSatImpliesShorFactors.lean:65 / :101 / :131` — take `specSat gTopReq` / `geTopReq` / `cxTopReq`

`shShorReq` appears in neither file's conclusions.

> **The lane with a chain has no consequence; the lanes with consequences have no chain.**

⭐ **DECIDE THIS EXPLICITLY BEFORE YOU START.** The cheaper and more load-bearing move may be the
*opposite* of what looks obvious: weld vanilla's already-closed row through
`AllShorVersionsBornBound.lean:135` into a `vanillaShor_succeeds_with_probability` theorem. That
turns the closed chain into the **first end-to-end gadget-specs ⇒ factoring statement in the
repository**. Doing the paper lanes first produces three more chains that feed nothing.

---

# §2. ⚠⚠⚠⚠ THE HARDEST PROBLEM — `#chain_gate` CANNOT SEE AN UNUSED ROW

This is not the build breakage. This is the thing that makes the goal's converse clause unmeetable
with today's devices.

`Audit/Vanilla/CHAIN_METHOD.md:10-13` defines chained as *"editing any gadget's `spec { … }` text
changes a parsed block in the theorem's dependency closure."* The closure is computed at
`Verifier/DepGate.lean:44`:

```lean
let cs := ci.type.getUsedConstants ++ (ci.value?.map (·.getUsedConstants)).getD #[]
```

**THE TYPE IS IN THE CLOSURE.** A gadget row carried as a hypothesis binder
`(hrow_X : specTriple cxCosetPrepReq …)` puts `cxCosetPrepReq` into the closure **whether or not
the proof ever uses `hrow_X`**.

**CainXu is the live demonstration, and its own header admits it** (`CainXu2026/Semantic/OutcomesChain.lean:90-95`):
`#deps_of` reports `✓ cites` for all six blocks while **five of the six rows are provably dead**.

⇒ **A lane can satisfy CHAIN_METHOD's stated criterion and pass `#chain_gate` while five sixths of
its chaining is fiction.** Vanilla escapes only because its top theorem declares no row
hypotheses — an accident of how it was written, not something the gate checked.

The only detector in play is Lean's `unusedVariables` **warning**: not an error
(`warningAsError` appears nowhere in this project), already switched off in five files
(`Arithmetic/UnaryLookup/UnaryLookupGrayCode.lean:418`, `Audit/GidneyEkera2021/Semantic/UnlookPhaseup.lean:800`,
`Examples/Lookup/SegCohCtxCongr.lean:33`, `QParamSpec/QParamCtxCongr.lean:47`,
`Shor/WindowedComposedAt.lean:196`), and invisible in a batch build. Renaming `_hrow_iqft`
silences it permanently and looks like tidying.

## §2.1 THE THREE DEVICES YOU MUST BUILD **BEFORE** WRITING ANY CHAIN THEOREM

**Device 1 — `#chain_gate_value` (does not exist).** Add it beside `#chain_gate` in
`Verifier/DepGate.lean`, seeding `depClosure` from `ci.value?` **only**, not unioning
`ci.type.getUsedConstants` at the root. A parsed block reaching the root only through a
hypothesis's *type* then shows as **uncited** and the CainXu shape fails loudly. Self-test it the
way `DepGate.lean:110-118` already self-tests, and pin with `#chain_gate_rejects`.

**Device 2 — per-hypothesis usage, mechanically.** The `lean-lsp` MCP server exposes
`lean_minimal_hypotheses` (which explicit hypotheses are actually needed). **It is not in the repo
and you will not find it on your own.** Run it on `cainxu2026_outcomes_via_chain` and on
`vanillaShor_outcomes_via_chain` before trusting either. Backstop: `set_option
linter.unusedVariables true` at the top of every chain file; treat a hit as failure; **forbid the
`_`-prefix rename as a fix**.

**Device 3 — teeth, per row.** The pattern exists and is simply never applied to rows:
* `Audit/Vanilla/RequiresDecode.lean:232 shor_pre_is_load_bearing` — delete the hypothesis, exhibit a failing assignment.
* `Audit/CompositionRuleHasTeeth.lean:63 seqWriter_hpres_has_teeth`.
* `Audit/SemanticEnforcement` `cskip_satisfies_the_gidney2025_row` — the counterweight.

⭐ **ACCEPTANCE CRITERION.** For each gadget-row hypothesis `hrow_i` in a lane's top theorem:
either a `#chain_gate_value` citation **or** an `hrow_i_is_load_bearing` witness. Six rows in
CainXu ⇒ six obligations; **five will currently be unprovable, and that is the honest measurement.**

## §2.2 ⭐ THE CHEAP CONVERSE NOBODY PROPOSED — MUTATION AT THE ARTIFACT

`.prog` texts are parsed by `qparmspec_def` from a path, and a draft `.prog` that is just
`use <real>.prog` + a replacement `spec` block **parses identically** (proved `rfl` on three
blocks — see `a-use-based-draft-prog-parses-identically-to-the-artifact`). So:

> Make a **scratch copy** of `50_Shor.prog` with one gadget's `ensures` **corrupted**, bind it as
> `shAdderReq_mutant`, and check the top theorem **no longer type-checks** against it.

That is a direct test of the goal's converse clause and needs no new elaborator. ⚠ repo-root-relative
path; the scratch copy must live **outside the tree** so no compiler picks it up.

---

# §3. THE MISSING RULE — AND IT IS ONE MARGINALISATION LEMMA

**The distributional → `Pr[P] ≥ β` arrow DOES NOT EXIST.** What exists:

| piece | site |
|---|---|
| `= 1` gadget endgame | `Audit/DeterministicOutcomes.lean:56 specOutcomes_deterministic` |
| `= 1` caller rule | `:93 specOutcomes_deterministic_seq` — **unused** |
| `= 2^-m` gadget law | `Audit/UniformOutcomes.lean:117 bandMix_reads_uniformly` — **unused, no olean** |
| `≥ β` introduction | `QParamSpec/OutcomesBornBound.lean:138 specOutcomes_prPred_of_goodMass` |
| row wrapper | `:196 specOutcomesOf_nil_of_goodMass` |
| wire inclusion | `QParamMeaning.lean:1080 eventProb_window_contains_the_prCmp_wires` |

The arrow between the `= 2^-m` law and the `≥ β` introduction is missing in **three** senses:
1. **No transport** — `bandMix_reads_uniformly` speaks about the *callee's* output; `eventReads`
   speaks about `rowOutputState`, the *whole program's* output.
2. **No linear extension** — the callee's row is stated at a **basis** `assumes`; the program hands
   it a **superposition**. CainXu names this and then **assumes it** (`hlinear`).
3. **Coordinate mismatch between the two `outcomes` arms** — `prCmp` goes to
   `bandReadsProb (band.wires …)` where `Band.wires` is `rbase + lo + j`; `prPred` goes through
   `eventProb` where `lo` is a **slot**. Which arm a line lands in is decided by *parser syntax*
   (`QParamParser.lean:674-680`).

⭐ **Vanilla closed this column WITHOUT `goodMass`** — via `Audit/Vanilla/OutcomesClose.lean:67
eventProb_shPred_eq_weighted`, an exact identity that hardcodes `shPred`/`r_found`/`qpeAvg`. It
works **only because `50_Shor.prog` names `c[0, m)`** — `lo = 0` is the one base where the two arms
agree. **That route does not generalise. Do not try to copy it.**

## §3.1 BUILD THESE TWO, IN THIS ORDER

**(e1) Transport — a callee's `prCmp` row survives a frame.**
```lean
theorem bandReadsProb_seq_of_frame {dim : Nat}
    (cb w : Nat) (A B : BaseCom dim) (ρ : DensityMat dim) (q : Nat → ℝ)
    (hA : ∀ v, v < 2 ^ w →
            (bandReadsProb dim (Bridge.recWires cb w) v (c_eval A ρ)).re = q v)
    (hBfix : ∀ σ : DensityMat dim, ∀ v, v < 2 ^ w →
            bandReadsProb dim (Bridge.recWires cb w) v (c_eval B σ)
              = bandReadsProb dim (Bridge.recWires cb w) v σ) :
    ∀ v, v < 2 ^ w →
      (bandReadsProb dim (Bridge.recWires cb w) v (c_eval (Com.useq A B) ρ)).re = q v
```
`hBfix` is the commuting-projector frame — same shape as `SpecTriple.seqWriter`'s `hpres` and
`DeterministicOutcomes.lean:102`'s `hBfix`; dischargeable by
`frame_of_commuting_replacement` (`QParamCompose.lean:1130`).

**(e2) ★★★★★★★★ THE MARGINAL — THIS IS THE ACTUAL HOLE.**
A `prPred` window marginalises over slots the predicate does not name, so an event constraining only
the sub-band `[lo,hi)` has mass at least that sub-band's own law summed over accepted sub-values.
The content: the `2^w` band projectors over a **contiguous** window are pairwise orthogonal and sum
to `1` (argued in `QParamMeaning.lean:1011-1015`), so summing `eventReads` over all window values
with a fixed `[lo,hi)` slice recovers `bandReadsProb` at that slice.

⭐ **(e2) is what turns CainXu's `hlinear` from a hypothesis into a theorem.**

With (e1)+(e2): callee row → (e1) → band law at the program's output → (e2) → `hmass` →
`specOutcomes_prPred_of_goodMass` → the row. Only `hexpMass` (Ekerå–Håstad number theory) remains
open, **which is where it belongs**. The same two lemmas close Gidney2025.

**Already on the shelf, feeding nothing:** `bandMix_reads_uniformly` (`UniformOutcomes.lean:117`) is
exactly the `q r = 2^-w` instance (e2) consumes; `UnlookPhaseup.lean:427` / `:809` are the `= 1/2`
instances.

---

# §4. PER-LANE STATE (measured; line numbers verified by an adversarial second pass)

| lane | top theorem | status | rows declared / **actually used** |
|---|---|---|---|
| **Vanilla** | `ChainOutcomes.lean:428` | closed — **on a proper subdomain** | 0 declared; rows enter **by name** through imported `_via_chain` lemmas |
| **CainXu** | `CainXu2026/…/OutcomesChain.lean:284` | **shape-only** | 6 declared / **1 used** |
| **Gidney2025** | — | **absent; the row is REFUTED** | n/a |
| **GE2021** | `GidneyEkera2021/…/OutcomesChain.lean:477` | proved, **composition assumed** | 13 declared / 13 used, but 8 reach the goal only through 8 assumed `hbody*` |

**Vanilla.** ⭐ **The right architecture** — the top theorem declares **zero** gadget-row
hypotheses; rows enter through the *proof terms* of the imported `_via_chain` lemmas (leaf applied
at `:187-188`). Copy **this** shape, not CainXu's. ⚠ But it proves the row **only where
`hnp : ∀ j, N ≠ 2^j`**, which the artifact's own `requires` does not entail (§5). Say "proved on a
proper subdomain", not "proves the artifact's column".

**CainXu.** Proof body is 8 explicit lines (`:327-334`), no `assumption`/`simp [*]`/`tauto`.
Grepping each binder over it: `hrow_coset1` :295, `hrow_coset2` :296, `hrow_had` :297,
`hrow_modExp` :298, `hrow_iqft` :299 → **0 occurrences each**; `hrow_expMeasure` → 1.
**Delete the five and the theorem is unchanged.** Three assumed residuals carry all quantitative
content: `hnn` (Born positivity), `hlinear` (§3), `hexpMass` (Ekerå–Håstad).
⚠⚠ **`C : BaseCom dim` is UNCONSTRAINED** (bound at `:286` with no relation to `cxProgC`) — the
"chain" is not tied to the program at all. ⚠ The header's compile claim is stale (says 20
`#verify_clean`, actual `grep -c` = 25). File is `??` — never committed, orphaned.

**GE2021.** ⭐ Re-verified by the census: `lake env lean … GidneyEkera2021/Semantic/OutcomesChain.lean`
**EXIT=0, 25/25 `#verify_clean` ACCEPT**. The one lane that compiles. But: `j1..j7` are seven
`Junction`s (`:389`) — a **contexts-freed SEQ that is a lane-local rule SHAPE with no proof**; the
rail's `HoareChain.hoareSeq_rows` reads both triples at ONE `Ctx` and this lane needs three.
⚠ Gadget-row hypotheses are **strictly stronger than the artifact's rows** — bare
`specTriple b geDefs Fs <free Ctx> dim C` carries **no `requires` guard**.

**Gidney2025.** No positive row exists; `grep specOutcomesOf gTopReq` finds it only as a
*hypothesis* (`AllShorVersionsBornBound.lean:75`, `FullSemanticCorrectness.lean:192`). What stands
in its place is `:364 g25_top_outcomes_is_refuted` and its claimed neutralisation `:559` —
**both uncompiled.** ⚠ Census sub-claim CORRECTED: `specTriple gQftMeasureReq` is **not** among
the six hypotheses at `:480-485`.

---

# §5. THE `.prog` DEFECT QUEUE

⚠⚠ **THESE ARE THE USER'S ARTIFACTS. ASK BEFORE EDITING ANY `.prog`, AND RE-RUN
`progc --check` IN THE SAME CHANGE.**

## §5.1 ★★★★★★ THE VACUITY BOMB — `resourceIsFullyMeant`

`width` / `ops` / `qubits` have `resKeyHasMeaning = false` (`QParamLayering.lean:67-74`).
`resourceIsFullyMeant` is a **conjunct of `specSat`** (`ProgramSatisfiesItsSpec.lean:68`), so a
block naming one **fails `specSat` outright** (`:87-100`).

| block | site | consequence |
|---|---|---|
| `spec shor` | `50_Shor.prog:168` writes `ops:` | `specSat shShorReq` refutable — **all 26 blocks in the file write `ops`** (verified by `#eval`, exit 0) |
| `spec ge2021Ideal` | `60_GE2021.prog:258` writes `qubits:` | ⇒ **`Audit/SpecSatImpliesShorFactors.lean:101 satisfying_the_spec_makes_ge2021_factor_N` IS VACUOUS** — a `False → …` headline theorem imported by `FormalRV.lean:82` |

⚠ `70_Gidney2025` / `80_CainXu2026` top blocks look clean on this axis — **UNVERIFIED**, the
attribution was `awk`-heuristic. **`#eval` it, as the `50_Shor` auditor did.**

⚠ **Expect these theorems to FAIL for the first time once you remove the keys.** That is the point.

## §5.2 THE REQUIRES GAP THAT REACHES THE TOP — `50_Shor.prog`

`modMulConst`'s `(∀ w < bits . 0 < (a * 2^w) % N)` (`:228`) is **not entailed** by any caller.
**Counterexample: `m=7, bits=4, N=8, a=ainv=3, rec=26, dim=40`** — `shShorReq.pre` holds, the
`outcomes` guard fires, yet `(3*2^3)%8 = 0`. Root cause `cAddModN:254 0 < cst`, needed by
`ctrlCompare:419`. Every `_via_chain` in the lane carries the extra `hnp : ∀ j, N ≠ 2^j`
(`ChainOutcomes.lean:434`), **which the artifact never states**.
**Fix:** a `cst = 0` case split at `cAddModN` mirroring its own `if not cst = 0` (the body is
already the identity there), **or** a new conjunct on `spec shor`'s requires.

## §5.3 OTHER CONFIRMED DEFECTS

**`50_Shor.prog`** — `measurePhase:483` `outcomes Pr[c[cb,cb+n)=x]=1` is **false as written**: the
record base is added twice (`blockCtx.rbase = rec+n` *and* the parse hands `cb = rec+m`), so the
band names `2*(rec+m)+j` while the circuit writes `rec+m+j`. Latent (only `specTriple` is proved).
`compareConst:377`/`ctrlCompare:419` omit `1 ≤ bits` that `majChain` demands. Two comments cite
`QParamSpec/Shor.lean`, which does not exist.

**`60_GE2021.prog`** — `unaryQROMSegCoh:737` `ancBase + d ≤ posBase` is **REFUTED** (not merely
un-entailed) by `gLaRunwayAt`'s own requires at the only call site; `:735` contiguity is false when
`W > gSep`; `:734` table bound stated by **no** caller. `gModExpIdealLoaded:461` **`assumes |0⟩` on
a band the program Hadamards immediately before the call**. `gIdealIQFT:992` needs `0 < ehL`, never
stated (the lane's pinned admissible point has `ehL = 0`). `ge2021Ideal:172`'s fourth statement is a
bare `X(ctrl)` while `gadget holdCtrl` with exactly that body exists and is never called —
**one-line fix.** ⚠ The `q: ctrl+1, c: recSlots` header fix left `geTopEnv` binding **no**
`recSlots`, so the two new conjuncts evaluate at `recSlots = 0` (true value 166).

**`70_Gidney2025.prog`** — six blocks fail `resourceIsFullyMeant` **on the spine** (`mxDescending:1347`,
`cxCascade:1859`, `scatterBand:1975`, `gGradientPrep:2010`, `mzDescending:1454`, `ventCorrectAt:1592`).
`ventCorrectAt:1574` requires `c[…] = mr`, but `blockCtx` sets only `vars`/`rbase` — `regs` keeps its
all-`false` default, so the conjunct reads `0 = mr` ⇒ **unsatisfiable**. `gLoop3:809` pins the single
formal `modulus` to the binder-dependent `pAt(i)` ⇒ unsatisfiable for `P > 1`; `gLoop1/4/4Step:555`
same shape forcing `primeStride = 0`. **Nine measuring blocks bound `cb` only from above**
(`:403` and siblings) — the unguarded-record-base class. `gOnePrime:499` requires heavy
number theory no caller states. ⚠ **The staged `70_Gidney2025.draft_full.prog` is DEFECTIVE**: it
omits `define flip` and `define xorInto`, and an undeclared name in a spec **evaluates to 0
silently**. Do not land it as-is.

**`80_CainXu2026.prog`** — `cxIQFT:1460`'s `expWire + numMults*wExp ≤ anzBase` is **refuted by the
program's own `cxLayout`**. `cxModExp:1441` declares a `c:` band and reaches four measure/when sites
but does not guard `cb`; its requires omits everything its callees need. `cainxu2026:294` declares
`q: dim` so the record base **is** the machine width ⇒ record-band-off-register.

## §5.4 ⚠⚠⚠ `scripts/survey_chain_blocking.py` IS UNSOUND

It decides a node is PROVED by searching for any `theorem` mentioning `specTriple <const>` — **the
state column only**. It does not see `resourceIsFullyMeant`, the `outcomes` column, or requires
entailment. **CainXu has 12 BLOCKING NOSPEC holes, not 0 as the script reports**
(`copyWindowTo:1278`, `unaryQROMSegCoh:1286`, `powerProduct:1308`, `powerProductRelease:1320`,
`maskedPhaseFlips:1332`, `cxPhaseFixup:1348`, `cxUnlookup:1363`, `cxLaRunwayAt:1372`, `cxLaAt:1380`,
`cxMultiplyAdd:1396`, `cxMultiplication:1405`, `cxIQFTRead:1420`). **Fix the script before quoting it.**

---

# §6. DUPLICATION — "NO DUPLICATE PROOF PATHS" IS UNDEFINED UNTIL YOU DECIDE

**Same statement, two names, two lanes** (all four pairs would elaborate as `@A = @B := rfl`):

| CainXu | Gidney2025 |
|---|---|
| `OutcomesChain.lean:396 bandRead_zero_from` | `:221 bandRead_zero_above` |
| `:438 testBit_false_from` | `:239 testBit_false_above` |
| `:451 eventProb_eq_zero_of_no_witness` | `:257 eventProb_of_rejecting_predicate` |
| `:425 bandRead_zero_from_at_zero` | `:232 bandRead_zero_regs_is_an_instance` |

Also: `evalF_var_regs_blind` at `Gidney2025/…:247` **and** `Vanilla/ChainOutcomes.lean:287`
(vanilla's takes two independent fuels and strictly generalises). **Two introduction rules for the
same column shape**: `specOutcomesOf_of_born_bound_nil` (GE2021 lane file `:122`) vs
`specOutcomesOf_nil_of_goodMass` (`OutcomesBornBound.lean:196`). **Lane-local composition
vocabulary** with no rail statement: `Junction` (`GE2021/…:389`) and `chain_of_eight` (`:432`).
`SpecTripleConseq.lean`'s advertised `seqConseq` **does not exist** — `grep` returns only the doc
line, so its header's 3-step recipe describes a workflow nobody has executed.

**Legacy routes — all six alive, 87 references:**

| route | defined | refs |
|---|---|---|
| `shor_correct` | `Audit/Vanilla/RowClose.lean:843` | 25 |
| `modMulMCP_correct` | `Audit/Vanilla/Proof.lean:7949` | 16 |
| `modMulInPlace_correct` | `Proof.lean:6726` | 15 |
| `modMulConst_correct` | `Proof.lean:6447` | 15 |
| `modexpLoop_mcpState` | `ModexpInduction.lean:259` | 9 |
| `vanillaShor_outcomes_closed` | `OutcomesClose.lean:145` | 7 |

⭐ **DECIDE AND WRITE IT DOWN:** either (i) they stay as circuit-side cross-checks and the gate's
`avoids` list *is* the definition of "no duplicate path" — say so and stop; or (ii) they get
deleted — **triage 87 references first**. Silence here means the next agent declares victory
without knowing it made a choice.

---

# §7. THE ORDER TO WORK IN

1. **Commit a WIP baseline.** 2363 dirty paths, HEAD five days old. Nothing else is safe.
2. **Fix `CosetPrepBasis` — it is SIX SITES IN FOUR FILES, not one.** ⭐ **This fix is verified by
   compilation** (scratchpad copies, `lake env lean -M 5000 --tstack 60000`, exit 0).
   Replace `FormalRV.QParamSpec.BasisRail.foldl_setAt_false` with
   `FormalRV.QParamSpec.QParamSpec.foldl_setAt_false_eq` (`ExprLemmas.lean:86` — the
   statement-identical survivor) at:
   `Basis/CosetPrepBasis.lean:333, :334, :335`; `Audit/Gidney2025/Semantic/GradientPrep.lean:165`;
   `Examples/Primer/Proof.lean:1630`; `Examples/DJ/Proof.lean:319`.
   **No new import needed** (`CosetPrepBasis.lean:30` already opens `FormalRV.QParamSpec.QParamSpec`).
   ⚠ **HISTORY:** `ExprLemmas.lean` (untracked, created 09-04 16:40) de-duplicated four copies and
   renamed the function-equality shape to `_eq`, deleting the rail's copy, while a
   `CorpusRail.` → `BasisRail.` sed rewrote the call sites. Its own header claims *"no call site has
   to change"* — true of argument order, **false of the name**.
   ⚠ **Do NOT take the one-line alias shortcut** (`theorem foldl_setAt_false := …_eq` in
   `Basis/Rail.lean`): it re-creates the duplicate `ExprLemmas` was written to delete, and three
   consumers `open` both namespaces, making the bare name a three-way overload.
3. **★ RECOMPILE EVERY TOP ROW AND EVERY GATE against the current `QParamMeaning`, one file at a
   time, and record literal exit codes.** Until this is done **every statement in this document is
   a hypothesis.** Expect surprises precisely in the refutation/neutralisation pairs
   (`g25_top_outcomes_is_refuted` vs `:559`; `cx_outcomes_row_is_false_…` vs
   `cx_refutation_hypotheses_are_unsatisfiable` / `cx_good_set_is_not_forced_empty` at `:752-759`),
   because those are exactly what the `eventWidth` change targeted.
4. **Register the two orphaned modules** (`CainXu2026.Semantic.OutcomesChain`,
   `Gidney2025.Semantic.OutcomesChain`). The lakefile has **no glob**; an unregistered file is never
   compiled and its green is a claim about a file, not about the build.
   ⚠ `FormalRV.lean:84` imports `Audit.UniformOutcomes`, which has **no olean** — the root module
   itself is not currently built.
5. **Build §2.1's devices and §3.1's two lemmas — BEFORE writing any chain theorem.** Writing chain
   theorems first guarantees rework.
6. **Then the `.prog` fixes**, in this order: `ops:` off `spec shor` and `qubits:` off
   `spec ge2021Ideal` (unvacuates two headline theorems), then `cAddModN`'s `cst = 0` split, then
   `measurePhase`'s doubled record base. **Ask first. Re-run `progc --check`.**
7. **Only then** the paper lanes — in CainXu's case by **deleting** the five dead hypotheses and
   re-deriving through §3.1, not by adding more.

> **The single first thing that unblocks the most is step 3.** Everything asserted here is
> currently unfalsifiable.

---

# §8. TRAPS, NAMED

* **`lake build` can exit 0 while `CosetPrepBasis` is broken** — it never rebuilds the module and so
  never loads the closure. **A green `lake build` is not evidence.** Use per-file `lake env lean`
  and paste the exit code.
* **`open` → `sorry` recovery.** A failed `open Foo` makes identifiers unknown and Lean recovers
  with `sorry`; agents have reported "compiles: true" on files carrying `sorryAx`. `#verify_clean`
  (`Verifier/ProofGate.lean:27`) **does** catch it. Rule: **a file is green only if its
  `#verify_clean` lines are green in your own run**, not a previous one. ⚠ During this census a
  file emitted **14 `ACCEPT`s while an import was commented out** — the accepts were meaningless.
* **`lean_verify` reports a stale `sorryAx` from oleans** — do not trust it across an edit.
* **The stale-parse trap, twice.** A `.prog` edit does **not** invalidate the olean of the module
  that parses it, and Lake **replays a stale parse** — delete the oleans after touching any `.prog`.
  This bites immediately at step 6: `Examples/DJ/Parsed.lean`'s olean (09-04 17:21) is newer than
  `10_DJ.prog` (09-01 14:43) and will keep serving the old parse.
* **A `.prog` edit ripples into `rfl` pins**: `RequiresDecode.lean:88, :91, :333`;
  `Examples/DJ/Parsed.lean:383`; `CainXu2026/…/OutcomesChain.lean:740`. And it invalidates
  `progc --check`.
* **Other sessions edit this tree.** `git log -3` before blaming your own change.
* **`--force` destroys the `spec{}`/`machine{}` user region** of a derived `.sysprog`; without it a
  filled listing is permanently `DIFFERS`.
* **A line-based `.prog` sweep reads `define` continuations as calls.** Use `#eval` on the parsed
  `SpecBlock`, not `awk`.
* **Lean does NOT fall through between `LEAN_PATH` roots.** A partial scratch mirror fails with
  *"object file … does not exist"* naming the mirror. Hardlink a **complete** tree
  (`cp -rl .lake/build/lib/lean/FormalRV <mirror>/FormalRV`), then `rm -f` and recompile only your
  overrides with `lean -o` (which replaces the link, leaving the real build dir intact — verified).

---

# §9. WHAT WAS DONE ON 2026-09-04 (context for the above)

`Meaning.eventProb` sampled a window of max band **WIDTH** (`hi - lo`) while `SExpr.evalF`'s
`.bandRead` arm reads bit `lo + stride*j` — an **ABSOLUTE** slot. Any band based at or above its own
width read `0` at every sampled reading, so `Pr[…] ≥ 1/8` was **false for every lowering**.
**The artifacts were right and the reader was wrong.**

Landed in `QParamMeaning.lean` (all `lake env lean` **EXIT=0**, but see §0 — downstream is unrebuilt):
`eventWidth` :991 (extent) · `eventWidthByMaxBandWidth` :997 (the old reading, kept as a **named
control** so the no-op is *statable*) · `eventProbAtWidth` :1019 · `eventProb` :1035 ·
`le_eventWidth_of_mem` :1042 · `eventWidth_covers_every_slot_a_nonempty_band_names` :1069 ·
`eventProb_window_contains_the_prCmp_wires` :1080 · `foldl_add_ge_init/head` :1113/:1124 ·
`bandRead_value_at_a_set_base_bit` :1148 (+ ℂ and `toI` corollaries :1172/:1184 from **one** proof) ·
`baseBitReading` :1197 · `eventWidth_admits_a_reading_that_sets_a_nonempty_bands_base` :1204 ·
`eventWidthByMaxBandWidth_eq_eventWidth_of_zero_bases` :1232 ·
`eventProb_is_unchanged_when_every_band_starts_at_zero` :1250 · `offsetBandPred` :1262 (the
**control** proving the two readings really differ off zero).

Also: the `≥`-shape rules were **moved off CainXu's paper file onto the shared rail**
(`OutcomesBornBound.lean:129/:138/:196`); CainXu gained §7e
(`cx_good_reading_exists_in_the_window`, `cx_good_set_is_not_forced_empty`).

⚠⚠ **THE LESSON WORTH CARRYING:** killing a refutation is only half. Proving its hypotheses
unsatisfiable removes an objection; it does **not** show the Born sum ever *accepts* a reading, and
a repaired reader under which every event still had probability `0` would leave `≥ 1/8` exactly as
unprovable. **Always exhibit the witness.** Here it is the band's own base bit `2^lo` — precisely
the reading the old window could not hold, since under `hi - lo` the window stopped at or below
`lo`. The refutation and the witness are one fact with opposite signs.
