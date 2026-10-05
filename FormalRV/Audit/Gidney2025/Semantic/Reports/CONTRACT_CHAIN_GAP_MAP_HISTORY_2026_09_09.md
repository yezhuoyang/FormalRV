# Historical chain review

Archived on 2026-09-09. The dated statements below describe earlier source revisions. The [current status](CONTRACT_CHAIN_GAP_MAP.md) supersedes them for ongoing proof work.

# Gidney-2025 — Contract-Chain Gap Map (`Gidney2025.prog`)

**Current coherent-vent continuation, 2026-09-09:** The actual `ventCorrectAt` source row now specifies arbitrary coherent target amplitudes and explicit physical records. Its universal `Block` and `SemanticAt` are proved; the parsed cancellation interface consumes that source contract. A normalized regression rejects identity. Obsolete basis-only prepared source proofs were removed. **Fresh-source Audit.Hoare passed 4,505 jobs, exit 0**, after refreshing 27 readers; all 52 frozen hashes match. Gidney2025's full coherent outcome and complete recursive coverage/use remain open. See the [proof notes](../../../DesignReview_2026_09_04/CoherentVent_2026_09_09.md) and [validation record](../../../DesignReview_2026_09_04/FullChainValidation.json). Source coverage remains GE2021 33/0, CainXu 50/25 and Gidney2025 50/22. Older checkpoints follow.


**Historical complete-loop continuation, 2026-09-09:** The actual `gLoop1` source row now has a complete universal `Block` under every parsed `i/y/x0` binder. The source assumes establishes the full invariant; all five actual calls consume their contracts through `Triple.seq`, and `Triple.range` establishes the declared `pyLoop1` result and cleanup. The proof retains the whole exponent and future fresh records, handles the clipped last window, and proves actual body lowering. No callee-correctness or state-handoff premise remains in this row. **Audit.Hoare passed 4,503 jobs, exit 0**, in `g25-loop1-complete-final-aggregate-1.log`; all 46 frozen hashes match. Gidney2025's coherent outcome and complete recursive coverage/use remain open. See the [proof and review notes](../../../DesignReview_2026_09_04/GidneyLoop1Invariant_2026_09_09.md) and [validation record](../../../DesignReview_2026_09_04/FullChainValidation.json). Older checkpoints follow.

**Historical lookup/adder/readout continuation, 2026-09-09:** The unchanged `cxCascade` source row now has a universal coherent contract, including empty cascades. Both first-loop copy calls derive their admission from the parent guard. The actual **lookup → adder → readout** sequence consumes all three source contracts, establishes both state handoffs, and proves the intended arithmetic window update with clean operand/carry rails. The table equality is derived from `gLoop1.requires`. **Audit.Hoare passed 4,493 jobs, exit 0**, in `g25-loop1-lookup-chain-aggregate-1.log`; all 36 recorded hashes match. The complete five-call loop invariant, coherent prime/tail outcome and recursive coverage/use remain open. See the [proof and review notes](../../../DesignReview_2026_09_04/GidneyLoop1Composition_2026_09_09.md) and [validation record](../../../DesignReview_2026_09_04/FullChainValidation.json). Older checkpoints follow.

**Historical adder/readout-pair continuation, 2026-09-09:** The actual shifted adder and X-readout calls in `gLoop1` consume their parsed source contracts. Their adjacent-pair proof uses `Triple.seq`: the adder output and preserved fresh records establish readout's assumes; readout clears the operand rail while retaining the modular sum and clean carries. **Audit.Hoare passed 4,487 jobs, exit 0**, in `g25-loop1-framed-aggregate-1.log`. All 28 frozen code/source hashes match. No `.prog` source changed; its last fresh-source validation and source inventory remain applicable. The whole loop invariant, coherent phases across operand binders, Gidney2025 outcome and complete recursive coverage/use remain open. See the [proof and review notes](../../../DesignReview_2026_09_04/GidneyLoop1Composition_2026_09_09.md) and [validation record](../../../DesignReview_2026_09_04/FullChainValidation.json). Older checkpoints follow.

**Historical standalone-adder continuation, 2026-09-09:** `gidneyAddNoCarry` now has an explicit arithmetic source row and a universal parsed-call `Block`, proved through the maintained mixture/arithmetic backbone and the shared Kraus support adapter. Fresh records, carry initialization and record separation are explicit. Its lowering accepts arbitrary array environments. The shifted call's use and surrounding `gLoop1` handoffs remain open. This is a fixed-operand support contract; relative phases across different operand values are a separate obligation. **Fresh-source Audit.Hoare passed 4,482 jobs, exit 0**, in `g25-adder-final-aggregate-1.log`, after refreshing 27 source readers; all 17 frozen code/source hashes match. See `../../../DesignReview_2026_09_04/GidneyAdderContract_2026_09_09.md` and `FullChainValidation.json` there for validation details. The checked parser now reports 50 reachable gadgets / 22 missing rows. The full outcome and complete recursive coverage/use remain open.

**Historical coherent-lookup continuation, 2026-09-09:** The general coherent `lookupPP` row and actual parsed call are proved. `HoareLoop1LookupContract.lookup_contract_at_iteration` consumes this source contract at every executed first-loop lookup, deriving its guard from the parent row. Clean addend/carry/record inputs, record separation and the intended lookup table values are explicit in `gLoop1`'s `.prog` obligation. **Audit.Hoare passed 4,480 jobs, exit 0**, in `g25-coherent-lookup-aggregate-5.log`. Source coverage was 50 reachable gadgets / 23 missing rows. Complete loop handoffs, coherent prime/tail implementation, QFT and the final success argument remained open. See `../../../DesignReview_2026_09_04/GidneyCoherentLookup_2026_09_09.md`. Older checkpoints follow.

**Historical continuation, 2026-09-08:** Both mzDescending and mxDescending now have full universal SemanticAt proofs bound to the actual parsed calls. Their source inputs explicitly require fresh physical records; the old data-only input did not justify the implemented reset. MZ includes its probability-one outcome. Prepared proofs are preserved via one shared input-writer conversion. The full outcome chain remains open: deferred phase/table repair, coherent prime/tail implementation, the ehLogD connection and final success estimate are still required. Recursive source coverage has 23 missing specs. The final Audit.Hoare aggregate passes 4,437 jobs, exit 0, after the explicit source-reader refresh (readout-runway-final-aggregate-1.log). The dirty-record counterexample is checked, and the obsolete partial readout adapter is removed. See `../../../DesignReview_2026_09_04/ReadoutRunway_2026_09_08.md`.

Previous checkpoints follow.

**Current, 2026-09-08:** The actual gPrimes pre/post chain remains complete conditional on every executed gOnePrime contract, including entry, loop, exit, and discarded-record padding. The actual powerProductRelease source Block is also proved. Both tail copies now use the clipped final exponent width: `HoareTailWindow.parsed_copy_channel` proves source-bound lowering, complete cascade admission, and coherent copy action. The source resource formula agrees with the corrected circuit; the partial-window witness costs 118 Clifford operations instead of 120. **Audit.Hoare passes 4,430 jobs, exit 0.** The full outcome chain remains open: the tail still reads the wrong deferred-phase records/tables, and intermediate pure coherent rows omit correlated records. Coherent-tail repair, implementation tables, the ehLogD connection, and the final success estimate remain open. This tail repair does not count as a new full gadget implementation. See `../../../DesignReview_2026_09_04/FullChain_2026_09_08.md` and `../../../DesignReview_2026_09_04/TailWindow_2026_09_08.md`. The latest aggregate is `modexp-readout-aggregate-1.log`; the GE modexp/readout continuation leaves G25 source bytes and its open semantic gaps unchanged. See also `../../../DesignReview_2026_09_04/ModExpDischarge_2026_09_08.md`.

The entries below are historical checkpoints; their open/closed claims describe their dates.

**2026-09-08: preparation admission checked.** `HoarePreparationAdmission` derives the complete scatterBand and gGradientPrep guards from the canonical top guard, alongside the existing two Fourier-call admissions. Arithmetic/prime/table admission, coherent state handoffs and final probability remain open. No new gadget implementation is claimed. See `../../../DesignReview_2026_09_04/TerminalHandoff_2026_09_08.md`. Aggregate Hoare build: 4,215 jobs, exit 0.


## Current continuation: mask admission repaired in the source

The canonical top guard now budgets `2^maskBits` as well as the arithmetic
contribution, matching `gApproxModexp`. `HoareMaskAdmission` pins the common parsed
guard and proves that every mask and bounded contribution fit without wrapping.
The source-admissibility witness remains checked. This does not establish the
actual contribution bound or the full outcome chain. Missing prime/table/loop
admission, coherent state handoffs, the `ehLogD` instance connection, and the final
probability bound remain open. See
`../../../DesignReview_2026_09_04/ChainHandoffs_2026_09_07.md` for current validation.

## Latest: coherent arithmetic and measurement-basis interfaces

The canonical source now declares `gPrimes` and a coherent `gApproxModexp` output.
The latter starts with a zero mask and introduces the uniform mask internally,
correcting the earlier draft's incompatible arbitrary-mask input. `gQftMeasure`
now specifies a normalized coherent input for each deterministic output word,
with its gradient and scratch rails explicit. Both state columns are present;
the old missing-ensures refutation has been removed. The top input initializes
physical records as well as quantum data. No grammar or circuit body changed.

`HoareQftAdmission.both_preconditions_of_top` derives both Fourier-call guards
from the parsed top requirement, including their complete physical record bands.
It does not derive their input states or prove their measurement action.

These rows remain real-body proof obligations. Arithmetic caller guards, actual state
handoffs, table-instance connection, approximation budget, and final `Pr >= 1/8`
are not yet proved. The top requirement still does not imply the arithmetic
row's stronger guard. The full outcome chain remains open. Current parser
inventory: 50 reachable gadgets, 24 missing specs. See
`../../../DesignReview_2026_09_04/PreparationContracts_2026_09_07.md`.
All entries below are earlier snapshots and should be read with these corrections.

## Current priority: conditional outcome dependencies before more gadget proofs

The full canonical outcome chain remains open. The checked recursive inventory
(`scripts/surveys/SurveyPaperContracts.lean`, through the existing source loader and parsers)
finds 50 reachable gadgets and 25 missing spec blocks. Its exact edges are recorded
in `../../../DesignReview_2026_09_04/RecursiveContractCoverage.json`. It does not infer proof
status from theorem headers or stop at already proved parents.

The source interfaces still need a coherent accumulator transition in `gApproxModexp`,
a `gPrimes` contract, and a QFT measurement contract applicable to the caller's
coherent input. The current `gQftMeasure` basis-uniform outcome does not specify that
action. No new gadget implementation proof was attempted in this continuation.

Corrections to the historical proposal below: the shared sequence, loop, marginal
and measuring-row rules already exist; missing glue is not a missing basic semantics.
`ensures = none` blocks use of that row as a quantum `BlockAt`, but it does not imply
that outcome-only contracts cannot compose. Existing basis-row/CP/locality rules
already handle other measuring gadgets. User authorization permits necessary `.prog`
repairs; no additional permission is needed. `.qppm` work has a separate owner.

The proposed draft is not promoted merely because it parses. Every table law and
approximation hypothesis needed by the final theorem must be authored in the
canonical `.prog`, and the actual handoffs must then be proved. External assumptions
about the final good-event probability would bypass the requested work.

## Historical proposal

*2026-09-07.  Analysis and proposal only; no source edit.  Companion draft:
`Gidney2025.draft_contracts.prog` (a full copy of the artifact with the proposed rows spliced
in; it is a PARSE PROBE, not a claim — see §5).  Read against arXiv:2505.15917 and
`FullSemanticCorrectness.lean`.*

## 0. Headline conclusions

1. **The chain is blocked at the modexp row, and the block is a *shape* problem, not an effort
   problem.**  `spec gApproxModexp` (and `spec gOnePrime` under it) is a *cleanup-only basis*
   row: it says four scratch bands go from `|0⟩` to `|0⟩` and says nothing about the accumulator,
   the mask, or the exponent register.  The consumer (`mzDescending` of the accumulator, then the
   Ekerå–Håstad readout) needs a **coherent** row — `∀α .` over an arbitrary family in the
   exponent word `y` and the mask word `s` — because the IQFT reads relative phases *between*
   different `y`.  A basis row (`∀ y < 2^m . |y⟩ ↦ …`) cannot be substituted into a superposition
   (`the-cellstep-rules-do-not-apply-to-a-superposition-row`), so even a *computational* basis row
   would not do.

2. **`gPrimes` — the spine between `gApproxModexp` and `gOnePrime` — has NO spec block at all**
   (51 units reachable from `program gidney2025`, 27 with a `spec`; `gPrimes` is the only hole on
   the spine above `gLoop*`).  A chain cannot cite it.  §2.3 proposes the row.

3. **The computational content IS expressible from the existing `define`s** (§2.1): eight new
   `define`s (`dlogAfter`, `resAt`, `accContrib`, `approxResidue`, `ehExact`, `residueDeviation`,
   `cWidthPrimes`, `cWidthApprox`) built on `pyLoop1`, `powMod`, `lookup4Val`, `contribOf`,
   `Mtrunc`, `pAt`, `gpAt`, `bmodAbs` say exactly what the accumulator holds:
   `s + approxResidue(P, y)`, the truncated CRT reconstruction (the paper's `f̃(e)`).  ⚠ What the
   file **cannot** say today is the *exact* value `g^x·h^{-yy} mod N`: **`N`, `g`, `h` are not
   parameters** — the tables are hard-coded for one instance (`N = 765770679491`,
   `L = ∏ pAt(i) = 14133829451403530443738076891`, both literal inside `lookup4Val`).  Assumption 1
   needs new `params NN, gG, hInvG, epsDev`.

4. **Three of the paper's inputs are genuine assumptions and belong in `requires` as table laws,
   not in any `ensures`:** Assumption 1 (`residueDeviation(y) ≤ epsDev` for every `y`), the
   instance identity between the `dgRow*/dhRow*` tables and `(g, h, N)`, and the CRT size
   condition `NN^m < L`.  Assumption 2 and the Coppersmith step do not appear in ANY row: they are
   properties of the *distribution after measurement*, i.e. of the Born bound, and stay Lean-side
   hypotheses (`PaperAssumptionLedger`).

5. **The top `requires` is missing five clauses without which `≥ 1/8` is not provable even in
   principle** (§3): mask/accumulator non-overflow, the `h = g^d` identity tying `ehLogD` to the
   tables, the table-instance laws, the CRT identity, and Assumption 1.  The four arithmetic
   hypotheses of `NonzeroSuccess.eh_nonzero_good_event_ge_eighth` (`1 ≤ my`, `2 ≤ mx−my`,
   `0 < ehLogD < 2^(mx−my)`) are already present.

6. **The two measuring stages (`mzDescending`, `gQftMeasure`) cannot be given chainable rows in
   this grammar.**  A measuring gadget on a *superposition* input produces a mixture; no `Writer`
   denotes one, `creg` gives a deterministic value only, and `SExpr` has no `conj`/`|·|²`, so the
   Born value of a coherent readout (`Pr[c = r] = |Σ_x α(x) ω(−x·r, 2^w)|²/2^w`) cannot be written
   as an `outcomes` bound.  Their transport has to be Lean-side: `HoareOutcomes.mzDescending_superposition`
   already does the accumulator measurement term by term; the readout needs a
   "semiclassical = ideal IQFT ⨾ measure" theorem plus the `ehProb` bridge (carried obligation (i)).

7. **Even with every row written, the rail has no rule to close the chain:** the coherent
   `gApproxModexp` row would have to be built from the basis rows of `gLoop1..gUnloop2` through a
   *measuring* body (every `lookupPP` release, every `mxDescending`, every vent is a measurement),
   which needs the frame rule + a vector-level reading of the pure branches
   (`the-spec-language-has-no-frame-rule`) — and the `≥ 1/8` outcomes column has no composition
   rule at all (`the-outcomes-column-had-no-composition-rule`: only the deterministic `= 1` shape).

8. ⚠ **The coherent modexp row is exactly the statement the three "misaimed vent" findings would
   falsify** (`GIDNEY25_FAITHFULNESS_GAP_MAP.md`; sites at `gLoop4Step`, `gLoop3`, `tailAfterPrimes`).
   A residual release phase `(−1)^{popcount(m ∧ T[addr])}` left on the data band is invisible to
   every basis row in the file and to the top `ensures`; it is visible ONLY to a `∀α .` row.
   Writing the row is therefore the first step that could *detect* the defect, not a step that
   assumes it away.

9. **Parse validation (§5): all four readers accept the draft** — `prog_env` (53 gadgets),
   `qparmspec_defs` (128 defines), `qparmspec_def` for `gApproxModexp`, `gPrimes`, `gOnePrime`,
   `gidney2025`; binders `[("α", none)]`, `qWidth = some (var "top")`, both state columns present.

---

## 1. The program, statement by statement

`program gidney2025[q: top, c: recTop]` has five statements (line 201 ff.).  For each: the row it
cites, what that row states, and the Lean theorem (if any) that proves the row from the body.
"basis" = `∀ v < 2^k . |v⟩ ↦ |f(v)⟩` rows; "coherent" = `∀α .` rows; "cleanup" = only `|0⟩ ↦ |0⟩`
bands named.

| # | statement | parsed row (`spec …`) | shape of the row | proved from its body? |
|---|---|---|---|---|
| 1 | `for 0 ≤ b < m: H(expBase+b)` | — (inline, no gadget) | — | generic band lemma `HoarePrepLoops.hband`; no `.prog` row to cite |
| 2 | `gApproxModexp(0) @ id()` | `spec gApproxModexp` | **basis, cleanup-only.** `assumes |0⟩` acc-rail1, dlog-rail1, addr, pp; `ensures |0⟩` dlog-rail1, addr, pp; `outcomes none`. Says NOTHING about acc, exp, mask, phases. | **No.** No `gApproxModexp_correct` anywhere. `OutcomesChain.callee_ensures_exist` only pins the parse. |
| 3 | `mzDescending(f+1, accBase+1, 3, <cb>)` | `spec mzDescending` | **basis, measuring.** `∀ x < 2^W . |x⟩_band ↦ |0⟩_band`, `outcomes Pr[c[cb,cb+W) = x] = 1`. | **Yes.** State row: `SemanticProof.mzDescending_correct`; outcomes: `MzOutcomes.mzDescending_outcomes`; universal/superposition transport: `HoareOutcomes.mzDescending_universal`, `mzDescending_superposition`, `mzDescending_local_assertions`, `mzDescending_universal_parsedCall`. |
| 4 | `gGradientPrep(gradBits, gradBase)` | `spec gGradientPrep` | **coherent output from `|0⟩`** (`Σ k . ω(−k, 2^g)/√2^g |k⟩`), `outcomes none`. | **Yes.** `Semantic/GradientPrep.gGradientPrep_correct`, `gGradientPrep_prepared_parsedCall`; loop rules `HoarePrepLoops.hband_rotations`. |
| 5a | `gQftMeasure(expBase, mx, gradBase, gradBits, <cb>)` | `spec gQftMeasure` | **basis input, measuring, NO `ensures`.** `∀ x < 2^w . ∀ r < 2^w . assumes |x⟩_q[base,base+w)`, `outcomes Pr[c[cb,cb+w) = r] = 1/2^w`. | **State row is FALSE by construction** (`OutcomesChain.gQftMeasure_state_row_is_refutable`, `HoareRequirements.qft_block_requires_empty_input`). **Outcomes row: not proved** (open, per `the-outcomes-column-had-no-composition-rule`). |
| 5b | `gQftMeasure(expBase+mx, my, …)` | same row | same | same |

**Under statement 2** (all reachable from `gApproxModexp`; ✅ = a theorem proves the row from
the lowered body, ⬜ = row exists, no theorem, ❌ = no row):

| unit | row shape | theorem |
|---|---|---|
| `scatterBand` | coherent output from `|0⟩` (uniform mask on `maskBits` low acc bits) | ✅ `Semantic/ScatterBand.scatterBand_correct`, `scatterBand_prepared_parsedCall` |
| `gPrimes` | ❌ **no spec block** (spine hole) | — |
| `gOnePrime` | basis, cleanup-only (res, help, addr, pp `|0⟩ ↦ |0⟩`); `requires` carries the loop-2/loop-3 table laws | ⬜ |
| `gLoop1` | basis, computational: `|y⟩ ⊗ |x0⟩_dlog ↦ |y⟩ ⊗ |pyLoop1(P, mx, D, w1, W1, i, x0, y)⟩_dlog` (`∀ i < P+1`, covers the tail) | ⬜ (`LOOP1_PAPER_FAITHFUL_GAP.md`) |
| `gLoop2` / `gLoop2Step` | basis, computational (`pyLoop2` / `loop2Step`) | ✅ `Loop2RowCorrect.gLoop2_correct`, `gLoop2_row_at_the_lowered_call`; `Loop2StepRow.gLoop2Step_correct`; `HoareLoop2.parsed_prepared_contract` |
| `gLoop3` | basis, computational: `|dlog⟩ ↦ |dlog⟩ ⊗ |powMod(gpAt(i), dlog, pAt(i))⟩_res` | ⬜ |
| `gLoop3Step` | basis, cleanup (addr/pp preserved, help `|0⟩`) | ⬜ |
| `gLoop4` / `gLoop4Step` | basis, computational: `|acc⟩ ↦ |acc + Σ_j lookup4Val(w4, i, j, window_j(res))⟩` (unreduced sum, bounded by `trunc`) | ⬜ |
| `gUnloop3` / `gUnloop3Step` | basis, cleanup (res `↦ |0⟩`) | ⬜ |
| `gUnloop2` / `gUnloop2Step` | basis, computational inverse (`pyUnloop2`) | ✅ `Unloop2RowCorrect.gUnloop2_correct`, `Unloop2StepRow.gUnloop2Step_correct`; `Loop2Inverse.pyUnloop2_inverts_pyLoop2` |
| `tailAfterPrimes` | basis: `|y⟩ ⊗ |x0⟩_dlog ↦ |y⟩ ⊗ |0⟩_dlog` (the inlined `mzDescending` of dlog + vents) | ⬜ (vent misaimed — open finding, site 3) |
| `lookupPP` | coherent address/output family with fresh release records | `HoareLookupContract.parsed_call_contract`; the actual `gLoop1` lookup consumes its Block with a discharged guard |
| `powerProduct`, `maskedPhaseFlips` | transplanted byte-identical GE2021 rows | ✅ `GidneyEkera2021.Semantic.PowerProduct.powerProduct_correct`, `MaskedPhaseFlips.maskedPhaseFlips_correct`; identity pinned by `TransplantedLeafSpecs.*_matches_ge2021` |
| `mxDescending` | basis, measuring (`|x⟩ ↦ |0⟩`, `outcomes none`) | ✅ `SemanticProof.mxDescending_correct` |
| `ventCorrectAt` | basis with record binders (phase `(−1)^{popcount}`) | ✅ `Semantic/VentCorrect.ventCorrectAt_phase`, `HoareVent.semantic_row`, `parsed_bound_call_correct` |
| `gidneyModAddBack` | basis, computational | ✅ `ModAddBackRow.gidneyModAddBack_correct` |
| `cxCascade` | basis | ✅ `Semantic/CxCascade.cxCascade_correct` |
| `gidneyCompare` | basis | ⬜ |
| `powerProductRelease`, `gidneyModAddSub`, `gidneyModAddBackRec`, `accYSwapG`, `conditionalAddPNC`, `addConstNoCarry`, `prepConst`, `prepMaskedP`, `gidneyAddNoCarry`, `gidney{First,Interior,Last,Forward,ForwardProp,MeasReverse,Meas*Rev}`, `finalCxCascade`, `gUnloop3{HalfA,HalfB,Round,Rounds}`, `gQftStage` | ❌ no spec (24 holes) | leaf lemmas exist for some (`ConstAdders`, `AddConstIsAddition`, `PrepGadgets.g_prep*_lower`, `PPReleaseCell`) but no row to cite |

**Reading.**  Every row that is proved is a *basis* row on a *leaf or Loop-2* unit.  Nothing above
`gLoop2`/`gUnloop2` is proved; nothing at all is coherent below the top (except the two
`|0⟩`-input preparation rows).  The only row that *names the accumulator's content* is `gLoop4`'s,
and it is basis.  So the accumulator's content never reaches `gApproxModexp`'s row, and the mask's
superposition (`scatterBand`) never meets it.

---

## 2. What `spec gApproxModexp` would have to state

### 2.1 The residue register's computational content — the `define`s

All eight are built from existing defines; the first four are *what the rows already say*, folded
along the program:

```
# dlog register after `i` primes' gLoop1 trips (gUnloop2 inverts gLoop2, so gOnePrime(i)
# leaves the register at what its own gLoop1 wrote: Loop2Inverse.pyUnloop2_inverts_pyLoop2)
define dlogAfter(0, y)   = 0
define dlogAfter(i+1, y) = pyLoop1(P, mx, D, w1, W1, i, dlogAfter(i, y), y)
# spec gLoop3's ensures at the register value (gLoop2's mod-(p-1) compression is absorbed by
# the requires law powMod(gpAt(i), pAt(i)-1, pAt(i)) = 1 that spec gOnePrime already carries)
define resAt(i, y)       = powMod(gpAt(i), dlogAfter(i+1, y), pAt(i))
# spec gLoop4's ensures, as a function of the residue word
define accContrib(i, r)  = Σ j < W4 . lookup4Val(w4, i, j, (r >> j*w4) % 2^w4)
# the truncated CRT reconstruction after nP primes -- the paper's f~(e)
define approxResidue(nP, y) = Σ i < nP . accContrib(i, resAt(i, y))
```

`lookup4Val(wW, i, j, addr) = lk4(wW, wW, i, j, addr, L, N, 20)` already IS the CRT term
`((contribOf(L, pAt(i)) · 2^(j·wW+b) mod L) mod N) >> 20` summed over the set bits of `addr`, with
`contribOf(L, p) = (L/p)·(L/p)^{-1 mod p}` the CRT basis element.  So `approxResidue(P, y)` is
`Σ_i (res_i · U_i mod L mod N) >> 20`, term-truncated — exactly the paper's approximate residue
sum (each term reduced mod `N` separately, then truncated).  ★ Note `L = ∏_{i<6} pAt(i)` (checked:
`35597·44071·46103·53719·55819·65171 = 14133829451403530443738076891`) and `N = 765770679491`
(40 bits), so the tables encode ONE instance and `Mtrunc(N, 20) = 730295`.

The exact value and the deviation need names the file does not have:

```
params  NN, gG, hInvG, epsDev            # new header line (one `params` keyword per line!)
# y = x + 2^mx * yy (dAtEH splits the table at mx): g^x * h^-yy mod N
define ehExact(x, yy)    = (powMod(gG, x, NN) * powMod(hInvG, yy, NN)) % NN
# deviation modulo N>>20 -- the same truncation lookup4Val applies; multiples of N and the
# per-term truncation slack both land here
define residueDeviation(y) = bmodAbs(approxResidue(P, y) + Mtrunc(NN, 20)
                                       - ehExact(y % 2^mx, y >> mx) // 2^20, Mtrunc(NN, 20))
```

`hInvG` (= `h^{-1} mod N`) is a parameter rather than `modInv(h, N)` because `modInv(a, p) =
a^(p−2) mod p` is Fermat and `N` is composite.

Two width defines shrink the band expressions (the `c:` *headers* must stay literal — §9.3 forbids
a define in a header — but a `spec` may cite one):

```
define cWidthPrimes(nP) = nP*(W1*(2^w1 - w1 + 2*D - 2) + (D-cl)*(D+cl-2) + (2^(2*w3) - 2*w3 - 1
      + (W3a-2)*(W3b*(2^(2*w3) - 2*w3 + 3*ell) + ell + 1) + ell + 1) + W4*(2*(2^w4 - w4) + 5*f
      + 2^(w4 // 2) + 2^(w4 - w4 // 2) - w4) + ((W3a-2)*(2*W3b*(2*(2^(2*w3) - 2*w3 - 1) + 5*ell + 5
      + 2*(2^w3 - w3 - 1))) + 2*ell + 2 + 2*(2^w3 - w3 - 1)) + (D-cl)*(D+cl-2))
define cWidthApprox(nP) = cWidthPrimes(nP) + W1*(2^w1 - w1 + 2*D - 2) + D
                          + W1*(2^(w1 // 2) + 2^(w1 - w1 // 2) - w1 - 2)
```
(`cWidthPrimes(P)` is `gPrimes`'s `c:` band = `Σ measOnePrime(i)` MINUS `gLoop3`'s `(W3a−2)·W3b`
persistent fixup slots, which live in the separate `recBase` band; `cWidthApprox(P)` is
`gApproxModexp`'s `c:` band.)

### 2.2 The row (`∀α .` idiom, spectator slices as in GE2021's `gModExpIdealLoaded`)

```
spec gApproxModexp:
  ∀α .
  requires       0 < maskBits ∧ maskBits ≤ f + 1 ∧ 0 < W1 ∧ 2 ≤ w1 ∧ 2 ≤ D ∧ 0 < P
                 ∧ m ≤ W1*w1 ∧ W1*w1 < m + w1 ∧ offL1 = 0
                 ∧ 2 ≤ cl ∧ cl ≤ D ∧ m < 2^(D-cl) ∧ mx ≤ m ∧ 2 ≤ W3a ∧ ell ≤ W3b*w3 ∧ cl ≤ W3a*w3
                 ∧ 2 ≤ w4 ∧ 1 ≤ f ∧ ell + 1 ≤ W4*w4 ∧ 2 ≤ ell ∧ 0 < w3
                 # (c) the mask rides in the accumulator: no wrap at ANY mask value
                 ∧ 2^maskBits + P*W4*(Mtrunc(765770679491, 20) - 1) ≤ trunc ∧ trunc ≤ 2^f
                 ∧ expBase + m ≤ dlogBase ∧ dlogBase + 3*(D+2) ≤ accBase
                 ∧ accBase + 3*(f+2) ≤ resBase ∧ resBase + 3*(ell+2) ≤ helpBase
                 ∧ helpBase + 3*(ell+2) ≤ addrBase ∧ addrBase + 2*w3 ≤ ppBase
                 ∧ addrBase + w1 ≤ ppBase ∧ addrBase + w4 ≤ ppBase
                 ∧ ppBase + 2^w1 ≤ top ∧ ppBase + 2^(2*w3) ≤ top ∧ ppBase + 2^w4 ≤ top
                 ∧ top ≤ dim ∧ top ≤ cb                       # (d) record band above the data
                 ∧ cb + cWidthApprox(P) ≤ recBase
                 ∧ recBase + (W3a-2)*W3b + 2 ≤ recTop
                 ∧ recTop ≤ dim
                 # the per-prime table laws spec gOnePrime carries, lifted (the chain must
                 # discharge every callee's requires from here)
                 ∧ (∀ i < P . 2 ≤ pAt(i) ∧ pAt(i) - 1 < 2^cl ∧ pAt(i) ≤ 2^ell
                                ∧ Pmod[i] = pAt(i) ∧ Pm1[i] = pAt(i) - 1
                                ∧ powMod(gpAt(i), pAt(i) - 1, pAt(i)) = 1
                                ∧ (∀ x0 < (pAt(i) - 1) * 2^(D-cl) .
                                     pyLoop2(D, cl, pAt(i) - 1, x0) % 2^cl < 2^(W3a*w3))
                                ∧ (∀ x0 < (pAt(i) - 1) * 2^(D-cl) .
                                     pyLoop3(w3, W3a, W3b, i, pyLoop2(D, cl, pAt(i) - 1, x0) % 2^cl)
                                       = powMod(gpAt(i), x0, pAt(i))))
                 # provable table facts (telescoping of dAtEH/dPrevEH under m < 2^(D-cl)),
                 # carried as laws so the callee rows' binder ranges are met:
                 ∧ (∀ i < P . ∀ y < 2^m . dlogAfter(i+1, y) < (pAt(i) - 1) * 2^(D-cl))
                 ∧ (∀ y < 2^m . dlogAfter(P+1, y) = 0)
  assumes        {{ Σ z < 2^dim . (Σ y < 2^m . (Σ s < 2^maskBits . α(z + 2^dim*(y + 2^m*s)) * (
                      |z⟩_q[0, expBase)                                   # spectator (gradient etc.)
                      ⊗ |y⟩_q[expBase, expBase+m)                         # (a) the exponent word
                      ⊗ |z >> (expBase+m)⟩_q[expBase+m, dlogBase)         # spectator
                      ⊗ |0⟩_q[dlogBase, dlogBase+3*(D+2) : 3)             # dlog operand rail
                      ⊗ |0⟩_q[dlogBase+1, dlogBase+3*(D+2)+1 : 3)         # dlog data rail
                      ⊗ |0⟩_q[dlogBase+2, dlogBase+3*(D+2)+2 : 3)         # dlog helper rail
                      ⊗ |z >> (dlogBase+3*(D+2))⟩_q[dlogBase+3*(D+2), accBase)
                      ⊗ |0⟩_q[accBase, accBase+3*(f+2) : 3)               # acc operand rail
                      ⊗ |s⟩_q[accBase+1, accBase+3*maskBits+1 : 3)        # (b) the mask word
                      ⊗ |0⟩_q[accBase+3*maskBits+1, accBase+3*(f+2)+1 : 3)
                      ⊗ |0⟩_q[accBase+2, accBase+3*(f+2)+2 : 3)           # acc helper rail
                      ⊗ |z >> (accBase+3*(f+2))⟩_q[accBase+3*(f+2), resBase)
                      ⊗ |0⟩_q[resBase, helpBase) ⊗ |0⟩_q[helpBase, addrBase)
                      ⊗ |0⟩_q[addrBase, ppBase) ⊗ |0⟩_q[ppBase, top)
                      ⊗ |z >> top⟩_q[top, cb)
                      ⊗ |0⟩_q[cb, cb + cWidthApprox(P))                   # (d) fresh record band
                      ⊗ |z >> (cb + cWidthApprox(P))⟩_q[cb + cWidthApprox(P), recBase)
                      ⊗ |0⟩_q[recBase, recTop)                            # (d) persistent fixup band
                      ⊗ |z >> recTop⟩_q[recTop, dim) ))) }}
  ensures        {{ Σ z < 2^dim . (Σ y < 2^m . (Σ s < 2^maskBits . α(z + 2^dim*(y + 2^m*s)) * (
                      |z⟩_q[0, expBase)
                      ⊗ |y⟩_q[expBase, expBase+m)
                      ⊗ |z >> (expBase+m)⟩_q[expBase+m, dlogBase)
                      ⊗ |0⟩_q[dlogBase, dlogBase+3*(D+2) : 3)
                      ⊗ |0⟩_q[dlogBase+1, dlogBase+3*(D+2)+1 : 3)         # tail zeroes the dlog
                      ⊗ |0⟩_q[dlogBase+2, dlogBase+3*(D+2)+2 : 3)
                      ⊗ |z >> (dlogBase+3*(D+2))⟩_q[dlogBase+3*(D+2), accBase)
                      ⊗ |0⟩_q[accBase, accBase+3*(f+2) : 3)
                      ⊗ |s + approxResidue(P, y)⟩_q[accBase+1, accBase+3*(f+1)+1 : 3)   # (a)+(b)
                      ⊗ |0⟩_q[accBase+3*(f+1)+1]
                      ⊗ |0⟩_q[accBase+2, accBase+3*(f+2)+2 : 3)
                      ⊗ |z >> (accBase+3*(f+2))⟩_q[accBase+3*(f+2), resBase)
                      ⊗ |0⟩_q[resBase, helpBase) ⊗ |0⟩_q[helpBase, addrBase)
                      ⊗ |0⟩_q[addrBase, ppBase) ⊗ |0⟩_q[ppBase, top)
                      ⊗ |z >> top⟩_q[top, cb)
                      # the two record bands are UNNAMED here: a measuring unit leaves a mixture
                      # on them, and an unnamed wire is marginalised (satisfiesKetStab) -- this
                      # is the only way the grammar can say "the DATA is pure"
                      ⊗ |z >> (cb + cWidthApprox(P))⟩_q[cb + cWidthApprox(P), recBase)
                      ⊗ |z >> recTop⟩_q[recTop, dim) ))) }}
  outcomes       none
  resource       { toffoli: toffApprox(P), t: 7*toffApprox(P), rot: 0,
                   meas: measApprox(P), clifford: cliffApprox(P) }
```

**Clause-by-clause: circuit property or paper assumption?**

| clause | (a)(b)(c)(d) | nature | where it belongs |
|---|---|---|---|
| `|y⟩ ↦ |y⟩`, `|s⟩ ↦ |s + approxResidue(P, y)⟩` with the SAME `α` | (a)(b) | **provable circuit property** (linearity + the basis rows + the vent corrections cancelling every release phase) — ⚠ currently *unproved and possibly false* (misaimed vents) | the row |
| the `Σ s < 2^maskBits` family with bits `maskBits..f` at `|0⟩` | (b) | circuit property (`scatterBand` puts the mask on the low `maskBits` cells) | the row |
| `2^maskBits + P*W4*(Mtrunc−1) ≤ trunc`, `trunc ≤ 2^f` | (c) | parameter law — it is what makes `spec gLoop4`'s `acc0 + W4*(Mtrunc−1) < trunc` hold at EVERY mask value; ⚠ the artifact's top `requires` has only the `s = 0` case `P*W4*(…) < trunc` | `requires` (and the top `requires`) |
| `residueDeviation(y) ≤ epsDev` | (c) | **Assumption 1** (arXiv:2505.15917 §2.1): a paper assumption about the tables, NOT a circuit property; provable in principle for one instance by computation, but the paper does not prove it in general | top-level `requires` as a table law (§3); mirrored by `Assumption1_ModularDeviation` in Lean |
| `dlogAfter(P+1, y) = 0`, `dlogAfter(i+1, y) < (pAt(i)−1)·2^(D−cl)` | — | provable table facts (telescoping of `dAtEH`/`dPrevEH`; `m < 2^(D−cl)`) | `requires` for now; could be discharged Lean-side and dropped |
| `pyLoop3(…) = powMod(gpAt(i), x0, pAt(i))`, Fermat law | — | table laws already in `spec gOnePrime` | `requires` (lifted) |
| `|0⟩_q[cb, …)`, `|0⟩_q[recBase, recTop)`, `top ≤ cb` | (d) | fresh-record contract + record/data separation (`an-unguarded-record-base-makes-a-measuring-block-false`) | the row (`assumes`) + `requires` |
| Assumption 2, Coppersmith mod-`MP` | — | properties of the POST-MEASUREMENT distribution; no `ensures` can carry them | Lean hypotheses only (`PaperAssumptionLedger.masking`, `.coppersmith`) |

Two deliberate omissions.  (i) **No `within ||.|| <= e` budget on the `ensures`.**  The parser
carries that suffix (`Assertion.err`) but `specTriple` does not consume it, and Assumption 1 is
not a state-norm approximation — it is an exact statement about an integer the circuit computes
exactly.  The circuit's output IS `s + approxResidue(P, y)`; the *deviation* is a table property.
(ii) **No `Pmod[i]`/`Pm1[i]` in the ensures.**  `resAt` reads `pAt(i)` and the `requires`
identifies the arrays with it, as `spec gOnePrime` does.

### 2.3 The spine hole: `spec gPrimes` (same family; dlog left at `dlogAfter(P, y)`)

Identical `assumes`; `ensures` differs in two bands:
`|dlogAfter(P, y)⟩_q[dlogBase+1, dlogBase+3*(D+2)+1 : 3)` and
`|s + approxResidue(P, y)⟩_q[accBase+1, …)`, record band `cWidthPrimes(P)`, resources
`Σ i < P . toffOnePrime(i)` etc.  Full text in the draft (`spec gPrimes`, draft line ≈414).

### 2.4 `spec gOnePrime`, coherent (replacing the cleanup-only row)

Family `Σ z Σ y Σ a < trunc − W4*(Mtrunc(765770679491, 20) − 1) . α(z + 2^dim*(y + 2^m*a))`,
dlog `|dlogAfter(i, y)⟩ ↦ |dlogAfter(i+1, y)⟩`, acc `|a⟩ ↦ |a + accContrib(i, resAt(i, y))⟩`,
record band `cWidthPrimes(1)`; the accumulator family is bounded so `spec gLoop4`'s
`acc0 + W4*(Mtrunc−1) < trunc` is met at every term.  Full text in the draft (line ≈663).
⚠ The dlog input is history-dependent (`dlogAfter(i, y)`) rather than a free `x0` because
`gLoop2`'s binder range `x0 < modulus·2^(D−cl)` depends on `y` through `pyLoop1`; a free-`x0`
coherent row would need a family bound that is not expressible as a `Σ` bound.

---

## 3. What the top `requires` still lacks for `≥ 1/8` to be provable at all

Present already (the arithmetic hypotheses of
`Shor/EkeraHastad/NonzeroSuccess.eh_nonzero_good_event_ge_eighth (ℓ := my) (m := mx−my) (d := ehLogD)`):
`1 ≤ my`, `2 ≤ mx − my`, `0 < ehLogD`, `ehLogD < 2^(mx − my)`, `mx + my = m`.

Missing — proposed text (exact `.prog` syntax, validated in the draft, §5), to append after
`∧ top + cb + mx + (mx-1)*(gradBits-1) + my ≤ dim`:

```
                 # (a) the mask must not overflow the accumulator at any mask value
                 ∧ 2^maskBits + P*W4*(Mtrunc(765770679491, 20) - 1) ≤ trunc
                 # (b) the Ekera-Hastad instance: h = g^d mod N, and the parameter `ehLogD` IS d
                 ∧ 2 ≤ NN ∧ 0 < gG ∧ gG < NN ∧ 0 < hInvG ∧ hInvG < NN
                 ∧ (powMod(gG, ehLogD, NN) * hInvG) % NN = 1
                 # (c) the tables encode THIS instance: prime i's dlog rows are discrete logs of
                 #     g^(2^k) mod N and h^-(2^k) mod N to the base gpAt(i), modulo pAt(i)
                 ∧ (∀ i < P . ∀ k < mx . powMod(gpAt(i), dgAt(i, k), pAt(i)) = powMod(gG, 2^k, NN) % pAt(i))
                 ∧ (∀ i < P . ∀ k < my . powMod(gpAt(i), dhAt(i, k), pAt(i)) = powMod(hInvG, 2^k, NN) % pAt(i))
                 # (d) the CRT reconstruction identity: the product of the primes exceeds N^m
                 ∧ NN^m < 14133829451403530443738076891
                 # (e) ASSUMPTION 1: the truncated reconstruction is within epsDev of the exact
                 #     residue at EVERY exponent word (a paper assumption carried as a table law)
                 ∧ (∀ y < 2^m . residueDeviation(y) ≤ epsDev)
                 # (f) the order guard the good-pair analysis needs
                 ∧ (∀ j < 2^(mx - my) . 0 < j → powMod(gG, j, NN) ≠ 1)
```

Why each is needed, and what it is:

* **(a)** without it `spec gLoop4`'s own `requires` fails at the last prime for a large mask
  value, so no chain can instantiate that row — the artifact currently states only the `s = 0`
  case.  Parameter law; derivable from nothing else in the file.
* **(b)** `ehLogD` is a free parameter today: NOTHING ties it to the tables.  The `outcomes`
  predicate is therefore about an arbitrary `d`, and the row is unprovable for want of a
  relation, not for want of a proof.  Requires the new `params NN, gG, hInvG`.
* **(c)** the `dgRow*/dhRow*` literals must be the discrete logs of *this* `g`/`h`; otherwise
  `approxResidue` reconstructs some function of `y` unrelated to `g^x h^{-yy}`.  Instance law,
  checkable by computation for the shipped tables; an assumption for any other instance.
* **(d)** `∏ p_i > N^m` is what makes `Σ_i res_i·U_i mod L` the integer
  `∏_k (g^{2^k} mod N)^{y_k}` rather than its residue — the CFS reconstruction identity (README:
  "a findable prime set with ∏P ≥ N^m").  Arithmetic law about the parameter point; not provable
  from the file, since `m` is free.
* **(e)** Assumption 1 proper.  ⚠ A paper assumption; the `bmodAbs(…, Mtrunc(NN, 20))` form
  absorbs both the ≤ `P·W4·w4` units of per-term truncation slack and the multiples of `N` the
  per-term `mod N` leaves, which is what the paper's `ε` covers.
* **(f)** the `NonzeroSuccess` route assumes the ideal EH distribution; for the ideal distribution
  to be the *circuit's*, `g` must have no period below the `2^(mx−my)` window.  Expressed without
  an order define as "no nontrivial exponent below the window is trivial for `g`".

Belongs in Lean, not in `requires`: **Assumption 2** and **Coppersmith** — both are statements
about the Born distribution of the readout (`PaperAssumptionLedger.masking`/`.coppersmith`), and
`requires` can only speak about parameters and tables.  The row `Pr[…] ≥ 1/8` is *stated* modulo
them exactly as `gidney2025_factors_N` states it.

---

## 4. The measuring gadgets: `mzDescending` and the two `gQftMeasure` readouts

| unit | measuring? | current row | transport a chain needs |
|---|---|---|---|
| `mzDescending(f+1, accBase+1, 3, cb)` | yes — `measure ↦ c[cb+k]; when c[cb+k]: X` per cell | basis: `∀ x < 2^W . |x⟩ ↦ |0⟩`, `Pr[c[cb, cb+W) = x] = 1` — PROVED (`mzDescending_correct`, `mzDescending_outcomes`) | **Its input is a superposition** (`Σ_{y,s} α |y⟩|s + approxResidue(P,y)⟩`), so the basis row does not apply and no `.prog` row CAN: the output is a mixture over the record word `mrec` of coherent states `Σ_{(y,s): s + approxResidue(P,y) = mrec} α(y,s)|y⟩`, which no `Writer` denotes and `creg` cannot condition on (a `∀ mrec` binder in `ensures` is refuted the way `gQftMeasure`'s old `|r⟩` was: orthogonal projectors ⇒ `ρ = 0`).  The transport is `HoareOutcomes.mzDescending_superposition` (term-by-term measurement retaining cross terms) — a Lean-level rule, stated on `mzChain`; `mzDescending_lower` ties it to the parsed call.  Locality: the cells touch `[accBase+1, accBase+3(f+1)+1 : 3)` and `c[cb, cb+f+1)` only; `hsep` (band ∩ record = ∅) is the row's own last `requires` conjunct. |
| the inlined `for b < D: measure (dlogBase+1+3b) ↦ c[…]` in `tailAfterPrimes` | yes | none (inline); `spec tailAfterPrimes` is basis with `ensures |0⟩_dlog` | same cell shape as `mzChain` (`Com.meas q (X s) cskip ⨾ meas s (X q)`); on the branch where the dlog is already `0` the outcome is deterministic, so `mzDescending_universal` (clean-record input ⇒ band reset) is the rule.  Needs a `rfl` pin that the inlined loop lowers to `mzChain dim (dlogBase+1) 3 cb' D`. |
| `gQftMeasure(expBase, mx, …)`, `gQftMeasure(expBase+mx, my, …)` | yes — semiclassical QFT: `H`, `measure`, classically-controlled `CX` kickback into the gradient register via `gidneyAddNoCarry`, per qubit | basis-input measuring row with NO `ensures` and `Pr[c[cb, cb+w) = r] = 1/2^w`; state row FALSE (`gQftMeasure_state_row_is_refutable`); outcomes row unproved and, on a basis input, insensitive to the QFT (the block's own docstring says so) | Three things, none available today: (1) **the gradient state must be in the `assumes`** — today `|x⟩_q[base, base+w)` alone pins the gradient band to `|0⟩` (`Assertion.toVec`), so the row describes the circuit acting on the WRONG ancilla; after `gGradientPrep` the band holds `Σ_k ω(−k, 2^g)|k⟩/√2^g`, and the adder-based kickback only works as a phase kickback because that state is an eigenstate of addition — a frame fact the row must state and the chain must transport (`gGradientPrep_correct` supplies the state; a "gradient band is an eigenstate, unchanged up to phase" lemma is missing); (2) **the Born value is unstatable**: on a coherent input `Σ_x β(x)|x⟩` the outcome distribution is `Pr[r] = |Σ_x β(x) ω(−x·wordRev(w, r), 2^w)|²/2^w`, and `SExpr` has `sqrt`, `ω`, `α(·)` but no `conj`/`|·|²` — a grammar gap; (3) **equivalence of the semiclassical circuit with `IQFT ⨾ measure`** is a theorem to write (GE2021's coherent `spec gIdealIQFT` is the unitary twin; here the measurement is interleaved, so the row can only be stated on the composite).  Locality: the first readout touches `[expBase, expBase+mx)`, `[gradBase, gradBase+3g)` and `c[cb, cb+mx+(mx−1)(g−1))`; the second `[expBase+mx, expBase+m)`, the same gradient band, and the next record band — the two share the gradient register, so the second needs the first's "gradient unchanged" frame fact, and both need the dlog/acc/scratch bands as spectators (they are `|0⟩` after `mzDescending`, which is what makes the marginal over `y` well defined). |

**The endgame the top row needs**, once those exist: the state after `mzDescending` is a mixture
over `mrec`; on each branch the exponent register holds `Σ_{y : s + approxResidue(P,y) = mrec} α|y⟩`
— the masked "coset" state.  `NonzeroSuccess.eh_nonzero_good_event_ge_eighth` gives `1/8` for the
*ideal* distribution `ehProb ℓ m d j k` (the paper's formula); the bridge from the circuit's Born
distribution to `ehProb` is carried obligation (i) (`twoRegOracleState`), and it is exactly where
Assumption 1 (deviation), Assumption 2 (mask) and Coppersmith (mod-`MP`) are spent.  None of that
is a `.prog` row; `FullSemanticCorrectness.gidney2025_factors_N` already states the arrow out.

---

## 5. Parse validation

Draft: `FormalRV/Audit/Gidney2025/Gidney2025.draft_contracts.prog` (2359 lines; the artifact
plus: one `params` line, ten `define`s, `spec gPrimes`, replaced `spec gApproxModexp` and
`spec gOnePrime`, six clauses appended to `spec gidney2025`'s `requires`).  Generated by
`scratchpad/make_draft.py`; probe `scratchpad/ProbeDraftContracts.lean`, run as
`LEAN_NUM_THREADS=2 lake env lean <probe>` from the repo root.

Readers exercised: `prog_env` (whole program rail), `qparmspec_defs`, and `qparmspec_def … for`
each of `gApproxModexp`, `gPrimes`, `gOnePrime`, `gidney2025`.  All accept; the probe's theorems
`dGadgets_count : dGadgets.length = 53 := rfl`, `units`, `binders` (`[("α", none)]` ×3),
`columns` (both state columns present, `qWidth ≠ none` ×4) and `defs_present` (all eight new
defines looked up) elaborate with no error.

Reader output (excerpt):

```
gApproxModexp binders = [("α", none)]
gApproxModexp qWidth  = some (FormalRV.QParamSpec.QParamSpec.SExpr.var "top")
gApproxModexp outcomes= FormalRV.QParamSpec.QParamSpec.Outcomes.none
gApproxModexp requires= SProp'.and (SProp'.cmp CmpOp.lt (SExpr.lit 0) (SExpr.var "maskBits")) (…)
gPrimes qWidth  = some (FormalRV.QParamSpec.QParamSpec.SExpr.var "top")
gOnePrime binders = [("α", none)]
gOnePrime ensures = some { ket := Ket.sum "z" (2^dim) (Ket.sum "y" (2^m) (Ket.sum "a" (trunc - …) …
defs: dlogAfter = some (["i", "y"], …)          # the i+1 arm; the 0 arm is a second entry
defs: residueDeviation = some (["y"], …)
defs: approxResidue = some (["nP", "y"], …)
defs: count = 128
[exited with code 0]
```
(the full `repr` of `assumes`/`ensures`/top `requires` is ~300 KB and is in
`scratchpad/probe_out.txt`).

Two syntax lessons from the iteration, for whoever writes the real block: (i) the family wrapper
`Σ z … (Σ y … (Σ s … α(…) * ( … )))` closes with THREE parens — one extra `)` makes the ket
parser report `writer must start |` on the whole body; (ii) a `spec` may cite a `define`
(`cWidthApprox(P)`) but the `gadget … [c: …]` header may not, so the header stays literal.

⚠ What §5 does NOT show: that any proposed row is TRUE of the circuit.  It shows the text is
well-formed and binds to the right units with the right binders and record base.

---

## 6. What closing the chain would take, in order

1. Write the eight `define`s and the four new `params` into the artifact (owner's call; ask).
2. Replace `spec gOnePrime`, add `spec gPrimes`, replace `spec gApproxModexp` with the coherent
   rows; extend the top `requires` by §3 (a)–(f).  `progc --check` will need the `.qppm`
   regenerated (`ensures` changes).
3. Prove the coherent `gOnePrime` row from the six basis rows — **blocked** on the rail: needs
   the frame rule + vector-level reading of pure branches through measuring callees
   (`MxStep`/`ofCallRW` cover the basis case only).  Until then, prove the two TABLE laws
   (`dlogAfter(P+1, y) = 0`, the range bound) Lean-side so they can leave `requires`.
4. `gPrimes` = loop over `gOnePrime`: a coherent loop rule (`SpecTripleLoop.loopChainKet` needs an
   exact density equation — obtainable from a coherent row only with the frame rule).
5. `gApproxModexp` = `scatterBand ⨾ gPrimes ⨾ tailAfterPrimes` (coherent seq; `tailAfterPrimes`
   needs its own coherent row, and its vent is an open finding).
6. `mzDescending_superposition` on the modexp `ensures`; then the readout: gradient-eigenstate
   frame lemma, semiclassical = ideal-IQFT lemma, Born bound via `ehProb` with Assumptions 1/2 and
   Coppersmith as hypotheses (`FullSemanticCorrectness` shape).  The `outcomes` `≥ 1/8` column has
   no composition rule; this step IS the composition rule for this paper.
# Continuation: actual leaf rows, 2026-09-07

`TransplantedLeafSpecs.Row` now proves reachable-definition coverage and closure for
`ppSpec`, `bit`, transports both leaf state rows with the existing `DefEnvCongr`, and
discharges `maskedPhaseFlips` from its established GE circuit proof. Its parsed-call
endpoint checks the Gidney2025 callee and ties `Tbar` to the same table used by the
specification. `HoareLeafContracts` discharges the actual `powerProduct` row and binds
it to the parsed call with explicit arguments; its guarded endpoint decodes the
three numeric conditions from the actual source `requires`.

These are prepared basis-row proofs, not coherent phase guarantees for the complete
arithmetic caller. The earlier claim that definition closure required changes to the
binding machinery was incorrect: unfolding the parsed binding, then using the
existing equation lemmas, closes it. No basic semantics or language change was needed.

The full top-level chain is still open. In the canonical `.prog`, `gApproxModexp`
does not specify the coherent accumulator value, `gPrimes` has no authored spec,
and `gQftMeasure` still has no `ensures`. The latter's basis-input uniform outcome
claim cannot identify its action on the program's coherent input. Leaf completion
must not be reported as closure of those program-level handoffs. The separate
`draft_contracts.prog` is not a proved substitute for the canonical source.
