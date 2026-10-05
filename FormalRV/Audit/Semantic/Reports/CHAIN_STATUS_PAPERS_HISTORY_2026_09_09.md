# Historical chain review

Archived on 2026-09-09. The dated statements below describe earlier source revisions. The [current status](CHAIN_STATUS_PAPERS.md) supersedes them for ongoing proof work.

# The chain, paper by paper — status register (2026-09-09)

**Current coherent-vent continuation, 2026-09-09:** The actual `ventCorrectAt` source row now specifies arbitrary coherent target amplitudes and explicit physical records. Its universal `Block` and `SemanticAt` are proved; the parsed cancellation interface consumes that source contract. A normalized regression rejects identity. Obsolete basis-only prepared source proofs were removed. **Fresh-source Audit.Hoare passed 4,505 jobs, exit 0**, after refreshing 27 readers; all 52 frozen hashes match. Gidney2025's full coherent outcome and complete recursive coverage/use remain open. See the [proof notes](../../DesignReview_2026_09_04/CoherentVent_2026_09_09.md) and [validation record](../../DesignReview_2026_09_04/FullChainValidation.json). Source coverage remains GE2021 33/0, CainXu 50/25 and Gidney2025 50/22. Older checkpoints follow.


**Historical complete-loop continuation, 2026-09-09:** The actual `gLoop1` source row now has a complete universal `Block` under every parsed `i/y/x0` binder. The source assumes establishes the full invariant; all five actual calls consume their contracts through `Triple.seq`, and `Triple.range` establishes the declared `pyLoop1` result and cleanup. The proof retains the whole exponent and future fresh records, handles the clipped last window, and proves actual body lowering. No callee-correctness or state-handoff premise remains in this row. **Audit.Hoare passed 4,503 jobs, exit 0**, in `g25-loop1-complete-final-aggregate-1.log`; all 46 frozen hashes match. Gidney2025's coherent outcome and complete recursive coverage/use remain open. See the [proof and review notes](../../DesignReview_2026_09_04/GidneyLoop1Invariant_2026_09_09.md) and [validation record](../../DesignReview_2026_09_04/FullChainValidation.json). Older checkpoints follow.

**Historical lookup/adder/readout continuation, 2026-09-09:** The unchanged `cxCascade` source row now has a universal coherent contract, including empty cascades. Both first-loop copy calls derive their admission from the parent guard. The actual **lookup → adder → readout** sequence consumes all three source contracts, establishes both state handoffs, and proves the intended arithmetic window update with clean operand/carry rails. The table equality is derived from `gLoop1.requires`. **Audit.Hoare passed 4,493 jobs, exit 0**, in `g25-loop1-lookup-chain-aggregate-1.log`; all 36 recorded hashes match. The complete five-call loop invariant, coherent prime/tail outcome and recursive coverage/use remain open. See the [proof and review notes](../../DesignReview_2026_09_04/GidneyLoop1Composition_2026_09_09.md) and [validation record](../../DesignReview_2026_09_04/FullChainValidation.json). Older checkpoints follow.

**Historical adder/readout-pair continuation, 2026-09-09:** The actual shifted adder and X-readout calls in `gLoop1` consume their parsed source contracts. Their adjacent-pair proof uses `Triple.seq`: the adder output and preserved fresh records establish readout's assumes; readout clears the operand rail while retaining the modular sum and clean carries. **Audit.Hoare passed 4,487 jobs, exit 0**, in `g25-loop1-framed-aggregate-1.log`. All 28 frozen code/source hashes match. No `.prog` source changed; its last fresh-source validation and source inventory remain applicable. The whole loop invariant, coherent phases across operand binders, Gidney2025 outcome and complete recursive coverage/use remain open. See the [proof and review notes](../../DesignReview_2026_09_04/GidneyLoop1Composition_2026_09_09.md) and [validation record](../../DesignReview_2026_09_04/FullChainValidation.json). Older checkpoints follow.

**Historical standalone-adder continuation, 2026-09-09:** `gidneyAddNoCarry` now has an explicit `.prog` arithmetic row and a universal parsed-call Hoare contract, with fresh physical records and clean carries required. The proof reuses the existing measured-adder arithmetic and mixture, and the shared Kraus support rule handles arbitrary caller matrices and spectators. The maintained lowering accepts arbitrary array environments. Its shifted use and full handoff inside `gLoop1` remain open, along with the coherent prime/tail, QFT and final success proof. **Fresh-source Audit.Hoare passed 4,482 jobs, exit 0**, in `g25-adder-final-aggregate-1.log`, after refreshing 27 source readers. All 17 frozen code/source hashes match. See `FullChainValidation.json` and `GidneyAdderContract_2026_09_09.md` in the design-review directory. Fresh source coverage is GE2021 33/0, CainXu 50/25, Gidney2025 50/22 (reachable gadgets / missing rows). No QPPM/compiler files were edited. Older checkpoints follow.

**Historical coherent-lookup continuation, 2026-09-09:** Gidney2025's general `lookupPP` has a coherent universal parsed-call Hoare contract, with fresh physical records explicit. Each executed `gLoop1` lookup derives its complete guard from the repaired parent guard and consumes this source contract. The loop's clean-input and table obligations are explicit in `.prog`; the full loop invariant and adder/readout handoffs remain open. **Audit.Hoare passed 4,480 jobs, exit 0**, in `g25-coherent-lookup-aggregate-5.log`. Source coverage at that checkpoint was GE2021 33/0, CainXu 50/25, Gidney2025 50/23 (reachable gadgets / missing rows). See `GidneyCoherentLookup_2026_09_09.md` in the design-review directory. Gidney2025's full outcome and complete recursive closure remained open.

**Historical standalone continuation, 2026-09-09:** Standalone `cxModExp` now has a universal parsed-call Hoare contract under its own unchanged source guard. It derives all layout, QCLA and table conditions, covers every amplitude and correlated spectator, and reuses the existing arithmetic channel. CainXu's final semantic endpoint consumes the standalone assertion theorem; its dependency gate checks this. The redundant `HoareModExpAdmission.lean` was removed. **Audit.Hoare passes 4,474 jobs, exit 0**, in `standalone-modexp-final-aggregate-1.log`. No `.prog` or `.qppm` file changed. Gidney2025's outcome implementation and complete recursive source coverage/use remain open. The fresh parser survey remains GE2021 33/0, CainXu 50/25, Gidney2025 50/23 (reachable gadgets / missing rows). See `StandaloneModExp_2026_09_09.md` and `FullChainValidation.json` in the design-review directory. All entries below are historical checkpoints.

**Historical phase continuation, 2026-09-09:** The original `maskedPhaseFlips` rows in all three `.prog` sources now quantify over arbitrary coherent amplitudes. Their universal parsed-call `Block` proofs share one implementation proof and derive spectator locality. A checked regression proves that the identity command violates the actual source contract. Six unused prepared-path wrappers and two unused imports were removed. **Audit.Hoare passes 4,475 jobs, exit 0**, in `phase-coherent-final-aggregate-3.log`, after refreshing all 68 reachable source readers. No QPPM file was edited. Gidney2025 outcome implementation, complete recursive coverage/consumption, and the broader standalone CainXu `cxModExp` row remain open. See `CoherentMaskedPhase_2026_09_09.md` and `FullChainValidation.json` in the design-review directory. All entries below are historical checkpoints.

**Historical universal-contract continuation, 2026-09-09:** General CainXu `cxLaRunwayAt` now has a checked universal guarded `Block`, with locality derived from the actual command and all numeric/table premises from the parsed source row. The `powerProduct` source rows in all three papers also have universal `Block` proofs sharing one existing pair-action proof. **Audit.Hoare passes 4,472 jobs, exit 0**, in `lookup-contract-final-aggregate-2.log`. No source or QPPM files changed. Gidney2025 outcome implementation, complete recursive coverage/composition, and phase-sensitive recursive interfaces remain open. See `UniversalLookupAndPowerProduct_2026_09_09.md` and `FullChainValidation.json` in the design-review directory. Older checkpoints follow.

**Historical source-row continuation, 2026-09-09:** The general multi-piece `cxLaRunwayAt` now has a checked coherent source-row theorem, `HoareLookupGeneralSource.parsed_prepared`, under every parsed amplitude binder. It derives all numeric/table premises from the actual `.prog` requires, composes the real calls, and accounts for every release record. This is guarded `PreparedAt`; the universal spectator-frame `Block` is still open. **Audit.Hoare passes 4,466 jobs, exit 0**, in `lookup-source-final-aggregate-1.log`. No source or QPPM files changed. Gidney2025 outcome implementation, recursive coverage/discharge, and the coherent relative-phase contract remain open. See `LookupSourceRow_2026_09_09.md` and `FullChainValidation.json` in the design-review directory. Older checkpoints follow.

**Historical continuation, 2026-09-09:** Three missing CainXu source rows were added: `powerProduct` and `maskedPhaseFlips` have explicit prepared-input Hoare adapters; `powerProductRelease` has a universal guarded Block. The general coherent runway and lookup implementations now compose actual child calls and retain all records. **Audit.Hoare passes 4,462 jobs, exit 0**, in `lookup-recursive-final-aggregate-2.log`, after the fresh source-reader rebuild. The complete general lookup source row is still open. The inherited basis phase row does not certify coherent relative phases. Checked source coverage is GE2021 33/0, CainXu 50/25, Gidney2025 50/23 (reachable gadgets / missing specs). Gidney2025 outcome implementation and complete recursive discharge remain open. See `LookupAndRecursive_2026_09_09.md` and `FullChainValidation.json` in the design-review directory. Previous checkpoints follow.

**Historical continuation, 2026-09-08:** CainXu's actual two-pass multiplication and full modular-exponentiation circuit now discharge the parsed `cxModExp` row for every amplitude instance at the canonical program call. `HoareSemanticDischarge.parsed_program_semantic` supplies all top-level callee implementations and proves the actual `.prog` semantic row, including cleanup and `Pr >= 1/16`, under the authored requirements and context/array bindings. No callee-correctness premise remains. The obsolete one-assumed-modexp endpoint was removed. **Audit.Hoare passes 4,455 jobs, exit 0**, in `cx-modexp-final-aggregate-1.log`. No `.prog` or `.qppm` files changed. General multiple-piece lookup and complete recursive contract coverage/discharge remain open; source holes remain GE2021 0, CainXu 28, Gidney2025 23. Gidney2025's full outcome implementation remains open. This program-context discharge is not a universal standalone `cxModExp` Block. See `DesignReview_2026_09_04/ModExpCompletion_2026_09_08.md` and `FullChainValidation.json`.

Previous checkpoints follow.

**Historical, 2026-09-08:** GE2021’s canonical semantic endpoint now supplies the coherent modexp contract as well as preparation, IQFT and exponent measurement, and derives its arithmetic call lowering. No callee-correctness assumption remains in that endpoint. The separate parsed residue-readout contract also passes its universal state/classical/probability proof and dirty-record regression. **Audit.Hoare passes 4,430 jobs, exit 0**, in `modexp-readout-aggregate-1.log`. Recursive coverage, CainXu modexp and Gidney2025’s full outcome chain remain open. See `DesignReview_2026_09_04/ModExpDischarge_2026_09_08.md`.

**Previous checkpoint, 2026-09-08:** The actual CainXu `cxExpMeasure` and GE2021 `gExpAllMeasure` source contracts are proved, including universal supported-state pre/post behavior and actual Born probability one. Their `.prog` assumes now require fresh physical records, and requires bounds those records; a checked dirty-record counterexample justifies the repair. Both maintained final endpoints supply preparation, IQFT and measurement and leave only their coherent modexp row as a circuit-correctness premise. GE also derives its IQFT call lowering. **Audit.Hoare passes 4,427 jobs, exit 0**, in `measurement-final-aggregate-2.log`. These endpoints retain structural pins and do not certify recursive gadget coverage; final work-register readout still uses locality, with its universal source contract pending. Gidney2025 retains its checked conditional prime chain, release row and clipped coherent tail-copy proof, but the full outcome chain, deferred phases, coherent tail, tables/ehLogD and success estimate remain open. See `DesignReview_2026_09_04/FullChain_2026_09_08.md` and `DesignReview_2026_09_04/MeasurementDischarge_2026_09_08.md`.

The entries below are historical checkpoints; their open/closed claims describe their dates.

**Historical continuation, 2026-09-08:** CainXu has a checked seven-stage prefix through exponent measurement, consuming the parsed preparation/modexp/IQFT/measurement rows and deriving guards, clean measurement inputs and every measured exponent-word probability. Gidney2025 now derives mask and gradient preparation admission from its top row. **Neither full outcome chain is closed; the half-gadget target remains unmet.** See `DesignReview_2026_09_04/TerminalHandoff_2026_09_08.md`. `Audit.Hoare` passes: 4,215 jobs.


**Historical continuation: Fourier reference handoff.** CainXu's actual six-statement
prefix now consumes preparation/modexp/IQFT contracts and reaches the existing
Fourier arithmetic reference density. The coherent output identity, window coverage,
and layout admission are proved from the parsed top guard. Its measurement row
also transports to the shared semantic interface. Terminal measurement/readout,
final probability, and recursive child closure remain open. Gidney2025's full
chain remains open. See `DesignReview_2026_09_04/FourierReference_2026_09_07.md`.

**2026-09-07 continuation:** CainXu now has a source-bound six-statement prefix
from the parsed all-zero input through IQFT, with complete preparation, modexp,
and IQFT caller admission. This includes both table clauses and keeps arbitrary
caller arrays. Gidney2025's source guard now includes its random mask budget,
with a checked no-wrap consequence and retained admissibility witness.
**Neither full outcome chain is closed.** Current detail and validation are in
`DesignReview_2026_09_04/ChainHandoffs_2026_09_07.md`; the older entries below are
historical snapshots.

**Historical continuation, 2026-09-07:** CainXu's parsed four-statement preparation
prefix now consumes all three preparation contracts and derives their call guards.
Its complete IQFT call guard is also proved and consumed by the modexp/IQFT pair.
These segments are not yet joined into a full outcome chain. Gidney2025 now has
coherent `gPrimes`/`gApproxModexp` rows, a corrected zero-to-uniform mask interface,
and a coherent deterministic measurement-basis QFT row. Their declaration does not
close the caller handoffs or final probability theorem. Both Fourier-call guards
now follow from the parsed top guard, including the full record bands and one
physical rebase (`HoareQftAdmission.both_preconditions_of_top`). Both requested full outcome
chains remain open. See [the current notes](../../DesignReview_2026_09_04/PreparationContracts_2026_09_07.md).
The current checked inventory is GE2021 33/0, CainXu 50/29, Gidney2025 50/24
(reachable gadgets / missing source specs). All entries below are earlier snapshots.

**Historical status, 2026-09-07, dependency-first continuation:** GE2021's
[`canonical_program_semantic_row_from_contracts_measured`](../../GidneyEkera2021/Semantic/Contracts/HoareContractChainMeasured.lean)
consumes parsed contracts at six of its seven gadget call sites: both coset preparations,
Hadamards, loaded modexp, coherent IQFT, and exponent measurement. The final `readout`
still uses locality. Caller guards and the final `Pr ≥ 1/16` are derived; recursive
composition inside these gadgets remains open. CainXu's parsed modexp/IQFT pair consumes
both rows; its complete outcome chain and Gidney2025's remain open. No new gadget
implementation proofs were attempted in this continuation.

The checked parsers now supply the recursive inventory, including `use` files:

| Canonical program | Reachable gadgets | Missing source specs |
|---|---:|---:|
| GE2021 | 33 | 0 |
| CainXu2026 | 50 | 29 |
| Gidney2025 | 50 | 25 |

Run `python scripts/surveys/survey_chain_graph.py --require-specs`; exit 1 currently reports
the source holes. These counts do not certify semantic composition. The former
regex-based "proved" and "blocking" classifications below are retired: they missed
included sources and could count a theorem's spec hypothesis as a proof. The latest
request requires recursive coverage, so stopping at an implementation-proved parent
does not satisfy it. See the [dependency notes](../../DesignReview_2026_09_04/ContractDependencies_2026_09_07.md).

The rest of this file is historical; its classifications and counts are not current.

**Status, 2026-09-06:** the repaired GE2021 `.prog` has a checked complete
parsed semantic row, including its nonzero good-pair bound, and a nonvacuous N=437
instance. See [`HoareSourceSemantic`](../../GidneyEkera2021/Semantic/ModExp/HoareSourceSemantic.lean),
[`HoareSourceWitness`](../../GidneyEkera2021/Semantic/ModExp/HoareSourceWitness.lean), and the
[current proof notes](../../DesignReview_2026_09_04/SemanticContinuation_2026_09_06.md).
This proves the actual source under its explicit supported-regime requirements;
it does not close every intermediate row or justify arbitrary substitutions using
older basis-only rows. Gidney2025 and CainXu2026 full program outcomes remain open.
The survey counts and open-obligation lists below are the September 3 snapshot,
not a current inventory. The conditional top-outcome wrappers remain conditional
even though GE2021 now has an independent source proof.

Companion to [`Vanilla/CHAIN_METHOD.md`](../../Vanilla/Semantic/Reports/CHAIN_METHOD.md) (the recipe).  This file says,
per lane, **how far the parsed rows can be chained toward the program's `outcomes` claim, and
what stops the chain**.  Regenerate the numbers with

    PYTHONIOENCODING=utf-8 python scripts/surveys/survey_chain_graph.py

which walks each `.prog` from its `program` block, marks every reachable gadget `proved:<thms>`
(a `qparmspec_def … for "<gadget>"` exists AND a `specTriple <Req>` theorem exists), `OPEN`
(the block exists, no theorem), or `NOSPEC` (**no `spec` block at all**), and lists the gadgets
the program never reaches.

## 0  The one structural fact

A chain link is "the caller's row FROM the callees' rows" (`CHAIN_METHOD.md` §0).  A gadget with
no `spec` block has no row, so **its callers can only be proved by unfolding its body** — that is
the legacy, un-chained situation the user's criterion forbids ("if any gadget spec is wrong the
final theorem must break": a gadget without a spec has nothing that can be wrong, and its caller's
proof cannot depend on it).  Therefore:

> A lane's top `outcomes` row is chainable **only if every gadget the chain must PASS THROUGH has
> a `spec` block.**  Vanilla: 26/26 — chained (links 1–8, gated).  The three papers: **holes.**

### ⚠ THE RAW `NOSPEC` COUNT OVERSTATES THE WORK BY 2–6× (measured 2026-09-03)

A NOSPEC gadget whose PARENT already has a proved row blocks **nothing**.  That parent is a
legitimate chain LEAF — the basis rail.  Its own proof inlines the spec-less callee, but the caller
*cites the parent's row*, so editing that row's spec still breaks the caller, which is the whole
criterion.  Only a hole the chain must physically descend through has nothing to cite.

Walk down from the `program` block, descending only through nodes whose row still has to be PROVED
(the program, OPEN rows, and NOSPEC nodes once they get a spec), and **STOP at any gadget with a
proved row**.  Every NOSPEC node met on that walk is BLOCKING.  Run it with

    PYTHONIOENCODING=utf-8 python scripts/survey_chain_blocking.py

| lane | NOSPEC (raw) | **BLOCKING** | non-blocking |
|---|---|---|---|
| GE2021 | 17 | **4** | 13 |
| CainXu2026 | 29 | **12** | 17 |
| Gidney2025 | 25 | **23** | 2 |

* **GE2021 (4):** `gMultiplicationRwLoaded`, `gIdealIQFTRead`, `ge2021UnlookPhaseup`,
  `powerProductRelease`.  ⚠ §4's claim that the 13 holes under `cosetPrepFromZero` "also need
  filling" is **WRONG** — `cosetPrepFromZero_correct` (`Semantic/CosetPrep.lean:132`) is a genuine
  row on the parsed `geCosetReq`, hence a usable chain leaf.
* **CainXu (12):** `cxMultiplication`, `cxIQFTRead`, `cxMultiplyAdd`, `cxLaAt`, `copyWindowTo`,
  `cxLaRunwayAt`, `unaryQROMSegCoh`, `cxUnlookup`, `cxPhaseFixup`, `powerProduct`,
  `maskedPhaseFlips`, `powerProductRelease`.  Rows 13–29 of §2's fill table are NON-blocking.
* **Gidney (23):** only `prepConst` and `addConstNoCarry` drop out.

Every existing `_correct` theorem for a gadget ABOVE a `NOSPEC` gadget was necessarily proved by
inlining (e.g. `qclaCarry_correct` unfolds `qclaPRounds/GRounds/CRounds`, which have no spec).
Those theorems are true, `#verify_clean`, and NOT chain links.

The three papers' top rows are currently **hypotheses** in
[`AllShorVersionsBornBound.lean`](../Shared/Composition/AllShorVersionsBornBound.lean) (`hrow : specOutcomesOf cxTopReq …`
etc.) and [`ShorSucceedsWithBoundedProbability.lean`](../Shared/Composition/ShorSucceedsWithBoundedProbability.lean).
They are consumed, not proved. The redundant `SpecSatImpliesShorFactors` wrapper was removed;
the maintained source composition target is [`Hoare.lean`](../Shared/Composition/Hoare.lean).

## 1  Vanilla (`Vanilla/Shor.prog`) — CHAINED

| reachable | NOSPEC | OPEN | unreachable |
|---|---|---|---|
| 26 / 26 | 0 | 0 | 0 |

Links 1–8 in `Vanilla/Chain*.lean`; top theorems `Chain.shor_correct_via_chain` (state row) and
`ChainOutcomes.vanillaShor_outcomes_via_chain_at_blockCtx` (`outcomes` row); both gated in
[`Vanilla/ChainGate.lean`](Vanilla/ChainGate.lean) with positive AND negative citation lists.

Verified in-tree 2026-09-03: `lake build FormalRV.Audit.Vanilla.ChainGate` — **both gates ACCEPT**
(16 cited / 12 avoided, and 25 / 15).  The lane was then rebuilt through the extracted rail
`QParamSpec/GateLocality.lean` and both gates still ACCEPT.

## 2  CainXu2026 (`CainXu2026/CainXu2026.prog`) — 29 HOLES, 3 OPEN

> **2026-09-07 — the three OPEN rows were REPAIRED at the source, not proved.**  `spec cainxu2026`
> now carries the GE2021 modular-arithmetic contract (`g`/`gInv`, the `T` law `geTableValue`, the
> `Tbar` law `gePhaseWord`, the large-order guard, the `1024·K ≤ 2^cm` padding budget, the two
> factor-root clauses, `gSep = bits ∧ pieceLen = bits`) and its bound is `≥ 1/16`; `spec cxModExp`
> is the coherent `∀α .` exact-recurrence row (`geModState`, with the extra `ancZone` scratch
> band); `spec cxIQFT` is GE2021's coherent `gIdealIQFT` row verbatim (`rfl`-equal).  The table
> below predates that repair.  What a contract chain still needs, row by row, is in
> [`CainXu2026/CONTRACT_CHAIN_GAP_MAP.md`](../../CainXu2026/Semantic/Reports/CONTRACT_CHAIN_GAP_MAP.md).

| reachable | NOSPEC | OPEN | unreachable |
|---|---|---|---|
| 51 / 64 | 29 | 3 | 13 |

Program calls: `cosetPrepFromZero` ✓ · `hadamards` ✓ · `cxModExp` OPEN · `cxIQFT` OPEN ·
`cxExpMeasure` ✓.

**The path from the program to the deepest proved row, and where it breaks:**

    cainxu2026 (OPEN)
    └─ cxModExp (OPEN)
       └─ cxMultiplication   NOSPEC
          └─ cxMultiplyAdd   NOSPEC
             └─ cxLaAt       NOSPEC   ← copyWindowTo NOSPEC (has a spec in GE2021)
                └─ cxLaRunwayAt NOSPEC
                   ├─ unaryQROMSegCoh NOSPEC (has a spec in GE2021)
                   ├─ qclaRunwayAddC  ✓ proved  ← qclaPieceAddC ✓ ← qclaInPlace ✓ ← {qclaInitG, qclaInitP, qclaCarry, qclaSumIn, qclaNotB, qclaComputeInv} ✓
                   └─ cxUnlookup NOSPEC ← cxPhaseFixup NOSPEC ← {powerProduct, maskedPhaseFlips} NOSPEC (both have specs in 70/60)
    cxIQFT (OPEN) ← cxIQFTRead NOSPEC

**Holes, in fill order (root-first — each fill makes the link above it statable):**

| # | gadget | callees | a spec text already exists in |
|---|---|---|---|
| 1 | `cxIQFTRead` | leaf | — |
| 2 | `cxMultiplication` | `cxMultiplyAdd` | — (`gMultiplicationRwLoaded` in 60 is its twin, also NOSPEC) |
| 3 | `cxMultiplyAdd` | `cxLaAt` | — |
| 4 | `cxLaAt` | `copyWindowTo`, `cxLaRunwayAt` | — |
| 5 | `copyWindowTo` | leaf | **GE2021** |
| 6 | `cxLaRunwayAt` | `unaryQROMSegCoh`, `qclaRunwayAddC`, `cxUnlookup` | — |
| 7 | `unaryQROMSegCoh` | self-recursive | **GE2021** |
| 8 | `cxUnlookup` | `cxPhaseFixup`, `powerProductRelease` | — |
| 9 | `cxPhaseFixup` | `powerProduct`, `maskedPhaseFlips` | — |
| 10 | `powerProduct` | leaf | **Gidney2025, GE2021** |
| 11 | `maskedPhaseFlips` | leaf | **Gidney2025, GE2021** |
| 12 | `powerProductRelease` | leaf | — (NOSPEC in all three) |
| 13 | `cxCascade` | leaf | **Gidney2025** |
| 14 | `accYSwapG` | `cxCascade` | — (NOSPEC in all three) |
| 15–20 | `addConstInto`, `ctrlAddConst`, `mulAccConst`, `mulAccConstLow`, `relocMajChain`, `relocUmaChainRev` | under `cosetPrepFromZero` (the program's FIRST call, proved by inlining them) | — |
| 21–29 | `qclaPRounds`, `qclaGRounds`, `qclaCRounds`, `qclaPRoundsInv`, `qclaCRoundsInv`, `qclaGRoundsInv`, `qclaPLevel`, `qclaGLevel`, `qclaCLevel` | (under `qclaCarry`/`qclaCarryInv`, which are proved by inlining them) | — |

**Chainable today (every callee spec'd AND proved) — the `qcla` ladder:**

| link | caller | callees | rule | status |
|---|---|---|---|---|
| **CX-1** | `qclaComputeInv` | `qclaCarryInv` ⨾ `qclaInitP` ⨾ `qclaInitG` | `CellStep.seq` ×2 over 3 × `CellStep.ofRow` | ✅ **CLOSED** — `Semantic/ChainQcla.lean`, gated in `ChainQclaGate.lean` |
| **CX-2** | `qclaInPlace` | ⚠ **EIGHT** statements, not six: `qclaInitG(n−1)` ⨾ `qclaInitP(n)` ⨾ `qclaCarry(n−1)` ⨾ `qclaSumIn(n−1)` ⨾ `qclaNotB(n−1)` ⨾ `qclaInitP(n−2)` ⨾ `qclaComputeInv(n−1)` ⨾ `qclaNotB(n−1)` | `CellStep.seq` ×7 over 8 × `CellStep.ofRow` (trip 7 cites CX-1) | ✅ **CLOSED** — `Semantic/ChainInPlace.lean` (51 `#verify_clean`), gated in `ChainInPlaceGate.lean` (27 cited / 9 avoided) |
| **CX-3** | `qclaPieceAddC` | `qclaInPlace` | `CellStep.ofRow` — ONE call | ✅ **CLOSED** — `Semantic/ChainPiece.lean`, gated in `ChainPieceGate.lean` (16 cited / 4 avoided since it switched to CX-2's twin) |
| **CX-4** | `qclaRunwayAddC` | `qclaPieceAddC` | `CellStep.range` + `CellStep.ofFrame` (the off-trips) + `CellStep.ofRow` at trip `p` | ✅ **CLOSED** — `Semantic/ChainRunway.lean` (12 `#verify_clean`), gated in `ChainRunwayGate.lean` (23 cited / 6 avoided) |

Above CX-4 the graph is NOSPEC (`cxLaRunwayAt`).  The legacy proofs of these four rows
(`Semantic/QclaCarry.lean`, `QclaPiece.lean`, `QclaRunway.lean`) are all
`specTriple_of_basis_relabel` on the whole unfolded gate — none cites a callee row.

### ✅ THE `qcla` LADDER IS CLOSED AND GATED FOUR LEVELS DEEP (2026-09-03)

`lake build FormalRV.Audit.CainXu2026.SemanticProof` — 3753 jobs, exit 0, **all four gates ACCEPT**
(CX-1 15/5, CX-2 27/9, CX-3 16/4, CX-4 23/6) and all four `#chain_gate_rejects` self-tests fire.

    qclaRunwayAddC → qclaPieceAddC → qclaInPlace → {qclaInitG, qclaInitP, qclaCarry,
                                                    qclaSumIn, qclaNotB, qclaComputeInv}
                                                 → {qclaCarryInv, qclaInitP, qclaInitG}

⚠⚠ **CX-2 WAS INERT UNTIL `ChainPiece` SWITCHED TO IT.**  Proving `qclaInPlace_correct_via_chain`
(statement-identical, 296/296 tokens, no extra hypothesis) added ZERO depth while
`ChainPiece.lean:313` still read `qclaInPlace_correct`.  The ONE-identifier swap is what carries
the chain down, and it **breaks every gate above** — both `ChainPieceGate` and `ChainRunwayGate`
CITED `qclaInPlace_correct` as "the leaf row", and after the swap it (and `inPlaceGate_action`)
leave the closure entirely, moving to `avoids`.  Re-pin with `#deps_of`, and fix the gate files'
PROSE too: `ChainRunwayGate`'s docstring argued the opposite case at length.

The payoff is the criterion itself: editing the `spec { … }` text of ANY of
`qclaInitG` / `qclaInitP` / `qclaCarry` / `qclaSumIn` / `qclaNotB` / `qclaComputeInv` in
`CainXu2026.prog` now breaks `qclaRunwayAddC_from_chain`, four levels up.

### CX-1, and what it cost (2026-09-03)

`qclaComputeInv_from_chain` is statement-identical to `qclaComputeInv_correct` and proved from the
three callees' parsed rows.  Three general facts had to exist first, and all three are now on the
rail (`QParamSpec/GateLocality.lean`), not in this lane:

1. **`gIn` / `WindowLocal.ofGIn`** — the union-of-intervals window.  It was example-named inside
   `Audit/Vanilla/ChainModMulMCP.lean`; that file now imports it.
2. **`gateCom_ascGate_eq_foldl`** — ⚠ *a lowered `for` is written in TWO shapes and nothing said
   they were equal.*  `qclaInitP_correct` / `qclaInitG_correct` state their circuits as a `Com`
   FOLD; `qclaComputeInv_lower` produces a `Gate` TREE.  Without this bridge the row and its
   caller's circuit are different terms and `specTriple_meets` does not apply at all.  This, not
   any mathematics, is why the lane had never been chained.
3. **`CellStep.ofRow`** — `ofCallCells` with the window fixed to the wires of `Lpre`, so `hW`
   disappears: a callee's footprint IS what its `assumes` names.

And one lane-local fact: **a paper gate's `gIn` is its `_wellTyped` proof with `< dim` abstracted
to `P`** — same index arithmetic (`pBlock_lt_n`, `qz_target_fits`), minus the distinctness
bullets.  `Semantic/QclaLocality.lean` does that for all five carry-tree level families;
`carryInvGate_local` is what lets `qclaComputeInv`'s fourth band (`qa`) ride across the uncompute.

### CX-3, and the one rule it needed (2026-09-03)

`qclaPieceAddC_from_chain` is statement-identical to `qclaPieceAddC_correct` and proved from the
`qclaInPlace` row.  The body is ONE call, so the link is a single `CellStep.ofRow` — the simplest
instance of the rule, and the one to read first.  Three things are not trivial:

* ⚠ **the role swap** — `accBase` is the adder's `qb` (it receives the sum), `addBase` its `qa`,
  so the caller's `(x+y)` is the callee's `(u+v)` with `u := y`, `v := x`, and `Nat.add_comm` is
  load-bearing;
* ⚠ **the ancilla band splits** — the caller names one `2n+1`-wide zero band, the callee names two
  (`q[qz, qz+n+1)` and `q[qx, qx+n)`).  `CellStep.ofRow` asks only about MEMBERSHIP, so no list is
  equated with another, but the index bookkeeping is real;
* `hloc` is `inPlaceGate_local` — even with no frame at all, the rule needs it.

⚠ The gate's second self-test records the same defect as CX-1's: **`qclaPieceAddC_correct` does not
cite `cxInPlaceReq`.**  Rewrite `qclaInPlace`'s `ensures` in the artifact and the legacy theorem
still goes through.

### CX-2 — the arithmetic is already in the tree; the link is not

`qclaInPlace` is Draper's in-place adder, and its eight stages are

    A=u P=v Z=0 X=0
      1 qclaInitG(n−1)  ─▶ Z = 2·(u∧v) below n−1
      2 qclaInitP(n)    ─▶ P = u⊕v
      3 qclaCarry(n−1)  ─▶ Z_j = carry_j(u,v)
      4 qclaSumIn(n−1)  ─▶ P = s := (u+v) % 2^n        ← THE ANSWER IS ALREADY HERE
      5 qclaNotB(n−1)   ─▶ P = ¬s below n−1  (`ipW`)
      6 qclaInitP(n−2)  ─▶ P_i = ¬s_i ⊕ u_i  for 1 ≤ i ≤ n−2
      7 qclaComputeInv(n−1) ─▶ Z = 0, P = ¬s          ← CITES CX-1
      8 qclaNotB(n−1)   ─▶ P = s

⭐ Stages 5–8 exist only to clear `qz`, and they must do it WITHOUT `v`, which stage 4 overwrote.
That is possible because **the carry cannot tell `v` from `¬s`** — `carryAtB_congr_of_compl_sum`
(`Basis/CarryTreeBasis.lean` §7), already proved.  `ipW` / `testBit_ipW` / `testBit_ipW_ipW`
(`QclaCarry` §45) are the width bookkeeping, also already proved.

⚠ THE LEGACY PROOF'S OWN COMMENT SAYS STAGE 7 "CANNOT BE TRACKED BAND BY BAND", because
`computeInvGate` was known only through `computeInv_cancels`, an equality of WHOLE STATES.  **That
is no longer true**: `qclaComputeInv_from_chain` (CX-1) gives the band-level row, so the chained
proof can track stage 7 exactly like the other seven.  The link is ~8 × `CellStep.ofRow` plus two
new callee writers (`qclaSumIn`, `qclaNotB`); every locality lemma it needs is in `QclaLocality`.

### CX-4 is now unblocked, not written

The loop over pieces needs the off-trips to be the IDENTITY on piece `p`'s cells, and
`CellStep.ofCall` cannot say that — its `hW` asks the callee's window to sit INSIDE the wires of
`Lpre`, the exact opposite of what holds.  `CellStep.ofFrame` / `ofFrameGate`
(`QParamSpec/GateLocality.lean` §5) is the missing rule and now exists: only the FRAME half of
`WindowLocal` is used, so a call that misses the cells entirely is the identity on them.

The three arithmetic joins are `bitWord_cPG_cmp` (`cWordPG(n,p,g) = carryWord(n,u,v)` at
`p = cmpP n u v`, `g = cmpG u v`), `initP_cancels`, and `initG_clears`.  ⚠ Both off-by-ones —
wire `qb` (the `qclaInitP` call starts at index 1) and wire `qz` (the `qclaInitG` band is
`q[qz+1, …)`) — are load-bearing: `cmpP_bit_zero` and `testBit_two_mul_zero` are what make the
untouched wires already hold the right bit, and dropping either breaks `hpostF`.

**Unreachable (13):** `qclaSumOut, qclaCompute, qclaOutOfPlace, qclaFanout, qclaFanoutInv,
qclaMask, qclaCtrlInPlace, qclaInPlaceStd, qclaOutOfPlaceStd, qclaCtrlInPlaceStd, qclaPieceAdd,
qclaRunwayAdd, mulInPlaceConst` — proved or not, they contribute nothing to the program's row.

## 3  Gidney2025 (`Gidney2025/Gidney2025.prog`) — 25 HOLES, 14 OPEN

| reachable | NOSPEC | OPEN | unreachable |
|---|---|---|---|
| 51 / 54 | 25 | 14 | 3 |

Program calls: `gApproxModexp` OPEN · `mzDescending` ✓ · `gGradientPrep` ✓ · `gQftMeasure` OPEN
(no `ensures`).

**Where it breaks:**

    gidney2025 (OPEN)
    ├─ gApproxModexp (OPEN) ← scatterBand ✓, gPrimes NOSPEC, tailAfterPrimes OPEN
    │    gPrimes NOSPEC ← gOnePrime OPEN ← gLoop1 OPEN, gLoop2 ✓, gLoop3 OPEN, gLoop4 OPEN, gUnloop3 OPEN, gUnloop2 ✓
    │      gLoop2 ✓ ← gLoop2Step ✓ (a loop over a proved step: chainable by `CellStep.range`)
    │      gLoop3Step/gLoop4Step/gUnloop3Step OPEN ← gidneyModAddSub NOSPEC ← gidneyAddNoCarry NOSPEC ← {gidneyForwardProp, finalCxCascade, gidneyMeas*Rev} NOSPEC
    └─ gQftMeasure (OPEN, no ensures) ← gQftStage NOSPEC, gidneyAddNoCarry NOSPEC

**Holes in fill order:** `gPrimes` → `gidneyAddNoCarry` (→ `gidneyForwardProp` → `gidneyInterior`,
`gidneyFirst`; `finalCxCascade`; `gidneyMeasInteriorRev`, `gidneyMeasFirstRev`) → `gidneyModAddSub`
→ `conditionalAddPNC` (→ `prepMaskedP`) → `gidneyModAddBackRec` → `addConstNoCarry` (→ `prepConst`)
→ `gidneyForward`/`gidneyMeasReverse` (→ `gidneyLast`, `gidneyMeasLastRev`) under `gidneyCompare`
→ `gUnloop3Rounds` → `gUnloop3Round` → `gUnloop3HalfA/B` → `gQftStage` → `accYSwapG` →
`powerProductRelease`.  The `gidneyAddNoCarry` family is the carry-free adder the memory calls "the
one gap" — 8 of the 25 holes are there.

**OPEN rows (14):** `gidney2025, gApproxModexp, gQftMeasure, tailAfterPrimes, gOnePrime, gLoop1,
cxCascade, gLoop3, gLoop4, gUnloop3, gLoop3Step, gLoop4Step, gidneyCompare, gUnloop3Step`.

**Chainable today:** `gLoop2 ← gLoop2Step` and `gUnloop2 ← gUnloop2Step` by `CellStep.range` +
`CellStep.ofCallCells` (link 4's recipe).  Nothing above them is.

**Unreachable (3):** `gidneyModAddBack, gidneyAddMeasured, addConstMeasured`.

## 4  GE2021 (`GidneyEkera2021/GE2021.prog`) — ✅ **0 BLOCKING HOLES**, 11 OPEN

| reachable | NOSPEC | **BLOCKING** | OPEN | unreachable |
|---|---|---|---|---|
| 34 / 36 | 13 | **0** | 11 | 2 |

### ✅ THE FOUR BLOCKING HOLES WERE FILLED (2026-09-04, owner-approved)

`powerProductRelease`, `ge2021UnlookPhaseup`, `gIdealIQFTRead`, `gMultiplicationRwLoaded` now carry
`spec` blocks, and `ctrl < cb` (ladder A) was added to `gModExpIdealLoaded`,
`gMultiplyAddRwLoaded`, `gLaRwAtLoaded`, `gLaRunwayAt`.  **Every gadget the chain must pass through
now has a row to cite**; the 13 remaining NOSPEC gadgets all sit under `cosetPrepFromZero` /
`mulFromLowConst` / `relocAdder`, whose rows are proved and are legitimate chain leaves.

Evidence, all re-run after the edit:
* three of the four blocks have their semantic ROW PROVED against the real circuit
  (`powerProductRelease`, `ge2021UnlookPhaseup`, `gIdealIQFTRead`; axioms `[propext,
  Classical.choice, Quot.sound]`); `gMultiplicationRwLoaded` has a proved CONDITIONAL link plus a
  proved `entailsCaller` (its callee's row is still OPEN).
* `progc --check` → **22 byte-identical, 0 differ, 0 refused**, matching the pre-edit baseline.
  ⚠ `GE2021.qppm` HAD to be regenerated (`progc --write --force GE2021`): it carries the
  spec columns, and the old one recorded `gIdealIQFTRead`'s `ensures` as literally `unspecified`.
  `qppmc lower` reports `.qec` and `.sysprog` **UNCHANGED** — those layers carry schedule and
  resources, not spec text.
* the CI python checks are unchanged (the three that fail — `check_one_grammar`,
  `check_prog_no_dup_gadget`, `check_spec_one_home` — failed identically BEFORE the edit).

**What is left is 11 OPEN rows — the links themselves**, bottom-up:
`powerProductRelease`, `ge2021UnlookPhaseup` → `ge2021Unlookup` → `gLaRunwayAt` → `gLaRwAtLoaded`
→ `gMultiplyAddRwLoaded` → `gMultiplicationRwLoaded` → `gModExpIdealLoaded`; and
`gIdealIQFTRead` → `gIdealIQFT`; then `ge2021Ideal` and its `outcomes` row.

⚠⚠ **BUT SEE THE VACUITY FINDING BELOW** — `unaryQROMSegCoh` and `ge2021Unlookup` have
UNSATISFIABLE `requires` at the program's instantiation, so `gLaRunwayAt` cannot yet be chained
through them.  Filling the holes removed the SPEC-GRAPH obstruction; the vacuity obstruction is
separate and needs the `ge2021Ideal` header change.

Program calls: `cosetPrepFromZero` ✓ · `hadamards` ✓ · `gModExpIdealLoaded` OPEN · `gIdealIQFT`
OPEN · `gExpAllMeasure` ✓ · `readout` ✓.

**Where it breaks:**

    ge2021Ideal (OPEN)
    ├─ gModExpIdealLoaded (OPEN)
    │  └─ gMultiplicationRwLoaded NOSPEC
    │     └─ gMultiplyAddRwLoaded OPEN
    │        └─ gLaRwAtLoaded OPEN ← copyWindowTo ✓, gLaRunwayAt OPEN
    │           gLaRunwayAt OPEN ← unaryQROMSegCoh ✓, gRunwayAdd ✓, ge2021Unlookup OPEN
    │             ge2021Unlookup OPEN ← powerProduct ✓, ge2021UnlookPhaseup NOSPEC (← maskedPhaseFlips ✓), powerProductRelease NOSPEC
    └─ gIdealIQFT (OPEN) ← gIdealIQFTRead NOSPEC

### ⚠⚠⚠⚠ 2026-09-04 — TWO SPINE BLOCKS ARE **VACUOUS**, AND `geSeg_correct` SAYS NOTHING

Machine-checked (`[propext, Classical.choice, Quot.sound]`, no `sorry`; scratch `CbUnsat.lean`,
`CbUnsat2.lean`, re-run independently):

* `resolveRecArgs` (`Parser.lean:2284-2316`, applied ONCE at `parseChecked:2973`) rewrites the
  surface literal a PROGRAM writes into the program's declared `q:` width — and ONLY there. Inside
  a gadget's `spec`, `cb` is therefore **already physical**. Measured on the artifact:
  `program ge2021Ideal[q: dim, c: dim]` ⇒ the `0` at `:178` becomes `cbArg[16] = var "dim"`, and
  every level below only ADDS non-negative strides. So **`dim ≤ cb` at every call the program makes.**
* Hence any block carrying an upper bound `cb + w ≤ dim` has an **UNSATISFIABLE `requires` at the
  program's own instantiation**. That is exactly `unaryQROMSegCoh` (`cb + 2^d - 1 ≤ dim`, `0 < d`)
  and `ge2021Unlookup` (`cb + W + … ≤ dim`, `0 < W`) — **the two blocks this file lists as
  repaired.** Both are vacuously true; `geSeg_correct`, which the census above counts as PROVED,
  says nothing, and the spine CANNOT chain through either.
* ⚠ The resource lane never saw it: `specCostOK` does not read `requires`, so
  `unaryQROMSegCoh_column_is_satisfiable` (`Resource/Loops.lean:1954`) and
  `ge2021Unlookup_column_is_satisfiable` (`Chain.lean:908`) are RESOURCE witnesses only — and their
  own `cb = 0` points violate the shipped `ctrl < cb`. A green resource column proves nothing here.
* ⭐ **A per-block adversarial critique cannot catch this class of defect.** Both blocks are
  satisfiable IN ISOLATION; only instantiating at the program reveals it. Two freshly drafted
  blocks (`ge2021UnlookPhaseup`, `powerProductRelease`) passed critique and nearly shipped the same
  bound for exactly that reason.

**ROOT CAUSE IS ONE TOKEN.** `[q: dim, c: dim]` (:160) makes the rebase base the MACHINE WIDTH, so
GE2021's whole record band sits off-register at `[dim, dim+…)`. `Lookup.prog:29` does it right —
`[q: ctlW + 1, c: 2^d - 1]` with the program conjunct `ctlW + 2^d ≤ dim` (:42) — and its copy of
this very QROM discharges BOTH guards (`:77-78`, `:132-133`).
⚠ `CainXu2026.prog:294` is also `[q: dim, c: recSlots]`: same hole, not yet analysed.

**Two ladders.** (A) `ctrl < cb` per block — sound, dischargeable today (`ge2021Layout` gives
`ctrl < dim ≤ cb`), kills the false-block counterexample of the `:656` margin note. (B) A plus
`cb + <that block's meas budget> ≤ dim` — required to ENTAIL the shipped callees' guards, but
refuted at the program call until the header is fixed. Ladder A leaves the zero-channel vacuity
(records off-register) structurally open; only the header change closes it.

This is the lane CLOSEST to chainable: the spine `gModExpIdealLoaded → gMultiplicationRwLoaded →
gMultiplyAddRwLoaded → gLaRwAtLoaded → gLaRunwayAt → ge2021Unlookup` has only ONE hole
(`gMultiplicationRwLoaded`) plus two leaves (`ge2021UnlookPhaseup`, `powerProductRelease`) and
`gIdealIQFTRead`; the other 13 holes sit under `cosetPrepFromZero` — the program's FIRST call,
whose row is proved (by inlining them): `addConstInto, ctrlAddConst, mulAccConst, mulAccConstLow,
cPrepConst, cPrepMasked, relocAdder, relocMajChain, relocUmaChainRev, cuccaroMAJ, cuccaroUMA,
cxCascade, accYSwapG` — `cuccaroMAJ`, `relocAdder`, `cPrepConst` have spec texts in
**CainXu2026**.  (`cosetPrepFromZero` is the same in CainXu2026: its row there is proved the
same way, over the same holes.)

**Holes in fill order:** `gIdealIQFTRead` → `gMultiplicationRwLoaded` → `ge2021UnlookPhaseup` →
`powerProductRelease` → the `cosetPrepFromZero` subtree (13: `addConstInto` first, then
`mulFromLowConst`'s callees `mulAccConstLow`/`mulAccConst`/`accYSwapG`/`ctrlAddConst`, then
`relocAdder`/`relocMajChain`/`relocUmaChainRev`/`cuccaroMAJ`/`cuccaroUMA`, `cPrepConst`,
`cPrepMasked`, `cxCascade`).

**OPEN rows (7):** `ge2021Ideal, gModExpIdealLoaded, gIdealIQFT, gMultiplyAddRwLoaded,
gLaRwAtLoaded, gLaRunwayAt, ge2021Unlookup` — five of them are the spine above; each becomes
statable as a link once the hole below it is filled.

**Unreachable (2):** `mulInPlaceConst, holdCtrl`.

## 5  Shared gadgets, different spec coverage

The same gadget text appears in two or three `.prog` files with a `spec` block in some and not in
others (`grep -c "^spec X:"` over 80 / 70 / 60):

| gadget | 80_CainXu | 70_Gidney | GE2021 |
|---|---|---|---|
| `powerProduct` | 0 | 1 | 1 |
| `maskedPhaseFlips` | 0 | 1 | 1 |
| `cxCascade` | 0 | 1 | 0 |
| `copyWindowTo` | 0 | 0 | 1 |
| `unaryQROMSegCoh` | 0 | 0 | 1 |
| `cuccaroMAJ` | 1 | 0 | 0 |
| `relocAdder` | 1 | 0 | 0 |
| `cPrepConst` | 1 | 0 | 0 |

⚠⚠ **TWO OF THESE "BYTE-IDENTICAL" CLAIMS DO NOT HOLD (checked 2026-09-03).**  Raw bytes differ for
four candidates; normalising whitespace and the redundant parentheses `GE2021.prog` puts round
every argument:

| gadget | copy | verdict |
|---|---|---|
| `powerProduct` | 60/70 → 80 | ✅ identical in all three |
| `maskedPhaseFlips` | **60** → 80 | ✅ identical — **not 70**, whose body spaces differently |
| `copyWindowTo` | 60 → 80 | ✅ same *parse*; raw bytes differ (60 writes `CX((a),(b))`, header wraps) |
| `cxCascade` | 70 → 80 / 70 → 60 | ✅ identical — but **non-blocking** in both |
| **`unaryQROMSegCoh`** | 60 → 80 | ❌ **genuinely different**: 80 renames `ctrl`→`ctrlIdx` AND declares a different classical band (`c: cb + 2^d - 1` vs `c: dim`).  Copying verbatim would not parse; the `requires` conjunct `cb + 2^d - 1 ≤ dim` needs reconciling against 80's own header. |
| `cuccaroMAJ`,`cuccaroUMA`,`relocAdder`,`cPrepConst`,`cPrepMasked` | 80 → 60 | ✅ identical, all **non-blocking** in 60 |

So of the "six free copies", **3 are free AND blocking** (`powerProduct`, `maskedPhaseFlips`,
`copyWindowTo`, all into 80), 1 is free but non-blocking, and 1 needs real adaptation.
Where the parse is identical, copying the spec block across is the zero-risk fill.  **These are the user's artifacts; the
`.qppm`/`.qec` layers are byte-checked against them.  No spec text has been added by this
programme without asking.**

## 6  What "chained" will mean per lane, once the holes are filled

Same as vanilla, mechanically: one `Chain*.lean` per link (`CHAIN_METHOD.md` §2), a
`<gadget>_correct_via_chain` twin per row, a `*_outcomes_via_chain` for the program block (§3),
and ONE `#chain_gate` file per lane citing every `Req` and every link and avoiding every legacy
`_correct` and inlining lemma.  Until then the `hrow` hypotheses in
`AllShorVersionsBornBound.lean` stay hypotheses — and this register is the reason.
