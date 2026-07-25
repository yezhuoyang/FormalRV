# Gidney-2025 Audit folder — consolidation + reorganization plan

Goal (per user): `Audit/Gidney2025/` holds **only paper-specific** code; general/reusable code moves to
library folders (import-only); delete legacy/duplicate/value-false objects; every folder < 10 files;
clean and easy to navigate. Confirmed decisions: general EH → `FormalRV/Shor/EkeraHastad/`; **show full
per-file plan, then execute** in build-verified batches.

Ground: the 17-agent faithfulness audit (`GIDNEY25_FAITHFULNESS_GAP_MAP.md`) + import-graph analysis
(162 files, 18 true orphans).

---

## A. TARGET STRUCTURE

```
FormalRV/Audit/Gidney2025/
├── GIDNEY25_FAITHFULNESS_GAP_MAP.md   REORG_PLAN.md   README.md
├── L1_Algorithm  L2_Arithmetic  L3_PPM  L4_Code            (paper layer map)
├── Verifier  Codegen  Hardware  SystemZones                (audit infra)
├── Gidney2025.lean                                          (aggregator root)
├── Modexp/
│   ├── Loop1/       (RealModexpLoop1*, Loop1MultiTargetAND, Loop1SplitLookup6)
│   ├── Loop2/       (RealModexpLoop2*)
│   ├── Loop3/       (RealModexpLoop3{Measured,ModP,EBase,QuantumModP,ResidueWindow,FrameHigh})
│   ├── Loop3Exp/    (RealModexpLoop3{Windowed,WindowedStep,InPlace,InPlaceStep,InPlaceQuantumExp,Exp,LookupAudit})
│   ├── Loop4/       (RealModexpLoop4*, Loop4CohReduce, Loop4WindowCohChannel, Loop4MzDensityChannel, Loop4FullRev, BorrowPhaseCircuit)
│   ├── Unloop/      (RealModexpUnloop2Contig, RealModexpUnloop3Contig)
│   ├── PerPrime/    (RealModexpPerPrime*, PerPrimeBodyFullRev, PerPrimeBodyRevFold)
│   ├── OverPrimes/  (RealModexpOverPrimes*)
│   ├── Coset/       (RealModexpCoset*, RealModexpPerPrimeCoset*)
│   ├── Hstep/       (RealModexpHstep*)
│   └── Assembly/    (RealModexp{Connected*,Fold*,Value*,CRT*,Reused*,TruncBound,ReducedTable,MetricBridge,Assembly}, SelectEHModexp*)
├── Resource/        (ModexpBranchResource, ModexpBranchResourceGray, GrayLoop3Step, GrayLoop3Stage, GAP2ResourceCount, ToffoliReproduction, EHCoherentOracleResourceVector)
├── Recovery/        (paper-specific EH: EHExpectedShots, EHMultiRunSeparating, EHRecovery*, EHSeparatingFraction, EHWeldedExpectedShotsEndToEnd, EHEffOracleMarginalCongr, EkeraHastadCircuit*, EkeraHastadOracle*, EkeraEndToEnd, EkeraCombinatorics-if-paper-tied)
└── Capstone/        (Clean* chain, split across Capstone/ and Capstone/FoldInv/ to stay < 10)

MOVED OUT (general, paper-independent — Audit imports, does NOT develop):
FormalRV/Shor/EkeraHastad/   ← general EH recovery + combinatorics (the paper-INDEPENDENT parts of EkeraHastad.lean, EkeraCombinatorics.lean, EHRecovery core, EHSeparatingFraction)
FormalRV/QFT/                ← SemiClassicalTwoRegIQFT (currently orphaned in GidneyEkera2021/) — the asset to close the QFT gap
FormalRV/Resource/ (or Arithmetic/Phaseup/) ← phaseup COST anchors (loop4PairBody, offsetPhaseup, phaseupSkeleton cost twins) salvaged from RealModexpCircuit.lean
```
> Note: `Loop3` has 14 files → split into `Loop3/` + `Loop3Exp/`. `Clean*` has 18 → split `Capstone/` + `Capstone/FoldInv/`. All other buckets ≤ 10.

---

## B. DELETE (value-false / duplicate / dead) — audit-confirmed

**B1. Value-FALSE modexp shells** (audit: `VALUE-FALSE-DELETE`)
- `RealModexpCircuit.lean` → `gidney2025RealModexp` + `realModexpPerShotToffoli` + their `tcount_/toffoli_` +
  `gidney2025RealModexp_matches_headline`. **SALVAGE FIRST** (§C1): the phaseup cost anchors in this file
  are used by loop4. After salvage, the file is deleted (or reduced to nothing).
- `RealModexpConnected.lean` → `gidney2025RealModexpConnected` (shared-accum count-only rebuild).

**B2. ~~Duplicate/garbage reversible twin~~ — AUDIT VERDICT RETRACTED, DO NOT DELETE**
- The census labeled `ourSelectEHModexpRevOf` / `perPrimeBodyRev` a `DUPLICATE-DELETE` "garbage twin".
  **Closure + usage analysis REFUTED this.** `ourSelectEHModexpRevOf` is the **numP=1 (single-prime)
  oracle** (`GeneralPUpperChain` docstring), LOAD-BEARING with 62 references across 7 files in the
  factoring-capstone import closure (`GeneralPUpperChain`, `PeriodFinding`, `RealFullOverlap[Discharge]`,
  `OraclePlumbing`, `CleanPeriodFinding`, `SelectEHModexpRev`) via `ourSelectEHModexpRevOf_wellTyped`/
  `_exp_preserved`. It is a distinct-role object (numP=1), NOT redundant with the general
  `ourSelectEHModexpFullRevFoldOf`. Deleting it would break the factoring capstone for zero cleanliness
  gain. **LEAVE IT.** (Lesson: the census pattern-matched "old Rev twin → garbage"; always
  closure+usage-verify before deleting any object in a capstone's import closure.)

**B3. Dead scaffolding orphans** — imported by nothing AND not a terminal capstone. **Each needs a 1-line
`#verify_clean`/reference check before deletion** (confirm no unique live proof):
`RealModexpConcreteObjDischarge4`, `RealModexpCosetFoldStep`, `RealModexpCosetReadoutWeld`,
`RealModexpEHOracleReparam`, `RealModexpEHTransportScaled`, `RealModexpGap1TableContract`,
`RealModexpHstepStackedLayout`, `RealModexpLoop3RuntimeSel`, `CleanConcreteSeed`, `CleanLoop4SeedSwap`,
`CleanStageWellTypedGE`, `Loop1SplitLookup6` (if superseded by PowerProductLookup).
- **Keep** these orphans (terminal deliverables, not dead): `ModexpBranchResourceGray`, `GAP2ResourceCount`,
  `Loop4WindowCohChannel`, `Loop4MzDensityChannel`, `Loop1PaperFaithfulGap` (now subsumed by the gap map —
  demote to a comment or delete), `CleanFoldInvStepFull` (capstone discharge — verify then place).
- The `RealModexpConcreteObjDischarge{,2,3,5}`, `RealModexpEHTransport{,Real,Concrete}`, `RealModexpApproxCapstone`,
  `RealModexpResidualAcc*`, `RealModexpFoldWeld*`, `RealModexpGap1TableWeld` families: check live-closure of the
  factoring capstone; delete those outside it.

---

## C. MOVE (general/reusable → library, import-only)

**C1. Phaseup cost anchors** (salvage from `RealModexpCircuit.lean` BEFORE its deletion)
- `loop4PairBody`, `offsetPhaseup`, `phaseupSkeleton` cost twins + `tcount_*` → `FormalRV/Resource/PhaseupCost.lean`
  (or `FormalRV/Arithmetic/Phaseup/`). Repoint `RealModexpLoop4.lean`, `RealModexpLoop4Coset.lean`.

**C2. General Ekerå–Håstad** → `FormalRV/Shor/EkeraHastad/`
- The paper-INDEPENDENT recovery/combinatorics: `EkeraHastad.lean` (`ekera_recover_actual`/`ekera_factor`/
  `ekera_congruence`), `EkeraCombinatorics.lean`, the general core of `EHRecovery.lean`/`EHSeparatingFraction.lean`.
- **Stays in Audit/Recovery/** (paper-specific): `EHExpectedShots` (this paper's shot law numerics),
  `EHMultiRunSeparating`, `EHWeldedExpectedShotsEndToEnd`, `EHEffOracleMarginalCongr`, the oracle/circuit
  glue that names Assumption 2 / masked period. (Requires per-file split where a file mixes both — flagged.)

**C3. Semiclassical QFT** → `FormalRV/QFT/`
- `GidneyEkera2021/SemiClassicalTwoRegIQFT.lean` (currently orphaned) → `FormalRV/QFT/SemiClassicalTwoRegIQFT.lean`.
  It is a general QFT identity, reusable by GE2021 and this audit.

**C4. Already-out generic gadgets** (no action, confirm import-only): `unaryQROMAt`, `grayLookupReadAt`,
`cuccaro_*`, `windowedModN*` in `Arithmetic/`; `BabbushQROM`, `PowerProductLookup` in `Arithmetic/`.

---

## D. EXECUTION ORDER (build-verified after each batch)

1. **Salvage** phaseup anchors (§C1) → new library file, repoint 2 loop4 importers, `lake build`.
2. **Delete B1** (value-false shells) + fix the prose references in `ModexpBranchResource`/`RealModexpGap1TableContract`, `lake build`.
3. **Repoint + delete B2** (garbage RevOf twin), `lake build`.
4. **Verify + delete B3** dead orphans (per-file `#verify_clean` gate first), `lake build`.
5. **Extract C2/C3** (EH general → Shor/EkeraHastad, QFT → QFT/) with namespace + import rewrites, `lake build`.
6. **Reorganize** remaining paper-specific files into the §A subfolders (namespace = folder path; rewrite
   every `import`/`namespace`/`open`), one bucket at a time, `lake build` after each.
7. Rebuild the `Gidney2025.lean` aggregator; final full `lake build`.

Each move renames the module (namespace follows the path) → the batch touches the moved file's
`namespace`/`import` lines **and** every importer's `import` line. `git mv` keeps history; deletions are
`git rm` (recoverable).
