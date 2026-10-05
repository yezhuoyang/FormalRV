# FormalRV — Technical Debt Ledger

Consolidated from the two structure audits (`.audit_digest.md`, `.audit_digest_r2.md`) and the
architecture review (`.arch_review.md`). Each item: **severity** · **blast radius** · **fix**. Burn down
during the strangler migration; **do not** let a fix touch an R9 high-fan-in module (`docs/reference/ARCHITECTURE.md` §4)
without a batched checkpoint.

## A. Duplicate proof families (dedup targets)
| Item | Sev | Blast radius | Fix |
|---|---|---|---|
| GE2021 two-coset engine ×3 (`EHWindowInPlaceTwoCoset` / `…At` / `EHMulTwoCoset`, ~5k lines, 48 shared stems) | High | 3 files | One generic engine over a band-footprint/embed/wrap-bad structure; keep names as instances. Do **only** when a 4th generation is scheduled. |
| `SplitPhaseFixup` → `SplitPhaseFixupPos` (mechanical `base+h`→`posSel h` port) | Med | 3-file restructure | Shared Stage-1 base file; Pos proves general, original instantiates by `omega`. |
| `InPlaceLeg1`/`Leg2` a↔b register mirror (2×`maxHeartbeats 800000`) | Med | 2 files | One family in `(accBase,ctrlBase)`, per the repo's own `gidneyProductAddTOf_perm_through_eGid` pattern. |
| `SurgeryCorrect` X/Z mirror (~540 lines) | Med | ~30 consumers | Genericize the *lemma* layer over `bit : Bool → Pauli` + 3 laws; keep concrete defs byte-identical. |
| `decodeReg` 5-lemma toolbox copied 5× | Med | ~30 refs | Hoist to `Arithmetic/Adder.lean`, re-expose via `export`; retarget `#verify_clean` FQNs. |
| `TBlock`/`SBlock`/`TBlockNeg` 12 branch theorems | Low | 3 files | One generic 4-branch family in θ, 12 one-line instances. |

## B. Oversized / monolithic files
| Item | Sev | Fix |
|---|---|---|
| `Shor/CFS/EHPhysIdealTauState.lean` (3273 lines) | Med | 3-way **declaration-level** split (Core / A2Endpoint / Historical) — the naive section split breaks importers. |
| `PauliRotation/…/CCZLane.lean` (129 lines → 11.6 MB olean) | High (build) | Reformulate `isCCZRots` off the mega-pattern-match (length guard + indexed projections). |
| `PPM/Semantics/LogicalState.lean` (1222) · `PPM/Compiler/*` XAndY quartet | Med | Split along **section seams**, not line counts (one resource-summary section is severed across a file boundary). |
| `Audit/GidneyEkera2021/Capstone/SemanticLedger.lean` (2899 lines, 110 imports, 168 gates) | Med (build) | Move off the aggregator hot path; build explicitly like `Gidney2025Extensions`. |

## C. Sloppy / informal names (alias-migrated; keep old name in-file)
| Item | Sev | Fix |
|---|---|---|
| `our*` prefix — **159 decls / 35 files** (Gidney2025-side mirror of `eh*`) | High | Rename to `g25*` via additive aliases + gap-map FQN updates. The worst pure-informality. |
| `hstage''` (capstone named like a hypothesis) | Med | → `ehResidueStage_fullwire_eq` (alias). |
| Bare-digit near-dups (`ehCoherentModexpOracle2`, `dataEnc2`, `weldInterfaceOK2`) + `_v2`/`_matches_old`/post-verification `candidate` (~90 sqir decls) | Med | Semantic-tag rename with aliases. |
| Cited-capstone file names (`CleanEndToEndFinal`, `RunwayPrepDone`, `CoherentMaskedQPEFixed`, `E2RunwayShorFinal`, `ShorComposedFinal`) | Med | Rename **file + namespace**, updating gap-map citations in the same commit. `CoherentMaskedQPEFixed`/`…HstepAssemblerV2` are gap-map/`.autoresearch`-cited. |
| **NOT sloppy — do not rename:** `Real`/`Faithful`/`Measured`/`Rev`/`Coherent`/`Phys`/`Ideal`/`Weld`/`Clean` (load-bearing audit vocabulary, see `docs/reference/GLOSSARY.md`); `FixedBoard`/`FinalCXLayer` (semantic); `Fold`/`Step`/`TestBit` (domain). | — | Documented, not renamed. |

## D. Cohesion — generic lemmas buried in specialized files
| Item | Sev | Fix |
|---|---|---|
| Generic `Gate` lemmas inside `GidneyInPlace/InPlace/Proof/*` | Med | Move to `Gate/`. |
| Generic density algebra in Shor measured files | Med | Move `conj_outer_product₂`/`smul_outer_product₂` to `Core/DensitySem`. |
| Number-theory (`TrigammaBound`/`TruncationBound`) under `Shor/CFS` | Low | Belongs in `NumberTheory/`. |
| 48 `XAndY` two-concern files | Low–Med | Split genuine ones (PPM/Compiler quartet); rename artifacts-of-past-splits. |

## E. Structure / navigation
| Item | Sev | Fix |
|---|---|---|
| `Shor/` god-package — **117 loose files** at root (32% of repo) | High | Cluster into `Shor/{Measured,Multipliers,Windowed,Coset,EkeraHastad}/` (namespace-preserving). Opportunistic per plan. |
| GE2021 split across 3 folders (`GidneyInPlace` + `Audit/GidneyEkera2021` + `QEC/Gidney21`, ~313 files) | Med | Logical `Papers/…/API.lean` facade now; physical consolidation last. |
| ~40 folders ≤3 files; single-child `Def/` chains; `PPM/Gadgets/` 7 micro-folders | Low–Med | Flatten opportunistically (23-item table in `.audit_digest_r2.md`). |

## F. Dependency / layering (measured 2026-07-24; `affected_build.py`)
| Item | Sev | Fix |
|---|---|---|
| **R1 (HARD, confirmed real 2026-07-24): QEC ↛ System** — `QEC/LogicalLayout/DerivedRoutingBridge → System.Magic.MagicScheduleComplete`, `QEC/LogicalLayout/Geometry → System.DeviceLane.RoutingResourceModel` | High | **QEC (demand) and System (supply) are different layers.** These 2 files tangle supply-side routing/device pricing with demand-side surface geometry, and are consumed by QEC files (`FixedBoard`, `PlacedGadgetRouting`), so a whole-file move cascades. **Fix = SPLIT:** pure geometry (`Tile`/`Board`/`routePath`/`channelVolume`) stays in `QEC/LogicalLayout/Geometry`; the routing-resource bridge theorem + the device-total pricing (`DerivedRoutingBridge`, `rsa2048_routing_qubits`, …) move to `System/` (they legitimately compose QEC demand with hardware). Rewire the QEC consumers to the geometry-only part. Proof-touching + one boundary judgment (which "routing" facts are demand vs supply) — schedule as a structural item, build-verified. |
| **R6** = 2 whole-library `import Mathlib` (`Shor/CFS/TruncationBound`, `QFT/TwoRegisterQFT/Basic`) | Low | Narrow (the campaign that took 22→2 is nearly done). |
| **R4** cross-paper edges (raw count inflated by `Gidney2025Core`/`Extensions` aggregators) | Med | Normalize aggregators to their paper; grandfather real edges (some, e.g. `EHEffOracleMarginalCongr`, are HEADLINES capstones), fail on new. |

## G. Contract-layer gaps (the architectural debt)
| Item | Sev | Fix |
|---|---|---|
| Adder / modexp / QPE correctness is **ad-hoc** (proven on concrete defs, no interface) | High | **DONE for the generic vocabulary** — `FormalRV/Contract/` (obligation layer, 0 theorems, 0 FormalRV imports) with two gadget instances (`ControlledModAdd/Generic.lean`, `AdderContract{,Backends}.lean`) and the B3 join (`Shor/ProgramAdapters/OpCertificates.lean`). Remaining: no measured-IR (`EGate`) instance; no indexed/fold composition rule. |
| **B2.4's "`Cost.lean` imports no semantic correctness" cannot be met by fixing the pilot** (measured 2026-07-25) | Med | The 5 correctness modules in `ControlledModAdd/Cuccaro/Cost.lean`'s closure are **not** dragged in by the pilot's `Contracts.lean` (closure 31, correctness 1) but by the GATE DEFINITION it certifies: `CuccaroSQIRDirtyFlag/CuccaroModularAddDefinitions` already has closure 114 with the same 5, before any contract file exists. So the criterion is blocked by §D below, not by the pilot. Recorded as a monotone baseline in `scripts/checks/check_closure.py` (fails on regression, prompts to tighten on improvement) rather than argued in prose. |
| Paper folders weld against concrete impls — **156 internal imports across 98 Audit files** | High | Quarantined `Adapters/`; `Claims/` interface-only (R7). |
| `AncillaClean` re-invented **25+ times** | Med | One `WorkspaceRoles` + 3 notions (`ReturnsZero`/`RestoresBorrowed`/`ResetSafe`) × semantic level. |
| Two disjoint arithmetic-spine lineages (SQIR/live vs Adder-generic/windowed) never reconciled | High | Route both through the `f`-seam / `ModMulImpl` (plan B1.9); the windowed lineage's `WindowedLookupModMulSpec`→`VerifiedModMulFamily` bridge is unbuilt (R7d/R7e). |
| `HasResourceCount` is a dead smoke-test island | Low | Either wire the counters through it, or document it as illustrative. |
