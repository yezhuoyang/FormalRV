# FormalRV Proof-Cost & Organization Audit — 2026-07-23

> Produced by a 23-agent audit (7 parallel read-only surveyors → merge/rank judge → 14 adversarial
> verifiers, one per proposal → completeness critic). Every proposal below was independently
> re-verified against the CURRENT working tree (post-reorg, uncommitted state included); all 14
> survived as **confirmed-with-corrections** — the corrected versions are what is written here.
> READ-ONLY audit: no `.lean` file was edited, no build was run.
>
> Successor to `REFACTOR_PLAN.md` (2026-06). Optimization frame: elaboration cost, kernel cost,
> import cost, incremental rebuild, readability, robustness, and trust are SEPARATE objectives;
> source length is none of them.

---

## 0. Executive summary — what is actually expensive here

**The tactic hygiene of this repo is already good.** The monolith survey found no `simp_all`, only
3 isolated `nlinarith`, and **zero real `native_decide` anywhere in the factoring-audit proof chain**
(Shor/, Arithmetic/, QFT/, Audit/Gidney2025, Audit/GidneyEkera2021 — every textual hit is a
"no native_decide" honesty banner; ~71% of the repo's 1,228 grep hits are banners, real count = 354,
almost all in QEC/System). No headline theorem is exposed to `Lean.ofReduceBool` through its own
import tree. Proofs on the hot path are tier-1/3 (exact/rw/structural), not broad automation.

**The real cost drivers are structural, not tactical:**

1. **Import taint**: 22 files do `import Mathlib` (the full ~7,500-module umbrella), transitively
   tainting **1,037 of 1,608 modules**. Fixing just 3 files untaints 599 modules. (T01)
2. **Duplication volume**: the July proof wave contains *admitted verbatim proof copies* — a
   244-line 4M-heartbeat byte-mirror (T05), an 89-line duplicated capstone block (T02), a ~650-line
   re-proved `_R` section (T07), micro-lemmas cloned 2–5× (T06) — each copy re-elaborated every build
   and separately audited.
3. **File granularity**: the >1000-line file population regrew from ~30 (plan era) to **54**, with a
   new top-10 (EHPhysIdealTauState 3273, RealModexpLoop4Coset 3253, RealModexpAssembly 3075,
   SemanticLedger 2899, …). Any edit re-elaborates the whole file; the 8 GB `-M` cap exists because
   of these. (T08/T09)
4. **Trust-story drift**: both paper READMEs are June-era with dead links; build coverage silently
   excludes 88 zero-target modules *including live deliverables* (the exact "detached root" failure
   the tree itself documents as having already hidden Tier-4 bugs); the 7 headline gates have no
   single enumeration point; CI's memory arithmetic is unsound. (T03/T04/T11 + critic)

Per the taxonomy: the wins live in **Category A (semantic reuse / helper extraction), module-import
cost, and trust** — *not* in swapping tactics for "cheaper" tactics.

**Prior-plan status** (so nothing is re-proposed): REFACTOR_PLAN.md Phases A/B executed in
`ac05359c` (dead demos; UnaryLookupIterationCorrectness 91s→8.6s; ~98 System native_decide→decide),
and Phase D was substantially executed afterwards (7-commit chain `caa3149c`…`026c712d`): UnitarySem
(1877L → 44-line shim + 6 submodules), PhaseKickback, WindowedModN, WindowedShorConnection,
PadAction*, IQFTCircuitCorrectness, WindowedCaseUnifiedStateEq all split. Plan items 1,3,4,5,8,9 =
DONE. Still live: item 2 (UnaryLookupGateDerivations), 6 (LatticeSurgery native_decide → T13),
7 (PauliMatrixLaws, deferred), 10 (dedup clusters → T06), 11 (partial → T11), 12 (PPM monoliths,
deferred). Accepted-hard native_decide KEEP sets re-verified: System 63, GadgetToLaS 21,
CodeKDerived 3, LogicalLayout ~25, Pinnacle L3_PPM 4 + L4_Code 3 — **do not touch**.

---

## 1. Recommended sequencing

Hard constraints for every step: single `lake build -j 1` at a time; after each commit the touched
module's headlines keep `#print axioms` ⊆ {propext, Classical.choice, Quot.sound}; `#verify_clean`
gates move WITH their theorems; theorem statements stay byte-identical (aliases `theorem X := …`
preserve names); house re-export-shim pattern only.

| Order | Item | Why this order |
|---|---|---|
| 0 | **Land the uncommitted reorg first** | T07/T08/T09/T11 and the Shor/ regroup all collide with it |
| 1 | Hygiene commits: root junk (C2), GateQasm demo quarantine (C1), CI build-args (C4) | trivial, independent, stops bleeding |
| 2 | **T01 phase 1** (Mathlib-import trio) | biggest single build/memory win, lowest collision |
| 3 | **T04** HEADLINES.lean + **T03** doc refresh | trust story fixed before further churn; makes every later step's green checkable |
| 4 | **T02, T05, T06** dedup extractions | the measured verbatim-copy eliminations; hot path |
| 5 | **T08, T09, T07(a)** monolith shim splits | mechanical, per-file commits, after reorg |
| 6 | **T10, T13** native_decide→decide trust campaign (QEC) | off hot path, per-file protocol |
| 7 | **T11, T14, C3** coverage/orphan triage | needs fresh reachability scans at execution time |
| 8 | **T12** nlinarith sweep | robustness; anytime, per-file commits |

---

## 2. The 14 verified proposals (corrected forms)

### T01 — Narrow the 22 `import Mathlib` files (start with the 3-file trio)  【import cost / OOM】
- **Verified**: 22 files (grep needs CRLF-tolerant `^import Mathlib\s*$`; plain `$` finds only 6).
  Transitive taint = 1,037/1,608 modules. The trio — `Shor/OrderFinding/TotientLowerBound.lean`
  (332L, sole import), `QPE/QPEAmplitude.lean` (524L, sole import), `Shor/OrderFinding/Eigenstate.lean`
  — untaints **exactly 599 modules**. In-repo job-count evidence: 8,870 jobs (tainted) vs 1,965
  (untainted comparable target).
- **Do**: Phase 1 = the trio only, mirroring `Core/QuantumLib.lean:13-17` style (expect
  `Mathlib.Analysis.SpecialFunctions.*`, `Mathlib.Data.Nat.Totient`, one `Mathlib.Tactic` line).
  Land all three in one `-j 1` session + one full rebuild to flush the unknown-identifier tail
  (each failure = add one targeted import downstream; statements untouched). Phase 2 = remaining 19
  files opportunistically.
- **Risk**: low — import narrowing cannot change statements or axioms; failures are loud.

### T02 — Extract the from-|0…0⟩ factor-past-scratch chain as one named lemma  【elaboration / audit surface】
- **Verified**: the proof body of `EHMulFromZeroCapstone.lean:626-731` and
  `EHResourceRealMarginal.lean:111-200` (`fromZero_marginal_eq_wireLayout_core`) are
  **mechanically diff-identical except 4 lines** (normalized diff). Six giant-term rewrite steps
  (incl. one `erw`) + three wellTyped `have`s elaborate twice today.
- **Do**: MOVE the already-proven lemma (statement `:56-110` + proof verbatim) into
  `EHMulFromZeroCapstone.lean` (between lines 560/562 — its dependencies all live earlier in that
  file; a sibling file is NOT viable). Keep the name. Capstone body `:626-731` collapses to
  `hcap := adapter…; refine le_of_le_of_eq …` + `exact fromZero_marginal_eq_wireLayout_core …`.
  `EHResourceRealMarginal` keeps its statement byte-identical as a thin wrapper. Add the moved
  lemma to the `#verify_clean` list.

### T03 — Doc-routing refresh (both paper READMEs, Audit index, CFS gap map)  【trust】
- **Verified**: zero `.md` file mentions `ge2021_from_zero_end_to_end` (grep = exit 1); GE2021
  README has 9 dead links (targets moved to `Infra/`); both READMEs frozen at 2026-06-27 claims
  ("⬜ quantum half" for Gidney2025) while the closure theorems exist with `#verify_clean`.
- **Do**: routing-first pass, markdown only. GE2021 README: fix links; add a TIERED headline table —
  `ge2021_measuredUnaryPCSC_fused_factors_at_paper_count` (EHMeasuredUnaryPCSCFused.lean:644),
  `ge2021_from_zero_end_to_end` (Capstone/GE2021FromZeroEndToEnd.lean:118, hypothesis block copied
  verbatim from lines 45-73), the ModExpAtSameObjectWeld resource row, the SemanticLedger tier-1
  row; name the four legacy headline locations + declare GE2021_FAITHFULNESS_GAP_MAP.md and
  SESSION_HANDOFF_2026-07-22.md authoritative (LINK, don't duplicate). Gidney2025 README: fix only
  the 2 EkeraHastad links (→ `../../Shor/EkeraHastad/`) and reword "QUANTUM half is the named GAP"
  to conditional-closed. Fold in deferred item: retraction banner in REORG_PLAN §B1, archive the
  June handoff/roadmap/CLAIM2 prompt docs.

### T04 — `Audit/HEADLINES.lean`: one build-gated headline enumerator  【trust / robustness】
- **Verified**: the from-zero capstone currently reaches the build through a **6-link
  single-importer chain** whose sole attach point is `GidneyEkera2021.lean:186`; deleting that one
  line silently drops 7 files *and their `#verify_clean` gates* while `lake build` stays green —
  the exact F1 "DETACHED ROOT" failure GE2021_FAITHFULNESS_GAP_MAP.md:96 records as having happened.
- **Do**: create `FormalRV/Audit/HEADLINES.lean` importing the 6 headline modules DIRECTLY
  (GE2021FromZeroEndToEnd, EHGrayBennettMeasuredDensity, EHResourceRealCircuitPhys,
  EHWeldedEndToEndUncond, EHEffOracleMarginalCongr, CainXu PhysCoreFieldLedger + Verifier.ProofGate)
  with six fully-qualified `#verify_clean` gates (corrected names in the verifier record). Import it
  from `Audit.lean`. Rename/move/detach then fails loudly. One small file, zero new elaboration.

### T05 — EHMeasuredUnaryPC D5′: kill the 244-line 4M-heartbeat verbatim copy  【elaboration】
- **Verified**: `EHMeasuredUnaryPC.lean:794` guards `measuredUnaryPipelineSplitPC_channel`
  (805-1047) whose docstring says "A VERBATIM copy of `measuredUnaryPipeline_channel` (D5), swapping
  only the reduction". The §5 congruence route (`…_channel_eq_flat` at :658 + `…_stage_push`)
  already exists in-file; the two pipeline defs differ ONLY in the middle oracle.
- **Do**: (a) create `Oracle/Measured/PipelineSideConds.lean` with 3 generalized side-condition
  lemmas (`pipeline_hwk`, `pipeline_hkfit`, `measuredPipeline_h_init`) replacing 6 hwk/hkfit + 4
  h_init have-blocks across 4 files of the measured-oracle family (which holds 7 of the repo's 65
  maxHeartbeats bumps); (b) re-prove D5′ via the §5 fold-congruence + flat D5 (eliminates the ~139
  lines of phiTwin/U_post reconstruction); statement byte-identical (RHS verified side-by-side).
  Expect the 4M bump to drop; future oracle variants get the channel for one congruence lemma.

### T06 — Micro-lemma canonical-home sweep  【dedup / anti-drift】
- **Verified clone map**: relabelGate trio (`tcount_/wellTyped_…_src/applyNat_…_frame`) in
  DivModNAt:170/194/239 + InPlaceMulDataAt:159/172/188 + ModexpBranchResource:107 ("re-proved
  locally"), while `ContiguousTransport.lean` (already imported by all three) defines relabelGate
  itself; fold-counter lemmas ×11 sites; `tcount_reverse`, lookup tcounts, `mul_pow_mod_one`,
  maskedConstRead each 2–3 copies. Honest axis: **trust + drift-prevention** (one proof to audit per
  fact), small perf.
- **Do**: per-cluster commits, every existing name preserved via `theorem X … := Canonical…`
  aliases (zero importer churn; the one external qualified ref ModExpAtReductionDirect:1030
  survives). Cluster 1: trio → ContiguousTransport §1. Cluster 2: ONE type-generic
  `count_foldl_seq_sum` in `Resource/GateCount.lean` + const corollary, alias the 11 sites.
  Then clusters 3-5 per the verifier record.

### T07 — ExpWindowPassReduced: `_R` section — **corrected scope**  【elaboration / readability】
- **Correction that matters**: the original idea ("derive all r=1 lemmas from `_R`") is
  **mathematically impossible for 9 of 12 twin pairs** — the `_R` versions carry strictly stronger
  hypotheses (`hr : r < N` instantiated at r:=1 needs `1 < N`, but the r=1 originals only assume
  `0 < N`; at N=1 the original is still substantive). Weakening hypotheses is a statement change =
  forbidden (and would break EHFoldComposition.lean:63-68 positional applications + SemanticLedger's
  pinned axiom-ledger names).
- **Do instead**: (a) house shim split into `WindowPass/Reduced/{Core, CosetBand, BaseR, Folded}`
  (seams at 407/1860/2508; relocate stray `#verify_clean` lines with their targets; 6 importers
  untouched); label the benefit honestly: intra-file incremental elaboration + readability.
  (b) Replace exactly **3** r=1 proofs with `_R`-specializations (539←1871, 1261←1904, 1762←2186,
  after confirming the rfl bridge). (c) For the other 9 pairs, add a header note documenting WHY
  both proofs exist (hypothesis-strength asymmetry) so nobody re-attempts the merge.

### T08 — RealModexpLoop3ModP shim split + snapshot-transport helper  【intra-file elaboration】
- **Correction that matters** (applies to T09 too): under the house shim pattern, a split does
  **NOT** shrink importer rebuilds — Lake's trace is source+import-trace hash with no interface
  cutoff, so any submodule edit still rebuilds all 8 importers through the shim. The real wins:
  intra-file incremental elaboration (an edit stops re-elaborating all 2,382 lines incl. the
  344-line `measExpWindowModNStepOf_advances`), OOM headroom, reviewability.
- **Do**: split into `Loop3/ModP/{Loaded, Defs, Value, Count, Witness, Framed}` per the verified
  line map (Defs hoists ALL circuit/invariant defs; Count imports Defs ONLY, keeping T-count off
  the value-proof chain); 38 `#verify_clean` gates move with their theorems; re-declare the 6
  `open`s per submodule. Optional follow-up: retarget importers that only need Defs/Count to the
  submodule (import-line-only edits).

### T09 — Shim-split queue for the regrown giants  【elaboration / OOM headroom / review】
- **Verified**: 54 files >1000L (plan era ~30); split discipline lapsed for the post-plan audit arc.
  Execute as independent mechanical commits, strictly AFTER the reorg lands, using the proven
  pattern (commits 556b97f9/026c712d):
  1. `Shor/CFS/EHPhysIdealTauState.lean` (3273) → 6 parts by file-order sections (S8 OverlapBridge
     is the largest; the sole 1M-heartbeat proof lands in RenormTerminal). Drop the variable-hoist
     from the split commit (separate follow-up with scripted signature diff of the 106×-repeated
     telescope).
  2. `Modexp/Assembly/RealModexpAssembly.lean` (3075) → 4 parts (DecodersRouting / ResidueReconcile
     / DisjointFramed / AtFixedSeam — it is the loop2→loop3 seam, not "Loop4Seam").
  3. `Core/UnitaryOps.lean` (1292, 12 importers incl. the Core umbrella) → mirror the UnitarySem
     submodule naming.
  4. `Loop4Coset` Legacy/Runtime cut.
  Per-split checklist item (critic): mark verified same-file-only step lemmas `private` at split
  time (current private rate in Audit+CFS: 79/4,111 = 1.9%) — the split is the only correct moment.

### T10 — ColorEnforcing: 15 native_decide → 0 (or 1 partition lemma)  【trust】
- **Verified**: exactly 15 real sites; the plan's Phase B never touched this file; folder total 76.
- **Do**: Attempt A (preferred): (i) swap the 11 per-gadget `native_decide` → `decide` in place
  (same-file precedent at :169-175); (ii) line 98 → `exact ⟨xMerge_color_faithful, mZ1…, mX1…⟩`
  (all three conjuncts already proven above); (iii) line 162 → `cases k <;> first | rfl | (dsimp
  only […]; rw [per-gadget lemma])`; (iv) NEW `progPhysical_of_decomp` closing lines 193/194 — the
  step the original proposal missed. Result: `Lean.ofReduceBool` leaves ~100+ downstream QEC
  theorems' axiom prints. Fallback per-site: accepted-hard ledger.

### T11 — Build-coverage hygiene: 88 orphans + the 73-import god-shim  【trust / robustness】
- **Verified exactly**: 88 zero-target modules (17 in GE2021), including memory-documented LIVE
  deliverables; the GE2021 shim has 73 imports of which **91% contribute ≤1 unique module** —
  coverage rides 3 big edges (EHSemiClassicalQFTToffoli +29, SemanticLedger +29, PhysicalSyndrome
  +13), which is why single-line deletions silently detach whole arcs. `MeasUncomputeExec` now has
  0 real importers (its keep-rationale expired).
- **Do**: (0) NOTE — a parallel agent was observed already triaging orphans in a worktree;
  re-run the reachability scan immediately before each step and treat the 88/17 lists as
  historical. (1) Triage buckets: wire live orphans into role sub-umbrellas; move superseded
  iterations to an `Extensions`-style on-demand umbrella (Gidney2025Extensions precedent); delete
  only after a fresh 0-importer grep. (2) Extend `scripts/check_layering.py` (already a CI step)
  with a folder-listing-vs-umbrella-import diff so future orphans fail CI. (3) T04's HEADLINES file
  is the backstop for the headline chain specifically.

### T12 — nlinarith sweep: ~35 of 101 sites → tier 1–5  【robustness】
- **Verified**: 101 real uses. Worst pattern confirmed: `N ≤ N^2 := by nlinarith` (RelaxedBasicSetting
  :53/:75 — literally `Nat.le_self_pow two_ne_zero`); character-identical proof copies between
  ShorStatesAndHeadlineStatements (:157/:187, + 4 more) and the Relaxed file; the pmNorm cluster
  passes giant `cosetBandState…` terms as `sq_nonneg` hints on the live GE2021 Modexp path — the
  classic Mathlib-bump breakage point.
- **Do**: extract `s_closest_ub_core`/`s_closest_injective_core` (kills up to 8 sites across both
  files via 3-line wrappers); add `pmNorm_le_one_of_sq_le_one` + `add_sq_le_two_mul_sq_add_two_mul_sq`
  helpers next to `pmNorm`; per-file commits; statements verbatim; leave the ~66 genuinely
  nonlinear sites alone.

### T13 — LatticeSurgery native_decide → decide campaign (~140 of 156)  【trust】
- **Verified**: 156 real sites in 26 files (top-5: GenuineMixedY 22, Routing 16, MixedMergeGen 16,
  BasisChangeComposition 15, GenuineRotation 11). Plan item 6, never executed.
- **Do**: per-file protocol — swap `native_decide`→`decide`, build `-j 1`, confirm
  `Lean.ofReduceBool` gone from each converted theorem's `#print axioms`, revert individual kernel
  timeouts to the accepted-hard ledger; **maxHeartbeats bumps explicitly forbidden as a
  workaround**. Order: GenuineRotation → BasisChangeComposition → GenuineMixedY → Routing (its
  footprint conjunctions may be `⟨rfl,rfl,rfl⟩`) → tail files → MixedMergeGen LAST (likeliest
  timeouts; fallback = EndToEndCert's existing kindChain induction). Out of scope: GadgetToLaS 21,
  CodeKDerived, Pinnacle (accepted-hard KEEP).

### T14 — Move committed non-vacuity decide-witness blocks to sibling Witness files  【incremental rebuild】
- **Verified**: witness sections are 6–12% of three mid-DAG CFS files and 100% of their `decide`s
  (e.g. CoherentDlogResidueVec: first decide at :1924 of 2032). Reduced scope after verification:
- **Do**: create `CFS/{CoherentDlogResidueVec,EHCoherentDlogModexpOracle,EHWiringPhiCharSumClose}DecideWitnesses.lean`
  (move ALL THREE witness zones of the oracle file, dropping collision-free `private`s), import
  them from `CFS.lean` so the re-checked-every-build contract is preserved; follow the existing
  `RippleCarryAdderDecideWitnesses` naming. **DROP the RealModexpAssembly leg** (its witnesses are
  consumed by an importer — not movable).

---

## 3. Critic findings (new, not covered above)

- **C1 (med)** — `Codegen/GateQasm.lean:240-258`: a top-level `#eval` does `IO.FS.writeFile` to a
  hard-coded `C:/tmp/qasm_demo/` **on the default build path** (9 importers incl. all 7 paper
  Codegen shims); build fails if the dir doesn't exist and performs I/O at elaboration. Move the
  demo block verbatim to an off-umbrella `GateQasmDemo.lean` (SysCallEmitDemo pattern).
- **C2 (low)** — Root junk: 6 TRACKED junk files (`_ccz_main_theorem.bak/.new`, `_refactor.py`,
  `_bench_errors.txt`, `emit_shor_demo.lean` — which imports the no-longer-existing
  `FormalRV.Corpus` and cannot compile — `emit_shor_distance_demo.lean`) + ~13 untracked unignored
  logs. One hygiene commit: `git rm` the six, extend `.gitignore` (`*.log`, `*.bak`, `/_*`).
- **C3 (med)** — `Shor/CFS` has **16 umbrella-only files (3,325 lines)** on the default build,
  incl. capstone iterations whose own headers declare them superseded (EHWeldedEndToEnd,
  EHWeldedEndToEndIdeal, …). Same triage as T11: superseded → on-demand Extensions umbrella (with
  a gap-map note that their gates leave the every-build contract); live leaves → keep.
- **C4 (med)** — CI was never audited: `lean-action@v1` with NO build-args on a ~16 GB runner while
  the lakefile sets `-M 8000` per worker at default parallelism (4 × 8 GB > RAM — the exact local
  failure mode). Add `build-args: "-j 2"` (2-line yml edit) and record the last-green SHA in the
  audit docs so "all headlines CI-built" is dated evidence.
- **C5 (low)** — Private-lemma discipline: 1.9% in Audit+CFS. Not a standalone sweep — fold into
  T09's split checklist (see there).

Negative results worth recording: no experimental scratch code on the build path (EHMulScratchPrep
is a real proof file — "scratch" = ancilla wires); Verifier/ and Qualtran/ are trivial; root
`_scratch_*.lean` files are outside the lean_lib.

## 4. Deferred (real, but not now) — keep with the plan
Codegen umbrella drop (measured at only +6/+2 modules — low value); CCZBlockBranch 220M-heartbeat
island (imported by nothing — ledger it); 42 file-wide maxHeartbeats in Audit/Gidney2025 → `in`-scope
opportunistically; LPTinyBasisFullCert maxHeartbeats-0 on default path (1-line, bundle with a QEC
session); semi-classical scCPhase cascade dedup (coordinate with the live recycled-QFT track);
coset-band 14-lemma 4× suite (high effort, active area — after reorg); CleanWiring↔EHWiringPeakLaw
mirror (parametrize only if a 3rd instantiation appears); wire-layout literal (167 hits/8 files) —
named-offset `Layout.lean` for NEW statements only, no retrofit; Core/PauliMatrixLaws (136 fin_cases
sites — max blast radius, sequence with a planned Core rebuild); UnaryLookupGateDerivations split;
PPM monolith splits; Shor/ root regroup (117 loose files, 99-import Shor.lean — after reorg);
Pinnacle L3_PPM → off-default Derived file; accepted-hard ledger count refresh (CodeKDerived 2→3,
L3_PPM 2→4+3, GadgetToLaS 23→21).
