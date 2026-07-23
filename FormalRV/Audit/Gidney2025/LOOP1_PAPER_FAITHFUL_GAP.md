# Gidney-2025 Loop-1: source-faithful `BaseCom` window — design note / blocker

**Status: milestone NOT closed, but the earlier BLOCKER DIAGNOSIS was WRONG and is retracted.**
A prior version of this note claimed the current circuit language "cannot express the
author's multi-target CCX/CZ resource model on a real semantic object". **That was
incorrect.** At the Logic level a multi-target Toffoli IS expressible today, with no new
`BaseUnitary` constructor — it is now **BUILT and fully proved** in
[`Loop1MultiTargetAND.lean`](Loop1MultiTargetAND.lean) (`loop1MultiTargetANDWrite : BaseCom`):
coherent off-diagonal `c_eval` semantics (branches may differ), cleanup ledger,
well-typedness + concrete witness, and **same-object** `comRVecComponentwiseUpper`
resources (literal `.t = 4` independent of #targets; measured uncompute 0 T; 1 CNOT/target;
1 meas). What remains is a **missing verified CONSTRUCTION + proof** (the split
power-product lookup, and the deferred-vent obligation), **not** new syntax.

"Loop 1 welded" is still **NOT** claimed — the full paper-faithful lookup + vent is not built.
Machine-checked companion: `Loop1PaperFaithfulGap.lean` (builds green, axiom-clean).

---

## A. Reuse matrix — reused theorem/object vs rejected surrogate

| Need | REUSED (real, proved) — file:line | REJECTED surrogate — why |
|---|---|---|
| Same-object pattern (coherent `c_eval` **and** `comRVec` on ONE `BaseCom`) | `gidneyAdderMeasuredPhys` + `gidneyAdderMeasuredPhys_outer_on_encoded` (MeasuredAdderCarryPhys.lean:535, 613) + `comRVec_gidneyAdderMeasuredPhys(_t)` (PhysMeasuredAdderCount.lean:342,360) | — (this is the gold standard to imitate) |
| Coherent off-diagonal lookup-add channel | `babbushLookupAddCohBennett` + `_channel` (MeasuredBabbushLookupAddShared.lean:64,83) — arbitrary superposition, heterogeneous addresses `v i` | `mWindowStep` (RealModexpPerWindow.lean:176): **basis-value-only**, Boolean measurement, **no** phase correction; count `(2^w−1)+(n+2)=95` |
| dlog table semantics / residue / accumulator | `dlogLoop1_value`, `dlogLoop1_reconstructs_residue` (DlogLoop1.lean:98,126) | `dlogLoop1`'s **Gray-code circuit** itself — not the final Gidney25 gadget (per task) |
| Multi-window fold | `accumulating_fold_bridge` (RealModexpFold.lean:94) — generic in step/Inv/contribution | — (deferred to next task, as instructed) |
| Deferred/shared vent (phase) model | `combinedPhaseF`, `sharedWordRelease` (MeasuredBabbushLookupAddShared.lean:277,296) | — its coherence `SharedReleasePerfectClear` is **OPEN** (see D) |
| Diagonal phaseup channel technique | `splitPhaseLookup_diagonal` (SplitPhaseFixup.lean:669) — phase `(−1)^(ctrl∧F(addr))`, Gray/one-hot walks, CZ leaves Clifford/T-free | equating its `42` Gray-walk Toffoli count with the official code's `8` AND count — **incommensurable**, not a delta (C) |
| **Multi-target Toffoli write (NEW, this task)** | [`loop1MultiTargetANDWrite`](Loop1MultiTargetAND.lean) — coherent off-diagonal `c_eval`, cleanup, well-typed, same-object `.t=4` resources | — (proves the Logic-level write IS expressible; retracts the old "not expressible" claim) |
| Per-window returns-clean invariant | `LoopStepInv` / `LoopStepInv_step` (RealModexpLoop1.lean:313,325) | **basis-only** cleanup; not a density/coherent ledger |
| Adaptive one-branch resource policy | `comRVecComponentwiseUpper` (BaseComResourceVector.lean:448) — componentwise-max at `meas` | — |

Files marked *RealModexp\** and *Shor/CFS/\** are another agent's active work; **only read**, never edited.

---

## B. Exact source transcription + every disagreement

**Loop-1 source operation** (`detailed_example_code.py:101-125`, `93-96`):
```python
def loop1(Q_dlog, ..., vent, ...):
    for j in range(num_windows1):
        Q_k   = Q_exponent[j*window1:][:window1]          # w1-qubit exponent window
        table = conf.lookup1[i, j].venting_into(vent[j])  # phase corrections DEFERRED into vent[j]
        Q_dlog += table[Q_k]                              # add looked-up value
# ... much later, after the whole outer-loop body (loops 2-4/unloop), a SINGLE phaseup:
for j in range(num_windows1):
    qpu.z(loop1_vent[j, Q_k])
```
So one window = **1 lookup + 1 addition**, with the lookup's measurement-uncompute phase
correction **vented** into a shared table and cleared **once, later** — shared between the
forward and uncompute `loop1` passes so corrections merge/cancel (4th optimization,
main.tex:962-970).

**Paper primitive costs** (main.tex:989-999): addition `n−1`; lookup `2^n−n−1`
(n = address bits); phaseup `√(2^n) ± O(n)` (**asymptotic, not exact**). **Paper Loop-1 window @
w=6, 32-bit acc:** lookup `2^6−6−1 = 57`, addition `32−1 = 31`, total `88` (+ a deferred phaseup —
main.tex gives only `√(2^n)±O(n)`; the exact `n=6` count `uncorrected_and = 8`, `CZ_multi_target = 11`
is from the official `_phaseup_imp.py:205-206`, **not** main.tex).

**Lookup / phaseup constructions** (main.tex:1441-1565): split address into two halves →
per-half **power product** via (wandering) AND gates → **multi-target Toffoli** (lookup) /
`√(2^n)` **multi-target CZ** (phaseup); multi-target Pauli products charged as one lattice-
surgery unit (main.tex:1488). Lookup uncompute → X-measure ancillas → corrections merged into
a **deferred** phaseup (main.tex:1563-1565).

**Source cross-check — official Zenodo `facto/` read DIRECTLY** (`code.zip`, DOI
10.5281/zenodo.15347487). ⚠ **Two incompatible Toffoli formulas coexist in the official code — a
genuine unresolved inconsistency** (width convention or bug). Both are **preserved** (an earlier note
of mine wrongly dismissed `black_box_costs` as "only a timing map" — it is not; it returns Toffoli
counts):
- **(a) Primitive cost-table scripts — agree with main.tex:** adder `ccz_states = n − 1`
  (`adder/main1_print_adder_cost_table.py:17`); lookup `assert ccz_states == (1<<n) − n − 1`
  (`lookup/main1_print_lookup_cost_table.py:25`).
- **(b) Aggregate `black_box_costs`** (`prep/_execution_config.py:869-898`, computes **both**
  `result["toffolis"]` and `result["microseconds"]`) — **smaller by one**: adder `tof = n − 2`;
  lookup `tof = N − N.bit_length() − 1`; for `N=2^n`, `N.bit_length()=n+1`, so `= 2^n − n − 2`. At
  **N=64 (n=6): 56, i.e. 57 − 1**. Whether `bit_length` vs `n` (width convention) or a bug is
  **unresolved**.
- **Phaseup:** main.tex:998 gives only `√(2^n) ± O(n)`. Official `phaseup/_phaseup_imp.py:205-206`,
  at n=6 (`h=3`): `uncorrected_and = ((2+n%2)<<h) − n − 2 = 8`, `CZ_multi_target = max(0,(1<<h)+n−3) = 11`.
  (aggregate uses `phaseflip_by_lookup: tof = isqrt(N) = √(2^n)`.)
- **Split lookup construction** (primitive `lookup/main1_print_lookup_cost_table.py:20-25`):
  `(p1−m1)+(p2−m2)` power-product ANDs `+ p1·p2` cross CCX; at n=6, `m1=m2=3`, `p=2^3−1=7` ⇒
  **`8 + 49 = 57 = 2^6−6−1`** (formula (a)), workspace `(2^3−3−1)·2 = 8`. The **three** lookup-ancilla
  figures — main.tex:996 `n−1 = 5`, script workspace `8`, `BaseCom` layout `8 stored + 1 scratch = 9`
  — are **different conventions, not claimed equal**.

---

## C. Semantic/resource theorems on the same object — status

The gold-standard pattern **already holds for the adder** (one `BaseCom`, both proved):
- coherent off-diagonal `c_eval`: `gidneyAdderMeasuredPhys_outer_on_encoded` (|f₁⟩⟨f₂|,
  branch-dependent carries);
- same-object `comRVec`: `comRVec_gidneyAdderMeasuredPhys` (`.t = 7(n+2)` ⇒ n+2 Toffoli).

For the **lookup-add window** it does **not** hold on any single paper-faithful object:
- `babbushLookupAddCohBennett_channel` gives the coherent off-diagonal channel — but on the
  **Bennett double-read** object (2 full reads `2·(2^w−1)`, no vent), and that object has **no**
  `comRVec` theorem yet.
- `mWindowStep` has a count but only a **basis-value** theorem and Boolean measurement — no
  coherence, no vented phase.

**Per-metric count comparisons** (`Loop1PaperFaithfulGap.lean`, axiom-clean; each rides a real
`toffoli_*`/`toffoliCount_*` theorem). HONEST SCOPE: the counted object is an `EGate`/`Gate`; its
coherent-semantics twin is a *separate* `BaseCom`. These are per-metric comparisons of one
implementation vs the paper formula — **not** same-object theorems, **not** impossibility proofs:

| Primitive | REAL object + proven count | Paper (main.tex) | Comparison |
|---|---|---|---|
| lookup (w=6) | `unaryQROMAt` (EGate) `2^6−1` = **63** (`toffoli_unaryQROMAt`) | `2^6−6−1` = 57 | **+6** (`= w`), VALID |
| addition (**CORRECTED**) | `gidneyAdderMeasured W` = **W** (`toffoli_gidneyAdderMeasured`) | **same-width** `W−1` | **+1** (32 vs 31) — earlier `+3` compared different widths |
| phaseup (**CORRECTED**) | `splitPhaseLookupSkeleton 3 3` = **42** (Gray/one-hot **conjunction walks**, CZ leaves Clifford/T-free) | `√(2^n) ± O(n)`; official code `n=6`: `uncorrected_and=8`, `CZ_multi_target=11` | **incommensurable** — `42` (Toffoli count of one construction) vs `8` (AND count of another); **not** a delta |

---

## D. Remaining blockers before folding Loop 1

0. **~~Multi-target write is not expressible~~ — RETRACTED.** The multi-target Toffoli write IS
   expressible at the Logic level with the existing gate set (Gidney-AND ; CNOT-fanout ; measured
   uncompute), now proved in [`Loop1MultiTargetAND.lean`](Loop1MultiTargetAND.lean) (coherent
   off-diagonal semantics, cleanup, well-typed, same-object `.t = 4` resources). No new
   `BaseUnitary` constructor is required for Logic-level semantics or Toffoli/T counting.

1. **The split power-product lookup — SYNTAX + full-object WELL-TYPEDNESS now BUILT; SEMANTICS/CLEANUP/RESOURCE still OPEN.**
   `splitLookup6Padded : BaseCom` is built in
   [`SplitLookup6Def.lean`](../../Arithmetic/PowerProductLookup/SplitLookup6Def.lean) from named pieces
   (4+4 stored products, 1 constant + 14 one-sided writes, **49 cross writes from the literal
   `lowMonos × highMonos` Cartesian product**, reverse measured cleanup), with `splitLookup6Padded_wellTyped`
   and `crossStages_length = 49` (`#verify_clean`). The paper's `−w` saving comes from this two-half
   power-product write STRUCTURE (each write is `O(1)` T). **Now also proved** (`SplitLookup6Semantics`,
   `#verify_clean`): ALL EIGHT composed-component `c_eval` channels — `crossWritesPadded_channel`
   (composes ALL 49 cross writes) + `crossFold_scratch_clean`, `constantWrite_channel`,
   `lowOnlyWrites_channel`, `highOnlyWrites_channel`, `computeLowProducts_channel`,
   `computeHighProducts_channel`, and the two measured-uncompute `cleanupHighProducts_channel` /
   `cleanupLowProducts_channel` (with clearing + frame ledgers) — plus Bridge A (`addrPos`), Bridge B
   (`coefficientWord_testBit`), and Bridge C (`lowProdAction_ctrl` / `highProdAction_ctrl` +
   preservation). **Also proved** (`SplitLookup6Supports`): the structural 64-support decomposition
   (`allSupports_toFinset` = `univ.powerset`, `allSupports_nodup`), the control⇔support bridge
   (`monoVal_iff_subset`), and fold-level preservation of the write folds. **Still open:** the
   output-bit action reduction, the full-object `c_eval (splitLookup6Padded …)` channel (composing all
   8 component channels + consuming `anf_eval_decodeReg`), the initialization/non-vacuity corollaries,
   and the same-object `.t = 4·57 = 228`.

2. **Paper-faithful single-lookup coherence is OPEN.** The single-lookup + deferred-vent form
   (cost `2^w−w−1` once) needs `SharedReleasePerfectClear`
   (MeasuredBabbushLookupAddShared.lean:310) — a `Prop`, **unproved anywhere** (the phase
   accumulates across the nested `2^W` measurement tree; harder than per-bit uncompute). The
   only proven coherent alternative is the Bennett double-read (2× the lookups).

3. **No same-object `comRVec` on any lookup-add `BaseCom`** yet (only EGate skeleton counts, the
   adder, and now the multi-target-AND brick). Even the Bennett coherent unit lacks a `comRVec`.

4. **Deferred vent placement.** A *closed one-window* semantic unit must either include the
   phaseup locally (not the paper's placement, and forgoes the forward/uncompute merge) or
   discharge the move-to-later soundness — which is exactly obligation (2).

5. **(Beyond Logic scope) lattice-surgery multi-target resource field.** Charging a multi-target
   Pauli product as ONE unit (main.tex:1488) is a *physical* reaction-depth/timing concern; it does
   **not** affect the Logic-level Toffoli/T count and is out of this milestone's scope.

**Next step, honestly scoped:** build the split power-product lookup (D.1) FROM the
`Loop1MultiTargetAND` brick, then discharge the vent (D.2). Do **not** fold `mWindowStep` (the wrong
surrogate) nor present the Bennett/`splitPhase` counts (63/42) as the paper's (57/8). When D.1/D.2
land, `accumulating_fold_bridge` + DlogLoop1's residue theorem give the multi-window fold.
