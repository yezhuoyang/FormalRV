/-
  FormalRV.Audit.Gidney2025.Loop1PaperFaithfulGap
  ==============================================================================
  DESIGN-NOTE / GAP LEDGER for the source-faithful Gidney-2025 Loop-1 window.
  ------------------------------------------------------------------------------
  This module is NOT a circuit.  It records the reuse surface + per-metric count
  comparisons for the source-faithful Loop-1 window.

  ## CORRECTION (a prior version of this note was WRONG)

  A prior version claimed the primary blocker was a STRUCTURAL EXPRESSIBILITY limit —
  that the current circuit language "cannot express the author's multi-target CCX/CZ
  resource model on a real semantic object".  THAT DIAGNOSIS WAS INCORRECT.  At the
  LOGIC level (Toffoli / T count + coherent density semantics) a multi-target Toffoli
  IS expressible today, with NO new `BaseUnitary` constructor:

      temporary Gidney AND (a,b)→c  ;  CNOT-fanout c → targets  ;  measured AND uncompute

  This is now BUILT and fully proved in `FormalRV/Audit/Gidney2025/Loop1MultiTargetAND.lean`
  (`loop1MultiTargetANDWrite : BaseCom`), with: coherent OFF-DIAGONAL `c_eval` semantics
  (branches may carry different control/AND values), a cleanup ledger, well-typedness +
  a concrete witness, and SAME-OBJECT `comRVecComponentwiseUpper` resources (literal
  `.t = 4` independent of #targets; measured uncompute 0 T; 1 CNOT / target; 1 meas).
  So the earlier "MISSING SYNTAX" / "not expressible" claim is RETRACTED.

  ## What is actually missing (a CONSTRUCTION + proof, not syntax)

    1. The paper's split POWER-PRODUCT lookup at `2^w − w − 1` temporary-AND units — a
       real construction built FROM multi-target-AND writes on a two-half power-product
       split.  SYNTAX + FULL-OBJECT WELL-TYPEDNESS now BUILT: `splitLookup6Padded : BaseCom`
       (`FormalRV.Arithmetic.PowerProductLookup.SplitLookup6Def`, `#verify_clean`) from named
       pieces (4+4 products, 1 constant + 14 one-sided writes, 49 Cartesian cross writes,
       reverse cleanup), with `splitLookup6Padded_wellTyped` and `crossStages_length = 49`.
       ALL EIGHT COMPOSED-COMPONENT `c_eval` channels are proved (`SplitLookup6Semantics`,
       `#verify_clean`): `crossWritesPadded_channel` (composes ALL 49 cross writes) +
       `crossFold_scratch_clean`, `constantWrite_channel`, `lowOnlyWrites_channel`,
       `highOnlyWrites_channel`, `computeLowProducts_channel`, `computeHighProducts_channel`, and the
       two measured-uncompute `cleanupHighProducts_channel`/`cleanupLowProducts_channel` (with clearing
       + frame ledgers); plus Bridge A (`addrPos`), Bridge B (`coefficientWord_testBit`, the ANF form),
       and Bridge C (`lowProdAction_ctrl`/`highProdAction_ctrl` + preservation).  Also proved
       (`SplitLookup6Supports`): the structural 64-support decomposition (`allSupports_toFinset` =
       `univ.powerset`), the control⇔support bridge (`monoVal_iff_subset`), and fold-level preservation.
       STILL OPEN: the OUTPUT-BIT ACTION reduction, the full-object `c_eval (splitLookup6Padded …)`
       channel (composing all 8 components + consuming `anf_eval_decodeReg`), the initialization/non-
       vacuity corollaries, and the same-object `.t = 4·57 = 228` resource.  (A `k`-target write costs `O(1)`
       T, so the `−w` saving is a matter of the write STRUCTURE, not of new syntax.)
    2. The paper-FAITHFUL single-lookup + DEFERRED VENT coherence — the OPEN obligation
       `SharedReleasePerfectClear` (`MeasuredBabbushLookupAddShared.lean:310`, a `Prop`,
       unproved).  The only PROVEN coherent lookup-add unit is the BENNETT double-read
       `babbushLookupAddCohBennett` (2 full reads, `2·(2^w−1)`), NOT the paper's count.
    3. A distinct LATTICE-SURGERY resource FIELD that charges a multi-target Pauli
       product as ONE unit (main.tex:1488) — this affects only reaction-depth / timing,
       is OUTSIDE the Logic scope, and does NOT block the Logic-level Toffoli/T count.

  ## The metric comparisons below (per-metric, NOT impossibility, NOT same-object)

  Three theorems compare a PARTICULAR existing syntactic implementation's proven count
  to the paper's declared formula.  Each is honest about being a per-metric comparison,
  NOT a proof of impossibility, and NOT a claim that the counted `EGate`/`Gate` object is
  the same object as its coherent-semantics `BaseCom` twin:
    • lookup: real `unaryQROMAt` (EGate) `2^w−1 = 63` vs paper `2^w−w−1 = 57` (`+6`, VALID);
    • adder (CORRECTED): SAME-WIDTH real `W` vs paper `W−1` = `+1` (was wrongly `+3`);
    • phaseup (CORRECTED): `42` (repo Gray/one-hot skeleton Toffoli) vs `8` (official-code
      AND count) — INCOMMENSURABLE metrics of DIFFERENT constructions, NOT a delta.

  No `sorry`/`admit`/`native_decide`/new axiom.  `#verify_clean`-gated.
-/
import FormalRV.Shor.MeasUncomputeAt
import FormalRV.Shor.SplitPhaseFixup
import FormalRV.Arithmetic.MeasuredAdder
import FormalRV.Shor.MeasuredBabbushLookupAddShared
import FormalRV.Shor.MeasuredAdderCarryPhys
import FormalRV.Shor.Resource.PhysMeasuredAdderCount
import FormalRV.Audit.Gidney2025.Modexp.Loop1.Loop1MultiTargetAND
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.Loop1PaperFaithfulGap

open FormalRV.Shor.MeasUncompute FormalRV.Shor.MeasUncomputeAt FormalRV.Shor.SplitPhaseFixup
open FormalRV.Arithmetic.MeasuredAdder FormalRV.Shor.WindowedCircuit

/-!
  ## §1  Per-metric count comparisons — a PARTICULAR implementation vs the paper's formula.
  Each theorem's FIRST conjunct is the repository's real, independently-proven circuit
  Toffoli count (it `rw`s a named `toffoli_*` / `toffoliCount_*` theorem); the remaining
  conjuncts state the paper formula and the literal difference.  HONEST SCOPE: the counted
  object is an `EGate` / `Gate` (via `EGate.toffoli` / `toffoliCount`); its coherent-semantics
  twin is a SEPARATE `BaseCom`.  So these are per-metric comparisons of one implementation vs
  the paper formula — NOT same-object semantic+resource theorems, and NOT impossibility proofs.

  ## Source cross-check — OFFICIAL Zenodo `facto/` read DIRECTLY (`code.zip`, DOI
  10.5281/zenodo.15347487).  ⚠ There are TWO INCOMPATIBLE Toffoli formulas in the official
  code — a genuine UNRESOLVED inconsistency (width convention or bug).  BOTH are preserved:

    (a) PRIMITIVE COST-TABLE scripts — AGREE with main.tex:
        • adder  `ccz_states = n − 1`        (`operations/adder/main1_print_adder_cost_table.py:17`);
        • lookup `ccz_states = 2^n − n − 1`   (`operations/lookup/main1_print_lookup_cost_table.py:25`,
          `assert ccz_states == (1 << n) − n − 1`).
    (b) AGGREGATE / black-box conversion `black_box_costs` (`prep/_execution_config.py:869-898`,
        which computes BOTH `result["toffolis"]` AND `result["microseconds"]` — so it is NOT merely
        a timing map; my earlier note calling it that was WRONG) — uses SMALLER-BY-ONE formulas:
        • adder  `tof = k["n"] − 2`                 ⇒ `n − 2`;
        • lookup `tof = N − N.bit_length() − 1`.  For `N = 2^n`, `N.bit_length() = n+1`, so this is
          `2^n − (n+1) − 1 = 2^n − n − 2`.  At `N = 64` (n=6): `64 − 7 − 1 = 56`, i.e. `57 − 1`.
    So detailed-primitive vs aggregate DISAGREE by exactly `−1` on both adder and lookup; whether
    this is a `bit_length` vs `n` width-convention mismatch or an implementation bug is UNRESOLVED.

    PHASEUP: main.tex:998 gives only `√(2^n) ± O(n)` (asymptotic, NOT exact).  Official
    `operations/phaseup/_phaseup_imp.py:205-206`, at n=6 (`h = n − n//2 = 3`):
    `uncorrected_and = ((2 + n%2) << h) − n − 2 = 8`, `CZ_multi_target = max(0,(1<<h)+n−3) = 11`.
    (aggregate `black_box_costs` uses `phaseflip_by_lookup: tof = isqrt(N) = √(2^n)`, another metric.)

    SPLIT LOOKUP CONSTRUCTION (primitive script `main1_print_lookup_cost_table.py:20-25`):
    `power_product_and_gates = (p1−m1)+(p2−m2)` + `multi_target_ccx_gates = p1·p2`; at n=6,
    `m1=m2=3`, `p = 2^3−1 = 7` ⇒ `8 + 49 = 57 = 2^6−6−1` (this is formula (a)); workspace
    `(2^3−3−1)·2 = 8`.  NOTE the THREE distinct lookup-ancilla figures — main.tex:996 `n−1 = 5`,
    detailed script workspace `8`, and a `BaseCom` layout `8 stored + 1 scratch = 9` — are DIFFERENT
    accounting conventions and are NOT claimed equal.
-/

/-- **LOOKUP — real `2^w−1` vs paper `2^w−w−1`; `+w` (`= 6` at `w=6`).  (Numerically VALID.)**
    The repository's real unary-iteration QROM read `unaryQROMAt` (an `EGate`) has PROVEN Toffoli
    count `2^w − 1` (`toffoli_unaryQROMAt`); at `w = 6` that is `63`.  The paper's declared lookup
    cost (main.tex:996) is `2^w − w − 1 = 57`.  The `+6` gap is the `−w` saving of the paper's split
    power-product construction.  HONEST SCOPE: this is a MISSING VERIFIED CONSTRUCTION, NOT a syntax
    limit — the multi-target-Toffoli write it is built from IS expressible today
    (`Loop1MultiTargetAND.lean`), and each such write costs `O(1)` T, so the `−w` saving is a matter
    of write STRUCTURE.  Also `unaryQROMAt` is the `EGate` counted here; its coherent-semantics twin
    is a separate `BaseCom` — so this is a per-metric comparison, not a same-object / impossibility
    theorem. -/
theorem loop1_lookup_count_vs_paper
    (pos : Nat → Nat) (W : Nat) (T : Nat → Nat) (addrBase ancBase ctrl base : Nat) :
    EGate.toffoli (unaryQROMAt pos W T addrBase ancBase 6 ctrl base) = 63
    ∧ (2 ^ 6 - 6 - 1 : Nat) = 57
    ∧ EGate.toffoli (unaryQROMAt pos W T addrBase ancBase 6 ctrl base) - (2 ^ 6 - 6 - 1) = 6 := by
  rw [toffoli_unaryQROMAt]; refine ⟨by decide, by decide, by decide⟩

/-- **PHASEUP (CORRECTED) — two DIFFERENT metrics of DIFFERENT constructions, NOT a same-circuit delta.**
    The earlier "42 = decomposed CZ" explanation was materially WRONG.  The repository's
    `splitPhaseLookupSkeleton 3 3` is a TWO-STAGE Gray/one-hot CONJUNCTION-WALK phaseup; its `42`
    Toffolis come from those AND / one-hot walks — NOT from decomposing CZ gates (its CZ leaves are
    Clifford / T-free, see `SplitPhaseFixup.lean:837`).  The paper's phaseup cost (main.tex:998) is
    `√(2^n) ± O(n)`, NOT an exact `√(2^n)`.  The OFFICIAL Gidney2025 Zenodo implementation's `n=6`
    estimate reports `uncorrected_and = 8` AND operations and `CZ_multi_target = 11` grouped
    multi-target CZ operations — so the `8` (`= √(2^6)`) is the code's exact NONLINEAR/AND count, NOT
    its number of multi-target CZ groups.  Therefore `42` (repo skeleton Toffoli count) and `8`
    (official AND count) measure DIFFERENT things about DIFFERENT constructions; the `42 − 8 = 34`
    below is NOT a same-circuit delta and does NOT establish impossibility.  The genuine gap is a
    missing verified CONSTRUCTION (the paper's split power-product phaseup with wandering ANDs +
    deferred CZ vent) — the multi-target-AND write in `Loop1MultiTargetAND.lean` is the first real
    brick toward it.  (This theorem is retained ONLY to record the two literal metrics.) -/
theorem loop1_phaseup_metrics (base : Nat) :
    toffoliCount (splitPhaseLookupSkeleton 3 3 base) = 42     -- repo skeleton Toffoli count (Gray/one-hot walks)
    ∧ Nat.sqrt (2 ^ 6) = 8                                   -- = official-code n=6 nonlinear/AND count
    ∧ toffoliCount (splitPhaseLookupSkeleton 3 3 base) - Nat.sqrt (2 ^ 6) = 34 := by  -- incommensurable, NOT a delta
  rw [toffoliCount_splitPhaseLookupSkeleton]
  refine ⟨by decide, by norm_num [Nat.sqrt], ?_⟩
  rw [show Nat.sqrt (2 ^ 6) = 8 from by norm_num [Nat.sqrt]]; decide

/-- **ADDITION delta (CORRECTED) — SAME-WIDTH: real measured adder `W` vs paper `W−1`; `+1`.**
    The earlier `+3` was WRONG — it compared DIFFERENT widths (real `n+2` vs paper `n−1`).  On a
    width-`W` register the repository's real measured Gidney adder `gidneyAdderMeasured W` has PROVEN
    Toffoli count `W` (`toffoli_gidneyAdderMeasured`); the paper's declared addition cost for the SAME
    width `W` is `W − 1` (main.tex:993).  So the real count exceeds the paper by EXACTLY `+1` (the
    measured-uncompute's extra Toffoli vs a plain adder), NOT `+3`.  Concretely the 32-bit accumulator
    adder costs `32` vs the paper's `31`.  (The `+2` runway padding — using width `n+2` for an `n`-bit
    accumulator — is a SEPARATE, orthogonal modeling choice, NOT part of this per-width delta.) -/
theorem loop1_adder_count_vs_paper (n q_start : Nat) :
    EGate.toffoli (gidneyAdderMeasured (n + 2) q_start) = n + 2      -- real, width n+2
    ∧ (n + 2) - ((n + 2) - 1) = 1                                    -- vs paper for the SAME width; delta +1
    ∧ EGate.toffoli (gidneyAdderMeasured 32 q_start) = 32            -- concrete: real 32-bit adder = 32
    ∧ (32 : Nat) - 31 = 1 := by                                     -- vs paper 31; delta +1
  refine ⟨toffoli_gidneyAdderMeasured n q_start, by omega, ?_, by decide⟩
  simpa using toffoli_gidneyAdderMeasured 30 q_start

/-!
  ## §2  Reuse-surface ledger — the REAL proved objects this milestone would build on.
  These `#check`s pin the exact type of each reusable anchor (they compile ⇒ the
  claims in the design note are accurate) and expose the ONE open obligation.
-/

-- The GOLD-STANDARD same-object pattern (to imitate): ONE `BaseCom` with BOTH a
-- coherent off-diagonal density channel AND a same-object `comRVec` (the adder).
#check @FormalRV.Shor.MeasuredAdderCarryPhys.gidneyAdderMeasuredPhys_outer_on_encoded
#check @FormalRV.Shor.Resource.PhysMeasuredAdderCount.comRVec_gidneyAdderMeasuredPhys_t

-- The PROVEN coherent lookup-ADD unit — but the BENNETT double-read fallback (2 reads),
-- and it currently has NO same-object `comRVec` theorem.
#check @FormalRV.Shor.MeasuredBabbushLookupAddShared.babbushLookupAddCohBennett
#check @FormalRV.Shor.MeasuredBabbushLookupAddShared.babbushLookupAddCohBennett_channel

-- The paper-FAITHFUL single-lookup + deferred-vent coherence — an OPEN `Prop`
-- obligation, NOT a theorem (unproved anywhere in the repo).
#check @FormalRV.Shor.MeasuredBabbushLookupAddShared.SharedReleasePerfectClear

-- ★ THE NEW MULTI-TARGET WRITE BRICK — machine-checked proof that the Logic-level
-- multi-target Toffoli write IS expressible (retracts the old "not expressible" claim).
-- These `#check`s compile ⇒ the theorems exist with these types (not documentation-only).
#check @FormalRV.Audit.Gidney2025.Loop1MultiTargetAND.loop1MultiTargetANDWrite_channel
#check @FormalRV.Audit.Gidney2025.Loop1MultiTargetAND.loop1MultiTargetANDWrite_channel_cleanup
#check @FormalRV.Audit.Gidney2025.Loop1MultiTargetAND.loop1MultiTargetANDWrite_wellTyped
#check @FormalRV.Audit.Gidney2025.Loop1MultiTargetAND.loop1MultiTargetANDWrite_resource_projections
#check @FormalRV.Audit.Gidney2025.Loop1MultiTargetAND.loop1MultiTargetANDWrite_nonvacuous

end FormalRV.Audit.Gidney2025.Loop1PaperFaithfulGap

/-!
  ## §3  ANTI-CHEAT GATE — the grounded delta theorems are axiom-clean
  (⊆ {propext, Classical.choice, Quot.sound}).  No `sorry`/`native_decide`/new axiom.
-/
#verify_clean FormalRV.Audit.Gidney2025.Loop1PaperFaithfulGap.loop1_lookup_count_vs_paper
#verify_clean FormalRV.Audit.Gidney2025.Loop1PaperFaithfulGap.loop1_phaseup_metrics
#verify_clean FormalRV.Audit.Gidney2025.Loop1PaperFaithfulGap.loop1_adder_count_vs_paper
