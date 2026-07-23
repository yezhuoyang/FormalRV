/-
  FormalRV.Audit.GidneyEkera2021.EHFlatLadderEndToEnd
  ════════════════════════════════════════════════════════════════════════════
  CIRCUIT-LEVEL Ekerå–Håstad end-to-end on the REAL flat exact ladder — the first
  end-to-end IN THIS DEVELOPMENT to tie the ACTUAL syntactic `ladderThenQFT` circuit
  (not the integer `ehProb` ledger) to the DETERMINISTIC RSA factor-recovery step,
  resting on `EHNoWrap` as the sole ANALYTIC assumption (the multi-run capstone additionally carries the
  satisfiable GE2021 register regime `m + 2s + 2 ≤ s·ℓ` and mechanical circuit-schedule side-conditions —
  see the scope note).  (The recovery half is the classical post-processing
  `d = a+b ⟹ N = (2a+1)(2b+1)` quadratic, given a good measurement; see the scope note.)

  This is the circuit-level analog of the ledger-level `ehShor_endToEnd`
  (`Gidney2025/EkeraEndToEnd.lean`, which is stated on `ehProb`).  It assembles the
  machinery built this session — the oracle-Born weld
  (`EHOracleBornWeld.ehFaithfulOracle_measurement_eq_ehCircuitMeasProb_of_noWrap`)
  and the fibre reindex — into a single success statement on the real circuit:

    • CIRCUIT per-run `≥ 1/8` under `EHNoWrap`:
        `EHNoWrapReindex.ehComposedCircuit_per_run_ge_eighth_of_noWrap` — the ACTUAL
        `ladderThenQFT` circuit's summed good-outcome measurement probability
        `∑_{good j} composedGoodMeasProb …` is `≥ 1/8` (`composedGoodMeasProb` is the
        real circuit's Born probability, NOT the `ehProb` ledger);
    • FACTOR recovery (deterministic): `Gidney2025.EkeraHastad.ekera_recover_actual` —
        the short DL `d = a+b` yields `N = (2a+1)(2b+1)`'s factors via the quadratic.

  ──────────────────────────────────────────────────────────────────────────────
  ★ HONEST SCOPE.
  • This is the FLAT EXACT windowed-modexp ladder `ladderThenQFT` — the faithful
    correctness oracle — resting on `EHNoWrap S` (`2^(ℓ+m)+2^ℓ·d ≤ S.r`, a lower bound
    on the multiplicative order `S.r`, satisfiable with GE2021's `ℓ = m − 20`) as the sole ANALYTIC
    assumption.  The MULTI-RUN capstone additionally carries the register regime `m + 2s + 2 ≤ s·ℓ`
    (a satisfiable arithmetic side-condition GE2021 meets, `1030 ≤ 2008`; the separating fraction it
    powers is discharged UNCONDITIONALLY) and the mechanical circuit-schedule / inverse side-conditions
    (`hw, hbits, hN2, hg, hyi`) — none of which is a hidden analytic gap.
    It is NOT the ≥ 1/16 approximate in-place fold
    `ehTwoBaseWindowedInPlaceReducedFoldAtMul`, and NOT the resource-optimized
    gray/coset/runway circuit whose ~20M-qubit count is quoted for RSA-2048 — those
    are SEPARATE welds / SEPARATE syntactic objects.  No qubit count is claimed here.
  • The recovery half uses the REAL recovery functions (`ehRecover` / `ehMultiRecover`),
    NOT the idealized `hrecover := fun _ => d`.  Regime:
      – SINGLE-RUN (`ehRecover_eq_d`, `EHSeparating`) is proven below, but `EHSeparating`
        is only NON-VACUOUS for `ℓ ≥ m` (Dirichlet); it is VACUOUS at GE2021's `ℓ = m−20`.
        So `ge2021_flatLadder_recovery_single_run` is an honest demonstration for the
        `ℓ ≥ m` regime.
      – MULTI-RUN (GE2021's `ℓ = m − 20`) is the paper's actual regime, and is now PROVEN
        below (`eh_multiSeparating_success_ge`, `ge2021_flatLadder_multiRun_end_to_end`):
        the recovery is the REAL `ehMultiRecover_eq_d` on an `EHMultiSeparating` tuple of
        good pairs, and the separating fraction is `eh_multiSeparating_fraction_holds_uncond`
        (≥ 1/2 of `s`-tuples separate, in the regime `m + 2s + 2 ≤ s·ℓ`, which GE2021's
        `m=1024, ℓ=1004, s=2` satisfies: `1030 ≤ 2008`).  NO `ℓ ≥ m` restriction; NO
        idealized `fun _ => d`.

  ★ INDEPENDENT-RUNS MODEL (stated explicitly — an honest model, not a hidden assumption).
    The multi-run success mass is the PRODUCT `∏ i, composedGoodMeasProb … (J i)` of the
    single-run circuit probabilities, summed over separating good first-register tuples `J`.
    This is the STANDARD independent-executions model: `s` independent runs of the flat
    ladder circuit, the `i`-th landing on the good outcome `(J i, kPair … (J i))` with
    probability `composedGoodMeasProb … (J i)`; the joint probability of the tuple factors as
    the product.  Summing over separating good tuples (using the canonical partner `kPair`)
    lower-bounds the probability that the `s` outcomes form a separating good tuple — on which
    `ehMultiRecover` provably returns `d`.  The bound is a POSITIVE constant `(1/2)(1/8)^s`
    (`≥ 1/128` for GE2021's `s = 2`); it is NOT independent of `s` (it decays as `(1/8)^s`),
    matching the paper's poly-many repetitions.

  Everything below is a term-mode ASSEMBLY of already-proven, kernel-clean theorems;
  nothing is re-proved and no obligation is faked.
-/
import FormalRV.Audit.GidneyEkera2021.Setting.EHNoWrapReindex
import FormalRV.Audit.GidneyEkera2021.Oracle.OracleWeld.EHComposedCircuitWeld
import FormalRV.Audit.GidneyEkera2021.Capstone.EkeraHastadEndToEnd
import FormalRV.Shor.EkeraHastad.EkeraHastad
import FormalRV.Shor.EkeraHastad.EkeraEndToEnd
import FormalRV.Shor.EkeraHastad.EHRecovery
import FormalRV.Shor.EkeraHastad.EHMultiRunSeparating
import FormalRV.Shor.EkeraHastad.EkeraCombinatorics
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHFlatLadderEndToEnd

open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld
  (EHWeldSetting EHNoWrap GoodGroupFibreSumBound GoodGroupFibreSumBound_of_domination groupGoodMeasProb)
open FormalRV.Audit.GidneyEkera2021.EHComposedCircuitWeld (composedGoodMeasProb composedGoodMeasProb_eq)
open FormalRV.Audit.GidneyEkera2021.EHNoWrapReindex
  (ehComposedCircuit_per_run_ge_eighth_of_noWrap GroupDominatesEhProb_of_noWrap)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadEndToEnd (weldWitnessRSA weldWitnessRSA_noWrap)
open FormalRV.Shor.EkeraHastad.EkeraHastad (ekera_recover_actual EHGoodPair)
open FormalRV.Shor.EkeraHastad.EkeraEndToEnd (goodOutcomes kPair kPair_good)
open FormalRV.Shor.EkeraHastad.EHRecovery (EHSeparating ehRecover ehRecover_eq_d)
open FormalRV.Shor.EkeraHastad.EHMultiRunSeparating
  (sepGoodTuples goodTuples sepGoodTuples_subset EHMultiSeparating ehMultiRecover ehMultiRecover_eq_d
   eh_multiSeparating_fraction_holds_uncond card_filter_fin_eq_range EHMultiSeparatingFractionBound)
open FormalRV.Shor.EkeraHastad.EkeraCombinatorics (count_good_pairs_lower_bound_general)

/-- **★ PART A — CIRCUIT-LEVEL EH END-TO-END on the real flat ladder (per run). ★**
    The ACTUAL syntactic `ladderThenQFT` circuit (flat windowed-modexp ladder ; lifted
    two-register QFT) on the all-ones footprint, measured in the control registers,
    observes a good outcome with summed probability `≥ 1/8` — UNDER the paper-faithful
    `EHNoWrap S` — AND, once the short DL `d = a+b` is in hand, the factors of
    `N = (2a+1)(2b+1)` come out of the quadratic.  This is the honest circuit-level
    analog of the ledger-level `ehShor_endToEnd`: the probabilistic half is on
    `composedGoodMeasProb` (the REAL circuit Born probability, not `ehProb`), and the
    deterministic half is `ekera_recover_actual`.  Pure assembly of
    `ehComposedCircuit_per_run_ge_eighth_of_noWrap` + `ekera_recover_actual`. -/
theorem ge2021_flatLadder_circuit_end_to_end
    (S : EHWeldSetting) (w numWin ginv y_inv_inv : ℕ)
    (hw : 0 < w) (hbits : numWin * w = S.bits) (hN2 : 2 * S.N ≤ 2 ^ S.bits)
    (hg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hnw : EHNoWrap S)
    (a b : ℕ) (hab : b ≤ a) (hd : S.d = a + b) (hN : S.N = (2 * a + 1) * (2 * b + 1)) :
    (1 / 8 : ℝ) ≤ ∑ j ∈ goodOutcomes S.ℓ S.m S.d, composedGoodMeasProb S w numWin ginv y_inv_inv j
      ∧ ((S.d + 1) + ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * a + 1
          ∧ (S.d + 1) - ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * b + 1) :=
  ⟨ehComposedCircuit_per_run_ge_eighth_of_noWrap S w numWin ginv y_inv_inv hw hbits hN2 hg hyi hnw,
    ekera_recover_actual hab hd hN⟩

/-- **★ NON-VACUITY at a DISTINCT-PRIME RSA instance (`N = 143 = 11·13`). ★**  Part A is
    INHABITED at the concrete `weldWitnessRSA` setting (`ℓ=1, m=4, d=11, g=2, N=143, r=60`;
    `EHNoWrap` = `54 ≤ 60`), with window schedule `w=7, numWin=14` (`numWin·w = 98 = bits`),
    inverses `ginv=72`, `y_inv_inv=46`, and `a=6, b=5` (`d = 6+5`, `N = 13·11`).  Every side
    condition is `decide`-checked, so the circuit-level end-to-end is not vacuously true. -/
theorem ge2021_flatLadder_circuit_end_to_end_weldWitnessRSA :
    (1 / 8 : ℝ) ≤ ∑ j ∈ goodOutcomes weldWitnessRSA.ℓ weldWitnessRSA.m weldWitnessRSA.d,
        composedGoodMeasProb weldWitnessRSA 7 14 72 46 j
      ∧ ((weldWitnessRSA.d + 1)
            + ((weldWitnessRSA.d + 1) * (weldWitnessRSA.d + 1) - weldWitnessRSA.N).sqrt = 2 * 6 + 1
          ∧ (weldWitnessRSA.d + 1)
            - ((weldWitnessRSA.d + 1) * (weldWitnessRSA.d + 1) - weldWitnessRSA.N).sqrt = 2 * 5 + 1) :=
  ge2021_flatLadder_circuit_end_to_end weldWitnessRSA 7 14 72 46
    (by decide) (by decide)
    (by
      have hN : weldWitnessRSA.N = 143 := rfl
      have hb : weldWitnessRSA.bits = 98 := rfl
      rw [hN, hb]
      calc 2 * 143 ≤ 2 ^ 9 := by norm_num
        _ ≤ 2 ^ 98 := Nat.pow_le_pow_right (by norm_num) (by norm_num))
    (by decide) (by decide) weldWitnessRSA_noWrap
    6 5 (by decide) (by decide) (by decide)

/-- **★ PART B — CIRCUIT MEASUREMENT → REAL recovery → FACTORS (single-run, `ℓ ≥ m`). ★**
    For a good SEPARATING first-register outcome `j`, the genuine measurement-derived
    recovery `ehRecover S.m S.ℓ j (kPair …)` PROVABLY returns the true short DL `S.d`
    (`ehRecover_eq_d`, replacing the idealized `fun _ => d`), and then `ekera_recover_actual`
    yields the factors — while the circuit still observes a good outcome with prob `≥ 1/8`.
    This is the honest measurement→`d`→factors chain on the real flat ladder.

    ⚠️ SCOPE: `EHSeparating S.m S.ℓ j` is only NON-VACUOUS for `ℓ ≥ m` (Dirichlet); at
    GE2021's `ℓ = m − 20` the separating outcome must be obtained JOINTLY over `s` runs
    (multi-run `ehMultiRecover_eq_d` + `eh_multiSeparating_fraction_holds_uncond`; see the
    named statement at the bottom of this file). -/
theorem ge2021_flatLadder_recovery_single_run
    (S : EHWeldSetting) (w numWin ginv y_inv_inv : ℕ)
    (hw : 0 < w) (hbits : numWin * w = S.bits) (hN2 : 2 * S.N ≤ 2 ^ S.bits)
    (hg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hnw : EHNoWrap S)
    (a b : ℕ) (hab : b ≤ a) (hd : S.d = a + b) (hN : S.N = (2 * a + 1) * (2 * b + 1))
    (j : ℕ) (hjgood : j ∈ goodOutcomes S.ℓ S.m S.d) (hsep : EHSeparating S.m S.ℓ j) :
    (1 / 8 : ℝ) ≤ ∑ j' ∈ goodOutcomes S.ℓ S.m S.d, composedGoodMeasProb S w numWin ginv y_inv_inv j'
      ∧ ehRecover S.m S.ℓ j (kPair S.ℓ S.m S.d j) = S.d
      ∧ ((S.d + 1) + ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * a + 1
          ∧ (S.d + 1) - ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * b + 1) :=
  ⟨ehComposedCircuit_per_run_ge_eighth_of_noWrap S w numWin ginv y_inv_inv hw hbits hN2 hg hyi hnw,
    ehRecover_eq_d S.m S.ℓ S.d j (kPair S.ℓ S.m S.d j) S.h_ℓ S.h_m S.h_dlt hsep
      (kPair_good S.ℓ S.m S.d j hjgood),
    ekera_recover_actual hab hd hN⟩

#verify_clean
  FormalRV.Audit.GidneyEkera2021.EHFlatLadderEndToEnd.ge2021_flatLadder_circuit_end_to_end
#verify_clean
  FormalRV.Audit.GidneyEkera2021.EHFlatLadderEndToEnd.ge2021_flatLadder_circuit_end_to_end_weldWitnessRSA
#verify_clean
  FormalRV.Audit.GidneyEkera2021.EHFlatLadderEndToEnd.ge2021_flatLadder_recovery_single_run

/-! ## PART 1 — the MULTI-RUN SUCCESS BOUND (the one new result). -/

/-- **★★ PART 1 — MULTI-RUN circuit success mass `≥ (1/2)(1/8)^s` on separating good tuples. ★★**
    Under `EHNoWrap` and the separating-fraction regime `m + 2s + 2 ≤ s·ℓ` (GE2021's `ℓ = m − 20`),
    the total INDEPENDENT-RUNS success mass — the product `∏ i, composedGoodMeasProb … (J i)` of the
    single-run flat-ladder circuit probabilities, summed over separating good first-register tuples
    `J` (using the canonical partner `kPair`) — is at least `(1/2)(1/8)^s`, a POSITIVE constant.

    New Finset sum/product arithmetic; assembles three PROVEN facts and nothing quantum-new:
      (a) per-run floor: for a good `j`, `composedGoodMeasProb … j = groupGoodMeasProb S j ≥
          2^(-(ℓ+m+2))` (`composedGoodMeasProb_eq` + `GoodGroupFibreSumBound`, the latter from
          `EHNoWrap` via `GroupDominatesEhProb_of_noWrap`), so each tuple's product `≥ 2^(-s(ℓ+m+2))`;
      (b) count: `#sepGoodTuples ≥ (1/2)·#goodTuples ≥ (1/2)·(2^(ℓ+m-1))^s`
          (`eh_multiSeparating_fraction_holds_uncond` + the good-tuple count = `(#good j)^s`);
      (c) `(1/2)·(2^(ℓ+m-1))^s · (2^(-(ℓ+m+2)))^s = (1/2)·2^(-3s) = (1/2)(1/8)^s`.
    For GE2021's `s = 2` this is `≥ 1/128`. -/
theorem eh_multiSeparating_success_ge
    (S : EHWeldSetting) (w numWin ginv y_inv_inv s : ℕ)
    (hw : 0 < w) (hbits : numWin * w = S.bits) (hN2 : 2 * S.N ≤ 2 ^ S.bits)
    (hg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hnw : EHNoWrap S) (hs : 1 ≤ s) (hregime : S.m + 2 * s + 2 ≤ s * S.ℓ) :
    (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ s ≤
      ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d,
        ∏ i : Fin s, composedGoodMeasProb S w numWin ginv y_inv_inv (J i : ℕ) := by
  classical
  -- (a) per-run circuit floor from the no-wrap fibre bound
  have hGGFSB : GoodGroupFibreSumBound S :=
    GoodGroupFibreSumBound_of_domination S (GroupDominatesEhProb_of_noWrap S hnw)
  have hcirc_eq : composedGoodMeasProb S w numWin ginv y_inv_inv = groupGoodMeasProb S :=
    composedGoodMeasProb_eq S w numWin ginv y_inv_inv hw hbits hN2 hg hyi
  have hfloor : ∀ j ∈ goodOutcomes S.ℓ S.m S.d,
      (2 : ℝ) ^ (-(S.ℓ + S.m + 2 : ℤ)) ≤ composedGoodMeasProb S w numWin ginv y_inv_inv j := by
    intro j hj
    rw [congrFun hcirc_eq j]
    unfold groupGoodMeasProb
    rw [dif_pos hj]
    exact hGGFSB j hj
  -- every entry of a separating good tuple is a good outcome
  have hmemgood : ∀ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∀ i : Fin s,
      (J i : ℕ) ∈ goodOutcomes S.ℓ S.m S.d := by
    intro J hJ i
    have hJg : J ∈ goodTuples S.m S.ℓ s S.d := sepGoodTuples_subset S.m S.ℓ s S.d hJ
    rw [goodTuples, Finset.mem_filter] at hJg
    rw [goodOutcomes, Finset.mem_filter, Finset.mem_range]
    exact ⟨(J i).isLt, hJg.2 i⟩
  -- per-tuple product floor: 2^(-s(ℓ+m+2)) = (floor)^s ≤ ∏ i, composedGoodMeasProb (J i)
  have hprod : ∀ J ∈ sepGoodTuples S.m S.ℓ s S.d,
      ((2 : ℝ) ^ (-(S.ℓ + S.m + 2 : ℤ))) ^ s
        ≤ ∏ i : Fin s, composedGoodMeasProb S w numWin ginv y_inv_inv (J i : ℕ) := by
    intro J hJ
    calc ((2 : ℝ) ^ (-(S.ℓ + S.m + 2 : ℤ))) ^ s
        = ∏ _i : Fin s, (2 : ℝ) ^ (-(S.ℓ + S.m + 2 : ℤ)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ i : Fin s, composedGoodMeasProb S w numWin ginv y_inv_inv (J i : ℕ) :=
          Finset.prod_le_prod (fun i _ => by positivity)
            (fun i _ => hfloor (J i : ℕ) (hmemgood J hJ i))
  -- sum ≥ #sepGoodTuples · (floor)^s
  have hsum : ((sepGoodTuples S.m S.ℓ s S.d).card : ℝ) * ((2 : ℝ) ^ (-(S.ℓ + S.m + 2 : ℤ))) ^ s
      ≤ ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d,
          ∏ i : Fin s, composedGoodMeasProb S w numWin ginv y_inv_inv (J i : ℕ) := by
    calc ((sepGoodTuples S.m S.ℓ s S.d).card : ℝ) * ((2 : ℝ) ^ (-(S.ℓ + S.m + 2 : ℤ))) ^ s
        = ∑ _J ∈ sepGoodTuples S.m S.ℓ s S.d, ((2 : ℝ) ^ (-(S.ℓ + S.m + 2 : ℤ))) ^ s := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d,
            ∏ i : Fin s, composedGoodMeasProb S w numWin ginv y_inv_inv (J i : ℕ) :=
          Finset.sum_le_sum hprod
  -- (b) #goodTuples = (#good j)^s ≥ (2^(ℓ+m-1))^s
  have hGTcount : (2 ^ (S.ℓ + S.m - 1)) ^ s ≤ (goodTuples S.m S.ℓ s S.d).card := by
    have piconst : ∀ (t : Finset (Fin (2 ^ (S.ℓ + S.m)))),
        (Fintype.piFinset (fun _ : Fin s => t)).card = t.card ^ s := by
      intro t
      rw [Fintype.card_piFinset]
      simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hGTpi : goodTuples S.m S.ℓ s S.d
        = Fintype.piFinset (fun _ : Fin s =>
            (Finset.univ : Finset (Fin (2 ^ (S.ℓ + S.m)))).filter
              (fun x : Fin (2 ^ (S.ℓ + S.m)) =>
                ∃ k : ℕ, k < 2 ^ S.ℓ ∧ EHGoodPair S.m S.ℓ S.d (x : ℕ) k)) := by
      ext J
      simp only [goodTuples, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    have hGJlb : 2 ^ (S.ℓ + S.m - 1) ≤
        ((Finset.univ : Finset (Fin (2 ^ (S.ℓ + S.m)))).filter
          (fun x : Fin (2 ^ (S.ℓ + S.m)) =>
            ∃ k : ℕ, k < 2 ^ S.ℓ ∧ EHGoodPair S.m S.ℓ S.d (x : ℕ) k)).card := by
      rw [card_filter_fin_eq_range (fun j => ∃ k : ℕ, k < 2 ^ S.ℓ ∧ EHGoodPair S.m S.ℓ S.d j k)]
      exact count_good_pairs_lower_bound_general S.d S.m S.ℓ S.h_m S.h_d0 S.h_dlt
    rw [hGTpi, piconst]
    exact Nat.pow_le_pow_left hGJlb s
  -- fraction: (1/2)·#goodTuples ≤ #sepGoodTuples
  have hfrac : (1 / 2 : ℝ) * ((goodTuples S.m S.ℓ s S.d).card : ℝ)
      ≤ ((sepGoodTuples S.m S.ℓ s S.d).card : ℝ) :=
    eh_multiSeparating_fraction_holds_uncond S.m S.ℓ s S.d S.h_ℓ S.h_m S.h_d0 S.h_dlt hs hregime
  have hGTcast : ((2 : ℝ) ^ (S.ℓ + S.m - 1)) ^ s ≤ ((goodTuples S.m S.ℓ s S.d).card : ℝ) := by
    exact_mod_cast hGTcount
  have hScard : (1 / 2 : ℝ) * ((2 : ℝ) ^ (S.ℓ + S.m - 1)) ^ s
      ≤ ((sepGoodTuples S.m S.ℓ s S.d).card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hGTcast (by norm_num)) hfrac
  -- (c) (1/2)(1/8)^s = (1/2)·(2^(ℓ+m-1))^s · (floor)^s
  have hnum : ((2 : ℝ) ^ (S.ℓ + S.m - 1)) ^ s * ((2 : ℝ) ^ (-(S.ℓ + S.m + 2 : ℤ))) ^ s
      = (1 / 8 : ℝ) ^ s := by
    rw [← mul_pow]
    congr 1
    rw [← zpow_natCast (2 : ℝ) (S.ℓ + S.m - 1), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        show ((S.ℓ + S.m - 1 : ℕ) : ℤ) + (-(S.ℓ + S.m + 2 : ℤ)) = -3 by (have := S.h_ℓ; omega)]
    norm_num
  calc (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ s
      = (1 / 2 : ℝ) * (((2 : ℝ) ^ (S.ℓ + S.m - 1)) ^ s * ((2 : ℝ) ^ (-(S.ℓ + S.m + 2 : ℤ))) ^ s) := by
        rw [hnum]
    _ = ((1 / 2 : ℝ) * ((2 : ℝ) ^ (S.ℓ + S.m - 1)) ^ s) * ((2 : ℝ) ^ (-(S.ℓ + S.m + 2 : ℤ))) ^ s := by
        ring
    _ ≤ ((sepGoodTuples S.m S.ℓ s S.d).card : ℝ) * ((2 : ℝ) ^ (-(S.ℓ + S.m + 2 : ℤ))) ^ s :=
        mul_le_mul_of_nonneg_right hScard (by positivity)
    _ ≤ ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d,
          ∏ i : Fin s, composedGoodMeasProb S w numWin ginv y_inv_inv (J i : ℕ) := hsum

/-! ## PART 2 — the FULL GE2021-regime (ℓ = m−20) end-to-end capstone. -/

/-- **★★★ PART 2 — GE2021-REGIME MULTI-RUN CIRCUIT END-TO-END. ★★★**  For GE2021's actual regime
    `ℓ = m − 20` (the register regime `m + 2s + 2 ≤ s·ℓ`, a satisfiable arithmetic side-condition
    GE2021 meets: `1030 ≤ 2008`), with `EHNoWrap` as the sole ANALYTIC assumption (plus mechanical
    circuit-schedule / inverse side-conditions `hw, hbits, hN2, hg, hyi`): with probability `≥ (1/2)(1/8)^s`
    (a positive constant, `≥ 1/128` for `s = 2`) the `s` INDEPENDENT runs of the ACTUAL flat ladder
    circuit yield a separating good first-register tuple (Part 1); on EVERY such tuple the REAL
    multi-run recovery `ehMultiRecover` PROVABLY returns the true short DL `S.d` (not `fun _ => d`);
    and from `d = a+b` the RSA factors of `N = (2a+1)(2b+1)` come out of the quadratic
    (`ekera_recover_actual`).  NO `ℓ ≥ m` restriction — this is the paper-faithful ℓ<m regime.

    Pure assembly of `eh_multiSeparating_success_ge` (Part 1), `ehMultiRecover_eq_d` (real recovery),
    and `ekera_recover_actual` (factors).  Recovery conjunct quantifies over ALL good partners `K`.
    Still the FLAT EXACT ladder (with `EHNoWrap` the sole analytic assumption, `hregime` a satisfiable
    register-size side-condition) — NOT the ≥ 1/16 approximate in-place fold nor the resource-optimized
    circuit; no qubit count claimed. -/
theorem ge2021_flatLadder_multiRun_end_to_end
    (S : EHWeldSetting) (w numWin ginv y_inv_inv s : ℕ)
    (hw : 0 < w) (hbits : numWin * w = S.bits) (hN2 : 2 * S.N ≤ 2 ^ S.bits)
    (hg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hnw : EHNoWrap S) (hs : 1 ≤ s) (hregime : S.m + 2 * s + 2 ≤ s * S.ℓ)
    (a b : ℕ) (hab : b ≤ a) (hd : S.d = a + b) (hN : S.N = (2 * a + 1) * (2 * b + 1)) :
    (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ s ≤
        ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d,
          ∏ i : Fin s, composedGoodMeasProb S w numWin ginv y_inv_inv (J i : ℕ)
      ∧ (∀ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∀ K : Fin s → ℕ,
          (∀ i, EHGoodPair S.m S.ℓ S.d (J i : ℕ) (K i)) →
            ehMultiRecover S.m S.ℓ s (fun i => (J i : ℕ)) K = S.d)
      ∧ ((S.d + 1) + ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * a + 1
          ∧ (S.d + 1) - ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * b + 1) :=
  ⟨eh_multiSeparating_success_ge S w numWin ginv y_inv_inv s hw hbits hN2 hg hyi hnw hs hregime,
    (fun J hJ K hK => by
      classical
      have hJsep : EHMultiSeparating S.m S.ℓ s (fun i => (J i : ℕ)) := by
        rw [sepGoodTuples, Finset.mem_filter] at hJ; exact hJ.2
      exact ehMultiRecover_eq_d S.m S.ℓ s S.d (fun i => (J i : ℕ)) K S.h_ℓ S.h_m S.h_dlt hJsep hK),
    ekera_recover_actual hab hd hN⟩

#verify_clean
  FormalRV.Audit.GidneyEkera2021.EHFlatLadderEndToEnd.eh_multiSeparating_success_ge
#verify_clean
  FormalRV.Audit.GidneyEkera2021.EHFlatLadderEndToEnd.ge2021_flatLadder_multiRun_end_to_end

/-! ## NON-VACUITY of the multi-run regime (honest — no faked witness).

The single-run witness `weldWitnessRSA` (`ℓ = 1, m = 4`) does NOT satisfy the multi-run separating-
fraction regime `m + 2s + 2 ≤ s·ℓ`: for every `s ≥ 1`, `4 + 2s + 2 = 6 + 2s > s = s·1`.  This is
expected — the fraction is non-vacuous only for `ℓ` large relative to `m/s` (`ℓ ≈ m/s`, Ekerå Lemma 2).
The regime IS satisfiable (smallest shapes, `by decide`-checkable): `s = 2` needs `m + 6 ≤ 2ℓ`, e.g.
`m = 2, ℓ = 4` (`8 ≤ 8`); GE2021's `m = 1024, ℓ = 1004, s = 2` gives `1030 ≤ 2008`.  A concrete
`decide`-checked `EHWeldSetting` at `ℓ ≥ 4` additionally needs an element of multiplicative order
`r ≥ 2^(ℓ+m) + 2^ℓ·d` (`EHNoWrap`), whose order-minimality `decide` grows with `r` — that larger
witness construction is deferred (NOT faked here).  See `EHMultiRunSeparating.ehMultiRecover_concrete`
(`m=4, ℓ=3, s=2, d=1`) for a concrete separating good tuple exercising the REAL recovery. -/
example : (2 : ℕ) + 2 * 2 + 2 ≤ 2 * 4 := by decide
example : ¬ ((4 : ℕ) + 2 * 2 + 2 ≤ 2 * 1) := by decide

end FormalRV.Audit.GidneyEkera2021.EHFlatLadderEndToEnd
