/-
  FormalRV.Shor.CFS.EHWeldedPerOutcomeA2 -- the PER-OUTCOME (per-`(j,k)`) welded direct-plus Assumption 2,
  and the WELDED-PLUS s-run independent-shots success mass with its constant floor.

  This file does two things, on the ACTUAL welded-plus marginal (`ehTwoRegMarginalProb` of
  `uc_eval (ehPeriodFindingCircuitBR ...)` on the uniform two-register input):

  == STEP 1 -- the finer, PER-EVENT Assumption 2, SUBSUMING the aggregate. ==
    `WeldedDirectPlusMaskingA2PerOutcome` bundles the per-`(j,k)` degradation
      `(1 - pDeviant)*groupFibreSumPlus ... j k <= weldedMarginalPlus ... j k`   (for every good `(j,k)`).
    (!) This IS the paper's PER-EVENT Assumption 2 HEURISTIC (Gidney 2025, main.tex:739-785).  It is NOT
    derivable from the proven Leg-A overlap deficit: the additive stability `2*sqrt(2*delta)` is too weak PER
    outcome (each ideal pair mass `~2^{-(ell+m)}` is dwarfed by the additive deficit), so the MULTIPLICATIVE
    per-`(j,k)` bound is a genuinely carried empirical assumption.  We then PROVE it SUBSUMES the existing
    AGGREGATE `WeldedDirectPlusMaskingA2.degradation` by SUMMING over the good `(j,k)` set
    (`perOutcome_subsumes_aggregate`), because both aggregates ARE the good-pair sums of `groupFibreSumPlus`
    (`ehGroupPlusGoodPairProbBornAll`) and of the welded marginal (`ehWeldedGoodPairProbPlus`) respectively.

  == STEP 2 -- the WELDED-PLUS s-run independent-shots success mass + constant floor. ==
    `weldedMarginalPlus ... j partner` is the per-`(j,k)` marginal of the ACTUAL welded plus circuit (the
    anti-hollow object -- recovery consumes THIS).  `weldedSepGoodMass` is the CLASSICAL independent-shots
    product `Finset.sum_{J in sepGoodTuples} Finset.prod_{i<s} weldedMarginalPlus (J i) (partner i)` -- the
    paper's negative-binomial independent-shots model (NOT a quantum tensor of `s` entangled circuit copies),
    MIRRORING `tupleProb`/`sepGoodMass` (`EHRecoveryComputable`).  We prove:
      . per-run floor `weldedMarginalPlus j partner >= (1 - pDeviant)*2^{-(ell+m+2)}`, from the carried
        per-`(j,k)` A2 COMPOSED WITH the group-plus per-`(j,k)` floor
        (`groupFibreSumPlus ... j k >= 2^{-(ell+m+2)}` for a good pair, via the no-wrap reindex +
        `ehCircuitMeasProbPlus_eq_ehProbPlus` + `ehProbPlus_ge_of_good`);
      . the s-run floor `weldedSepGoodMass >= (1 - pDeviant)^s * 2^{-(3s+1)}`, by REUSING the separating
        fraction `eh_multiSeparating_fraction_holds_uncond` verbatim + the `(1 - pDeviant)^s` arithmetic.

  No `sorry`/`admit`/`native_decide`/new axioms.  Pure ASCII.
-/
import FormalRV.Shor.CFS.EHWeldedDirectPlusCapstone
import FormalRV.Shor.CFS.EHDirectPlusBornFloor
import FormalRV.Shor.EkeraHastad.EHRecoveryComputable
import FormalRV.Verifier.ProofGate

namespace FormalRV.CFS

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.BQAlgo
open FormalRV.CFS.EHDirectPlusNoWrapReindex
  (groupFibreSumPlus ehGroupPlusGoodPairProbBornAll
   groupFibreSumPlus_eq_ehCircuitMeasProbPlus_of_noWrap)
open FormalRV.Shor.EkeraHastad.EHMultiRunSeparating
  (goodTuples sepGoodTuples sepGoodTuples_subset EHMultiSeparatingFractionBound
   eh_multiSeparating_fraction_holds_uncond)
open FormalRV.Shor.EkeraHastad.EkeraEndToEnd (goodOutcomes)

/-! ## ASCII helper: `2^(x+y) = 2^x * 2^y` over the integers, via the positive rpow bridge (no subscript-0
    Mathlib name).  Kept ASCII-clean; `2 > 0` so `Real.rpow_add` applies. -/
theorem two_zpow_add_ascii (x y : Int) : (2 : Real) ^ (x + y) = (2 : Real) ^ x * (2 : Real) ^ y := by
  rw [<- Real.rpow_intCast (2 : Real) (x + y), <- Real.rpow_intCast (2 : Real) x,
      <- Real.rpow_intCast (2 : Real) y, Int.cast_add, Real.rpow_add (by norm_num : (0 : Real) < 2)]

/-! ## Section 1. The per-`(j,k)` marginal of the ACTUAL welded plus circuit (the anti-hollow object). -/

/-- **THE PER-`(j,k)` WELDED-PLUS MARGINAL.**  The raw two-register `(j,k)` Born marginal of the ACTUAL
    welded circuit `ehPeriodFindingCircuitBR` on the uniform two-register exponent+mask input -- the SAME
    per-outcome summand that `ehWeldedGoodPairProbPlus` sums over the good pairs.  This is the LOAD-BEARING
    object: the recovery / E(shots) chain consumes THIS marginal, not an ideal `ehProbPlus`. -/
noncomputable def weldedMarginalPlus (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g N ell m d M accBits t : Nat) (amp : Nat -> Complex) (W : Nat) (j k : Nat) : Real :=
  ehTwoRegMarginalProb (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
    (gidney25Dim accBits w bits numWin numP) (ell + m) ell
    (uc_eval (ehPeriodFindingCircuitBR P ainvssOf numP w bits numWin g N (ell + m) ell d M accBits t)
      * (Finset.sum Finset.univ (fun x : Fin (2 ^ (ell + m)) =>
          Finset.sum Finset.univ (fun y : Fin (2 ^ ell) =>
            Finset.sum (Finset.range W) (fun s : Nat =>
              HSMul.hSMul (amp (x.val + 2 ^ (ell + m) * y.val) * Inv.inv (Real.sqrt (W : Real) : Complex))
                (f_to_vec (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
                  (selectTruncSeedInput accBits w bits numWin numP ((ell + m) + ell)
                    (x.val + 2 ^ (ell + m) * y.val) s)))))))
    j k

/-- `weldedMarginalPlus` is nonnegative (a decoder marginal weight). -/
theorem weldedMarginalPlus_nonneg (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g N ell m d M accBits t : Nat) (amp : Nat -> Complex) (W : Nat) (j k : Nat) :
    0 <= weldedMarginalPlus P ainvssOf numP w bits numWin g N ell m d M accBits t amp W j k :=
  ehTwoRegMarginalProb_nonneg _ _ _ _ _ _ _

/-- **The welded good-pair aggregate IS the good-pair sum of `weldedMarginalPlus`.**  Pure unfolding --
    `ehWeldedGoodPairProbPlus` sums exactly `weldedMarginalPlus` over the good `(j,k)`. -/
theorem ehWeldedGoodPairProbPlus_eq_sum_marginal (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g N ell m d M accBits t : Nat) (amp : Nat -> Complex) (W : Nat) :
    ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ell m d M accBits t amp W
      = Finset.sum Finset.univ (fun j : Fin (2 ^ (ell + m)) =>
          Finset.sum Finset.univ (fun k : Fin (2 ^ ell) =>
            if EHGoodPairPlus ell m d j.val k.val then
              weldedMarginalPlus P ainvssOf numP w bits numWin g N ell m d M accBits t amp W j.val k.val
            else 0)) := by
  rfl

/-! ## Section 2. STEP 1 -- the PER-OUTCOME Assumption 2, and the aggregate-subsumption theorem. -/

/-- **WELDED DIRECT-PLUS PER-OUTCOME ASSUMPTION 2 (Gidney 2025, main.tex:739-785 -- PER-EVENT heuristic).**
    The finer form of the empirical Assumption 2, stated PER good `(j,k)`: the ideal group-oracle per-pair
    Born `groupFibreSumPlus` degrades into the ACTUAL welded per-pair marginal `weldedMarginalPlus` by at
    most a factor `(1 - pDeviant)`.

    (!) This is the paper's PER-EVENT measurement-stability heuristic.  It is NOT derivable from the proven
    Leg-A overlap deficit: additive stability `2*sqrt(2*delta)` PER outcome is too weak (each pair's ideal mass
    `~2^{-(ell+m)}` is dwarfed by the additive deficit), so the MULTIPLICATIVE per-`(j,k)` bound is a genuinely
    carried empirical assumption.  It SUBSUMES the aggregate `WeldedDirectPlusMaskingA2.degradation`
    (`perOutcome_subsumes_aggregate`). -/
structure WeldedDirectPlusMaskingA2PerOutcome
    (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin M accBits t : Nat) (W : Nat)
    (ell m d g h N : Nat) (pDeviant : Real) : Prop where
  /-- `p_deviant` is a probability (sanity; paper-faithful). -/
  pDeviant_nonneg : 0 <= pDeviant
  pDeviant_le_one : pDeviant <= 1
  /-- (PER-EVENT Assumption 2 DEGRADATION, main.tex:739-785) for EVERY good `(j,k)`, the ideal group
      per-pair Born degrades into the ACTUAL welded per-pair marginal. -/
  degradation_perOutcome :
    forall (j : Fin (2 ^ (ell + m))) (k : Fin (2 ^ ell)), EHGoodPairPlus ell m d j.val k.val ->
      (1 - pDeviant) * groupFibreSumPlus ell m g h N bits j.val k.val j.isLt k.isLt
        <= weldedMarginalPlus P ainvssOf numP w bits numWin g N ell m d M accBits t (ehUniformAmp ell m) W
            j.val k.val

/-- **STEP 1 -- THE PER-OUTCOME A2 SUBSUMES THE AGGREGATE A2.**  Summing the per-`(j,k)` degradation
    over the good pairs recovers the aggregate degradation field of `WeldedDirectPlusMaskingA2` -- because
    `ehGroupPlusGoodPairProbBornAll` and `ehWeldedGoodPairProbPlus` are precisely the good-pair sums of
    `groupFibreSumPlus` and of `weldedMarginalPlus` respectively.  So the per-outcome A2 REPLACES the
    aggregate in the carried assumption set (it does not add to it). -/
theorem perOutcome_subsumes_aggregate
    (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin M accBits t : Nat) (W : Nat)
    (ell m d g h N : Nat) (pDeviant : Real)
    (hA2 : WeldedDirectPlusMaskingA2PerOutcome P ainvssOf numP w bits numWin M accBits t W ell m d g h N
             pDeviant) :
    (1 - pDeviant) * ehGroupPlusGoodPairProbBornAll ell m d g h N bits
      <= ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ell m d M accBits t (ehUniformAmp ell m) W := by
  rw [ehGroupPlusGoodPairProbBornAll, ehWeldedGoodPairProbPlus_eq_sum_marginal, Finset.mul_sum]
  refine Finset.sum_le_sum (fun j _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun k _ => ?_)
  by_cases hg : EHGoodPairPlus ell m d j.val k.val
  . rw [if_pos hg, if_pos hg]
    exact hA2.degradation_perOutcome j k hg
  . rw [if_neg hg, if_neg hg, mul_zero]

/-- **The per-outcome A2 yields the named AGGREGATE `WeldedDirectPlusMaskingA2` structure** (feeding
    `ehWeldedDirectPlusSemanticSuccess_under_A2`) with `Sprop = 0`, `deficit = epsS = pDeviant`.  The
    aggregate `degradation` field is DISCHARGED by `perOutcome_subsumes_aggregate` (summing the per-`(j,k)`
    bounds); `WeldedMaskingA2 pDeviant 0 pDeviant` is `pDeviant <= 0 + pDeviant` (trivial), and
    `sum_le_one` is `0 + pDeviant <= 1` (from `pDeviant <= 1`).  So the per-outcome A2 SUBSUMES the aggregate:
    everything the aggregate structure provides is derivable from it. -/
theorem WeldedDirectPlusMaskingA2PerOutcome.to_aggregate
    (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin M accBits t : Nat) (W : Nat)
    (ell m d g h N : Nat) (pDeviant : Real)
    (hA2 : WeldedDirectPlusMaskingA2PerOutcome P ainvssOf numP w bits numWin M accBits t W ell m d g h N
             pDeviant) :
    WeldedDirectPlusMaskingA2 P ainvssOf numP w bits numWin M accBits t W ell m d g h N
      pDeviant 0 pDeviant pDeviant :=
  -- Positional constructor (the aggregate structure has a non-ASCII field name in its `where` form;
  -- we build it positionally in field order: deficit_le, pDeviant_nonneg, masking_couple,
  -- Sprop_nonneg, epsS_nonneg (the `epsilon-S` slot), sum_le_one, degradation).
  WeldedDirectPlusMaskingA2.mk
    (le_refl _)
    hA2.pDeviant_nonneg
    (by show pDeviant <= 0 + pDeviant; linarith)
    (le_refl _)
    hA2.pDeviant_nonneg
    (by show (0 : Real) + pDeviant <= 1; linarith [hA2.pDeviant_le_one])
    (perOutcome_subsumes_aggregate P ainvssOf numP w bits numWin M accBits t W ell m d g h N
      pDeviant hA2)

/-! ## Section 3. STEP 2 -- the group per-`(j,k)` Born floor, and the per-run welded floor. -/

/-- **THE GROUP PER-`(j,k)` BORN FLOOR (`>= 2^{-(ell+m+2)}`).**  For a plus-good pair `(j,k)`, the ACTUAL
    group-oracle per-pair Born marginal `groupFibreSumPlus` is at least `2^{-(ell+m+2)}` -- the per-`(j,k)`
    content behind the aggregate `ehGroupPlusGoodPairProbBornAll_ge_eighth_of_noWrap`.  Chain:
    `groupFibreSumPlus = ehCircuitMeasProbPlus` (no-wrap reindex) `= ehProbPlus` (Born = expression)
    `>= 2^{-(ell+m+2)}` (`ehProbPlus_ge_of_good`). -/
theorem groupFibreSumPlus_ge_of_good
    (ell m d g h N bits r : Nat) (h_pow : Nat.ModEq N h (g ^ d)) (h_period : Nat.ModEq N (g ^ r) 1)
    (hr : 0 < r)
    (h_min : forall s, 0 < s -> s < r -> Not (Nat.ModEq N (g ^ s) 1)) (hN : 0 < N) (hbits : N <= 2 ^ bits)
    (hnw : 2 ^ (ell + m) + 2 ^ ell * d <= r) (hell : 1 <= ell) (hm : 2 <= m) (hdlt : d < 2 ^ m)
    (j k : Nat) (hj : j < 2 ^ (ell + m)) (hk : k < 2 ^ ell) (hgood : EHGoodPairPlus ell m d j k) :
    (2 : Real) ^ (-(ell + m + 2 : Int)) <= groupFibreSumPlus ell m g h N bits j k hj hk := by
  rw [groupFibreSumPlus_eq_ehCircuitMeasProbPlus_of_noWrap ell m d g h N bits r h_pow h_period hr h_min
      hN hbits hnw j k hj hk, ehCircuitMeasProbPlus_eq_ehProbPlus]
  exact ehProbPlus_ge_of_good ell m d j k hell hm hdlt hgood

/-- **THE PER-RUN WELDED FLOOR (`>= (1 - pDeviant)*2^{-(ell+m+2)}`).**  For a plus-good outcome `j` and its
    canonical plus partner `kPairPlus`, the ACTUAL welded per-pair marginal `weldedMarginalPlus` is at least
    `(1 - pDeviant)*2^{-(ell+m+2)}` -- the carried per-`(j,k)` A2 (`degradation_perOutcome`) COMPOSED WITH the
    group per-`(j,k)` floor.  This is the anti-hollow per-run floor: it is on the ACTUAL welded marginal. -/
theorem weldedMarginalPlus_ge_of_good
    (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin M accBits t : Nat) (W : Nat)
    (ell m d g h N r : Nat) (pDeviant : Real)
    (h_pow : Nat.ModEq N h (g ^ d)) (h_period : Nat.ModEq N (g ^ r) 1) (hr : 0 < r)
    (h_min : forall s, 0 < s -> s < r -> Not (Nat.ModEq N (g ^ s) 1)) (hN : 0 < N) (hbits : N <= 2 ^ bits)
    (hnw : 2 ^ (ell + m) + 2 ^ ell * d <= r) (hell : 1 <= ell) (hm : 2 <= m) (hdlt : d < 2 ^ m)
    (hA2 : WeldedDirectPlusMaskingA2PerOutcome P ainvssOf numP w bits numWin M accBits t W ell m d g h N
             pDeviant)
    (j : Nat) (hj : Membership.mem (ehCfsGoodOutcomesPlus ell m d) j) :
    (1 - pDeviant) * (2 : Real) ^ (-(ell + m + 2 : Int))
      <= weldedMarginalPlus P ainvssOf numP w bits numWin g N ell m d M accBits t (ehUniformAmp ell m) W
          j (kPairPlus ell m d j) := by
  have hjlt : j < 2 ^ (ell + m) := ehCfsMemGoodOutcomesPlus_lt ell m d j hj
  have hkgood : EHGoodPairPlus ell m d j (kPairPlus ell m d j) := kPairPlus_good ell m d j hj
  have hklt : kPairPlus ell m d j < 2 ^ ell := by
    have hex : Exists (fun k : Nat => k < 2 ^ ell /\ EHGoodPairPlus ell m d j k) := (Finset.mem_filter.mp hj).2
    unfold kPairPlus; rw [dif_pos hex]; exact hex.choose_spec.1
  -- per-`(j,k)` A2 on the concrete Fin j, Fin k
  have hA2jk := hA2.degradation_perOutcome (Fin.mk j hjlt) (Fin.mk (kPairPlus ell m d j) hklt) hkgood
  -- group per-pair floor at this good pair
  have hgroup : (2 : Real) ^ (-(ell + m + 2 : Int))
      <= groupFibreSumPlus ell m g h N bits j (kPairPlus ell m d j) hjlt hklt :=
    groupFibreSumPlus_ge_of_good ell m d g h N bits r h_pow h_period hr h_min hN hbits hnw hell hm hdlt
      j (kPairPlus ell m d j) hjlt hklt hkgood
  have hmono : (1 - pDeviant) * (2 : Real) ^ (-(ell + m + 2 : Int))
      <= (1 - pDeviant) * groupFibreSumPlus ell m g h N bits j (kPairPlus ell m d j) hjlt hklt :=
    mul_le_mul_of_nonneg_left hgroup (by linarith [hA2.pDeviant_le_one])
  exact le_trans hmono hA2jk

/-! ## Section 4. STEP 2 -- the WELDED-PLUS s-run independent-shots success mass + constant floor. -/

/-- Each first-register entry of a separating good tuple is a plus-good OUTCOME (via the minus<->plus
    outcome-set identity `ehCfsGoodOutcomesPlus_eq`). -/
theorem sepGoodTuples_entry_mem_plus (m ell s d : Nat) (J : Fin s -> Fin (2 ^ (ell + m)))
    (hJ : Membership.mem (sepGoodTuples m ell s d) J) (i : Fin s) :
    Membership.mem (ehCfsGoodOutcomesPlus ell m d) (J i : Nat) := by
  have hJg : Membership.mem (goodTuples m ell s d) J := sepGoodTuples_subset m ell s d hJ
  rw [goodTuples, Finset.mem_filter] at hJg
  rw [ehCfsGoodOutcomesPlus_eq, goodOutcomes, Finset.mem_filter, Finset.mem_range]
  exact And.intro (J i).isLt (hJg.2 i)

/-- **THE WELDED-PLUS s-RUN INDEPENDENT-SHOTS SUCCESS MASS.**  The CLASSICAL independent-shots product
    of the ACTUAL welded per-`(j,k)` marginal `weldedMarginalPlus` over the `s` runs, summed over the
    separating good first-register tuples `J` (with the canonical plus partner `kPairPlus`).  This is the
    paper's negative-binomial INDEPENDENT-SHOTS model -- `s` independent runs of the welded circuit -- NOT a
    quantum tensor of `s` entangled circuit copies.  MIRRORS `tupleProb`/`sepGoodMass` (`EHRecoveryComputable`).
    The recovery / E(shots) chain consumes THIS mass (anti-hollow: it is the real welded marginal product). -/
noncomputable def weldedSepGoodMass (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g N ell m d M accBits t : Nat) (W : Nat) (s : Nat) : Real :=
  Finset.sum (sepGoodTuples m ell s d) (fun J =>
    Finset.prod Finset.univ (fun i : Fin s =>
      weldedMarginalPlus P ainvssOf numP w bits numWin g N ell m d M accBits t (ehUniformAmp ell m) W
        (J i : Nat) (kPairPlus ell m d (J i : Nat))))

/-- **STEP 2 -- THE WELDED-PLUS s-RUN CONSTANT FLOOR (`>= (1 - pDeviant)^s*2^{-(3s+1)}`).**  On the
    ACTUAL welded-plus independent-shots mass `weldedSepGoodMass`, the success mass is at least
    `(1 - pDeviant)^s * 2^{-(3s+1)}`, a POSITIVE constant (for `s = 2`, GE2021: `(1 - pDeviant)^2*2^{-7}`).

    Re-instantiation of `sepGoodMass_ge` on the welded marginal: (a) per-run floor
    `weldedMarginalPlus j (kPairPlus j) >= (1 - pDeviant)*2^{-(ell+m+2)}` (`weldedMarginalPlus_ge_of_good`, the
    carried per-`(j,k)` A2 composed with the group floor), so each tuple's product
    `>= ((1-pDeviant)*2^{-(ell+m+2)})^s`;
    (b) count `#sepGoodTuples >= (1/2)*2^{s(ell+m-1)}` (`eh_multiSeparating_fraction_holds_uncond` +
    `goodTuples_card_lower`, REUSED verbatim); (c) arithmetic with the `(1-pDeviant)^s` factor. -/
theorem weldedSepGoodMass_ge
    (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin M accBits t : Nat) (W : Nat)
    (g N ell m d : Nat) (h : Nat) (r : Nat) (s : Nat) (pDeviant : Real)
    (h_pow : Nat.ModEq N h (g ^ d)) (h_period : Nat.ModEq N (g ^ r) 1) (hr : 0 < r)
    (h_min : forall sp, 0 < sp -> sp < r -> Not (Nat.ModEq N (g ^ sp) 1)) (hN : 0 < N) (hbits : N <= 2 ^ bits)
    (hnw : 2 ^ (ell + m) + 2 ^ ell * d <= r) (hell : 1 <= ell) (hm : 2 <= m) (hd0 : 0 < d) (hdlt : d < 2 ^ m)
    (hs : 1 <= s) (hregime : m + 2 * s + 2 <= s * ell)
    (hA2 : WeldedDirectPlusMaskingA2PerOutcome P ainvssOf numP w bits numWin M accBits t W ell m d g h N
             pDeviant) :
    (1 - pDeviant) ^ s * (2 : Real) ^ (-(3 * (s : Int) + 1))
      <= weldedSepGoodMass P ainvssOf numP w bits numWin g N ell m d M accBits t W s := by
  classical
  set B : Real := (2 : Real) ^ (-((ell : Int) + (m : Int) + 2)) with hB
  have hBpos : 0 < B := by rw [hB]; positivity
  have hq0 : (0 : Real) <= 1 - pDeviant := by linarith [hA2.pDeviant_le_one]
  -- per-run welded floor at each entry of a separating tuple
  have hfac : forall (J : Fin s -> Fin (2 ^ (ell + m))), Membership.mem (sepGoodTuples m ell s d) J ->
      forall i : Fin s,
      (1 - pDeviant) * B <= weldedMarginalPlus P ainvssOf numP w bits numWin g N ell m d M accBits t
          (ehUniformAmp ell m) W (J i : Nat) (kPairPlus ell m d (J i : Nat)) := by
    intro J hJ i
    rw [hB]
    exact weldedMarginalPlus_ge_of_good P ainvssOf numP w bits numWin M accBits t W ell m d g h N r
      pDeviant h_pow h_period hr h_min hN hbits hnw hell hm hdlt hA2 (J i : Nat)
      (sepGoodTuples_entry_mem_plus m ell s d J hJ i)
  -- per-tuple product floor: ((1-pDeviant)*B)^s <= Finset.prod i, weldedMarginalPlus ...
  have hprod : forall (J : Fin s -> Fin (2 ^ (ell + m))), Membership.mem (sepGoodTuples m ell s d) J ->
      ((1 - pDeviant) * B) ^ s
        <= Finset.prod Finset.univ (fun i : Fin s =>
            weldedMarginalPlus P ainvssOf numP w bits numWin g N ell m d M accBits t
              (ehUniformAmp ell m) W (J i : Nat) (kPairPlus ell m d (J i : Nat))) := by
    intro J hJ
    calc ((1 - pDeviant) * B) ^ s
        = Finset.prod Finset.univ (fun _i : Fin s => ((1 - pDeviant) * B)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ <= Finset.prod Finset.univ (fun i : Fin s =>
            weldedMarginalPlus P ainvssOf numP w bits numWin g N ell m d M accBits t
              (ehUniformAmp ell m) W (J i : Nat) (kPairPlus ell m d (J i : Nat))) :=
          Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => hfac J hJ i)
  -- mass >= #sepGoodTuples * ((1-pDeviant)*B)^s
  have hmass : ((sepGoodTuples m ell s d).card : Real) * ((1 - pDeviant) * B) ^ s
      <= weldedSepGoodMass P ainvssOf numP w bits numWin g N ell m d M accBits t W s := by
    unfold weldedSepGoodMass
    calc ((sepGoodTuples m ell s d).card : Real) * ((1 - pDeviant) * B) ^ s
        = Finset.sum (sepGoodTuples m ell s d) (fun _J => ((1 - pDeviant) * B) ^ s) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ <= Finset.sum (sepGoodTuples m ell s d) (fun J =>
            Finset.prod Finset.univ (fun i : Fin s =>
              weldedMarginalPlus P ainvssOf numP w bits numWin g N ell m d M accBits t
                (ehUniformAmp ell m) W (J i : Nat) (kPairPlus ell m d (J i : Nat)))) :=
          Finset.sum_le_sum hprod
  -- #sepGoodTuples >= (1/2)*2^{s(ell+m-1)}
  have hfrac : EHMultiSeparatingFractionBound m ell s d (1 / 2) :=
    eh_multiSeparating_fraction_holds_uncond m ell s d hell hm hd0 hdlt hs hregime
  have hGT : (2 : Real) ^ (s * (ell + m - 1)) <= ((goodTuples m ell s d).card : Real) := by
    exact_mod_cast FormalRV.Shor.EkeraHastad.EHRecoveryComputable.goodTuples_card_lower m ell s d hm hd0
      hdlt
  have hScard : (1 / 2 : Real) * (2 : Real) ^ (s * (ell + m - 1)) <= ((sepGoodTuples m ell s d).card : Real) := by
    have h1 : (1 / 2 : Real) * ((goodTuples m ell s d).card : Real) <= ((sepGoodTuples m ell s d).card : Real) :=
      hfrac
    have h2 : (1 / 2 : Real) * (2 : Real) ^ (s * (ell + m - 1))
        <= (1 / 2 : Real) * ((goodTuples m ell s d).card : Real) :=
      mul_le_mul_of_nonneg_left hGT (by norm_num)
    linarith
  -- exponent bookkeeping: ((1-pDeviant)*B)^s = (1-pDeviant)^s * B^s, and (1/2)*2^{s(ell+m-1)}*B^s >= (1/2)*2^{-3s}
  have hBs : B ^ s = (2 : Real) ^ (-((ell : Int) + (m : Int) + 2) * (s : Int)) := by
    rw [hB, <- zpow_natCast ((2 : Real) ^ (-((ell : Int) + (m : Int) + 2))) s, <- zpow_mul]
  have hpow_nat : (2 : Real) ^ (s * (ell + m - 1)) = (2 : Real) ^ ((s * (ell + m - 1) : Nat) : Int) := by
    rw [zpow_natCast]
  have hsub : ((ell + m - 1 : Nat) : Int) = (ell : Int) + (m : Int) - 1 := by omega
  have hAC : ((s * (ell + m - 1) : Nat) : Int) + (-((ell : Int) + (m : Int) + 2) * (s : Int)) = -(3 * (s : Int)) := by
    rw [Nat.cast_mul, hsub]; ring
  have hkey : (2 : Real) ^ (-(3 * (s : Int) + 1))
      = (1 / 2 : Real) * ((2 : Real) ^ (s * (ell + m - 1)) * B ^ s) := by
    rw [hpow_nat, hBs, <- two_zpow_add_ascii, hAC,
        show (-(3 * (s : Int) + 1)) = (-1) + (-(3 * (s : Int))) by ring,
        two_zpow_add_ascii, zpow_neg_one, inv_eq_one_div]
  -- combine: (1-pDeviant)^s * 2^{-(3s+1)} = (1-pDeviant)^s * (1/2)*2^{s(ell+m-1)}*B^s <= #sep * ((1-pDeviant)*B)^s
  have hqs : (0 : Real) <= (1 - pDeviant) ^ s := pow_nonneg hq0 s
  have hsplit : ((1 - pDeviant) * B) ^ s = (1 - pDeviant) ^ s * B ^ s := by rw [mul_pow]
  calc (1 - pDeviant) ^ s * (2 : Real) ^ (-(3 * (s : Int) + 1))
      = (1 - pDeviant) ^ s * ((1 / 2 : Real) * ((2 : Real) ^ (s * (ell + m - 1)) * B ^ s)) := by rw [hkey]
    _ = ((1 / 2 : Real) * (2 : Real) ^ (s * (ell + m - 1))) * ((1 - pDeviant) ^ s * B ^ s) := by ring
    _ <= ((sepGoodTuples m ell s d).card : Real) * ((1 - pDeviant) ^ s * B ^ s) :=
          mul_le_mul_of_nonneg_right hScard (by positivity)
    _ = ((sepGoodTuples m ell s d).card : Real) * ((1 - pDeviant) * B) ^ s := by rw [hsplit]
    _ <= weldedSepGoodMass P ainvssOf numP w bits numWin g N ell m d M accBits t W s := hmass

#verify_clean ehWeldedGoodPairProbPlus_eq_sum_marginal
#verify_clean perOutcome_subsumes_aggregate
#verify_clean WeldedDirectPlusMaskingA2PerOutcome.to_aggregate
#verify_clean groupFibreSumPlus_ge_of_good
#verify_clean weldedMarginalPlus_ge_of_good
#verify_clean sepGoodTuples_entry_mem_plus
#verify_clean weldedSepGoodMass_ge

end FormalRV.CFS

#verify_clean FormalRV.CFS.two_zpow_add_ascii
#verify_clean FormalRV.CFS.weldedMarginalPlus_nonneg
#verify_clean FormalRV.CFS.WeldedDirectPlusMaskingA2PerOutcome
