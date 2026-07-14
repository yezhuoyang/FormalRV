/-
  FormalRV.Shor.CFS.EHIdealBornFloorBridge — a CONCRETE ideal two-register Born good-event probability with a
  PROVEN floor, wiring the sibling `FormalRV.Audit.GidneyEkera2021` stack as PROVEN INFRASTRUCTURE (not an
  asserted analogy).  This is the first sound step of eliminating the free `idealGoodProb : ℝ` premise
  (`EHWeldedStateOverlap.IdealBornEqLemma7Expr`).

  ## What is PROVEN here (kernel-clean, by SOUND reuse — no assertion-wiring)

  The sibling closes, UNDER the named `EHNoWrap` hypothesis (`2^(ℓ+m) + 2^ℓ·d ≤ r`, EH 1702.00249 l.453; GE2021
  picks `ℓ = m − 20` to ensure it), the ideal two-register EH Born good-event floor:
    • `GroupDominatesEhProb_of_noWrap` (`EHNoWrapReindex`, `#verify_clean`) discharges the reindexing obligation;
    • `faithfulEH_group_per_run_ge_eighth_of_domination` (`#verify_clean`) sums the per-good-pair floor
      `2^{-(ℓ+m+2)} ≤ groupFibreSum` to `1/8 ≤ ∑_{j good} groupGoodMeasProb` (the ideal group-oracle marginal);
    • `ehComposedCircuit_per_run_ge_eighth_of_noWrap` lifts this to the ACTUAL syntactic circuit `ladderThenQFT`
      (`composedGoodMeasProb`), so the floor mentions a real circuit object.

  So `ehIdealGroupGoodProbBorn` / `ehComposedGoodProbBorn` are CONCRETE ideal good-event probabilities (NO free
  `ℝ`) with a PROVEN `≥ 1/8` floor.  This uses the sibling as PROVEN infrastructure.

  ## ⚠⚠ CONVENTION DECISION (Gidney25 main.tex:832,835) — the PAPER is DIRECT-PLUS, the sibling is MINUS

  Gidney's period-finding computes `g^x·h^y mod N` with `h = g^{N−1} = g^d` (main.tex:832,835), i.e. the target
  is `g^{x+d·y}` — DIRECT-PLUS, matching the CFS `ehCfsTarget = g^{x+d·y}` and the actual welded
  `ehWeldedGoodPairProbPlus`/`EHGoodPairPlus`.  The sibling `FormalRV.Audit.GidneyEkera2021` machinery is
  INVERSE-BASE MINUS (a valid `EHWeldSetting` FORCES `y_inv = (g^d)⁻¹`, so `ehModexpGroupTarget = g^{x−d·y}`).

  ⇒ The sibling `groupFibreSum` is the Born marginal of the WRONG (minus) target for the CFS/Gidney line.
  Therefore `ehMinusFibrePlusGoodPairProbBornAll` (a plus-GOOD event over the MINUS-target `groupFibreSum`) and
  `EHPlusMinusConventionBridge` are AUXILIARY / off-the-main-line — they would require a TARGET-INVERSE amplitude
  reflection, which the reviewer (correctly) flags as swampy.  The CORRECT path is a DIRECT-PLUS ideal Born
  theorem (`groupFibreSumPlus` over `ehCfsTarget`, `groupFibreSumPlus_eq_…_of_noWrap`, floor via
  `EHPlusConvention.ekera_lemma7_unconditional_plus`) — see the SEPARATE plus-target development.

  What IS still genuinely proved & reusable here (kernel-clean, pure `Int.bmod`, NO amplitude content):
  `kReflect_involutive`, `ehGoodPair_kReflect_iff_ehGoodPairPlus`, `ehCfsGoodOutcomesPlus_eq` (the good-pair
  predicate `k`-reflection + good-`j` set equality), plus the sibling MINUS floors `ehIdealGroupGoodProbBorn_ge_eighth`
  / `ehComposedGoodProbBorn_ge_eighth`.  No `sorry`/`admit`/axioms.
-/
import FormalRV.Audit.GidneyEkera2021.EHNoWrapReindex
import FormalRV.Audit.GidneyEkera2021.EHComposedCircuitWeld
import FormalRV.Shor.CFS.EHWeldedStateOverlap

namespace FormalRV.CFS

open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld
open FormalRV.Audit.GidneyEkera2021.EHNoWrapReindex
open FormalRV.Audit.GidneyEkera2021.EHComposedCircuitWeld
open FormalRV.Audit.Gidney2025.EkeraEndToEnd
open scoped BigOperators Classical

/-! ## §1. The concrete ideal group-oracle good-event probability + its proven `≥ 1/8` floor. -/

/-- **Concrete ideal group-oracle good-event probability.**  The aggregate ideal two-register EH Born
    probability of a good first-register outcome for the exact GROUP target `ehModexpGroupTarget` — a
    CONCRETE real (`∑_{j good} groupGoodMeasProb`), NOT a free `idealGoodProb : ℝ`. -/
noncomputable def ehIdealGroupGoodProbBorn (S : EHWeldSetting) : ℝ :=
  ∑ j ∈ goodOutcomes S.ℓ S.m S.d, groupGoodMeasProb S j

/-- **★★★ PROVEN ideal Born FLOOR (`≥ 1/8`) via SOUND sibling reuse.**  Under the named `EHNoWrap` hypothesis,
    the concrete ideal group-oracle good-event probability is `≥ 1/8` — discharged by
    `GroupDominatesEhProb_of_noWrap` (`#verify_clean`) + `faithfulEH_group_per_run_ge_eighth_of_domination`
    (`#verify_clean`).  NO free `ℝ`, NO assertion-wiring.  (This is the sibling MINUS convention; the
    `k`-reflection bridge to CFS `EHGoodPairPlus` is `EHPlusMinusConventionBridge`, deferred.) -/
theorem ehIdealGroupGoodProbBorn_ge_eighth (S : EHWeldSetting) (hnw : EHNoWrap S) :
    (1 / 8 : ℝ) ≤ ehIdealGroupGoodProbBorn S :=
  faithfulEH_group_per_run_ge_eighth_of_domination S (GroupDominatesEhProb_of_noWrap S hnw)

/-! ## §2. The floor on the ACTUAL syntactic `ladderThenQFT` circuit (mentions the real circuit object). -/

/-- **Concrete ideal ACTUAL-CIRCUIT good-event probability.**  As above but for the real GE2021 syntactic
    circuit `ladderThenQFT` (modexp ladder ; lifted two-register QFT) via `composedGoodMeasProb`. -/
noncomputable def ehComposedGoodProbBorn (S : EHWeldSetting) (w numWin ginv y_inv_inv : ℕ) : ℝ :=
  ∑ j ∈ goodOutcomes S.ℓ S.m S.d, composedGoodMeasProb S w numWin ginv y_inv_inv j

/-- **★★★ PROVEN ideal Born FLOOR on the ACTUAL `ladderThenQFT` circuit (`≥ 1/8`), no-wrap-conditional.**
    Mentions the real syntactic circuit object (`composedGoodMeasProb`).  Carries the inverse witnesses
    `hg`/`hyi` and register-fit `hN2`, plus `EHNoWrap`. -/
theorem ehComposedGoodProbBorn_ge_eighth (S : EHWeldSetting) (w numWin ginv y_inv_inv : ℕ)
    (hw : 0 < w) (hbits : numWin * w = S.bits) (hN2 : 2 * S.N ≤ 2 ^ S.bits)
    (hg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1) (hnw : EHNoWrap S) :
    (1 / 8 : ℝ) ≤ ehComposedGoodProbBorn S w numWin ginv y_inv_inv :=
  ehComposedCircuit_per_run_ge_eighth_of_noWrap S w numWin ginv y_inv_inv hw hbits hN2 hg hyi hnw

/-! ## §3. The CONCRETE CFS plus-convention ideal good-event probability (no free `ℝ`). -/

/-- Plus-convention good first-register outcomes: `j` admitting a `EHGoodPairPlus` partner. -/
noncomputable def ehCfsGoodOutcomesPlus (ℓ m d : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ (ℓ + m))).filter (fun j => ∃ k : ℕ, k < 2 ^ ℓ ∧ EHGoodPairPlus ℓ m d j k)

/-- **★ CONCRETE CFS plus-convention ideal good-EVENT probability — ALL-PAIR shape (no `Classical.choose`).**
    The ideal two-register EH Born probability summed over ALL `EHGoodPairPlus` pairs `(j,k)` — the SAME shape
    as the actual welded event `ehWeldedGoodPairProbPlus` (which also sums over all good `(j,k)`).  A CONCRETE,
    inspectable real; NO chosen-partner (`Classical.choose`) alignment issue, NO free `ℝ`. -/
noncomputable def ehMinusFibrePlusGoodPairProbBornAll (S : EHWeldSetting) : ℝ :=
  ∑ j : Fin (2 ^ (S.ℓ + S.m)), ∑ k : Fin (2 ^ S.ℓ),
    if EHGoodPairPlus S.ℓ S.m S.d j.val k.val then groupFibreSum S j.val k.val j.isLt k.isLt else 0

theorem ehCfsMemGoodOutcomesPlus_lt (ℓ m d j : ℕ) (hj : j ∈ ehCfsGoodOutcomesPlus ℓ m d) :
    j < 2 ^ (ℓ + m) := Finset.mem_range.mp (Finset.mem_filter.mp hj).1

/-! ## §4. The plus/minus `k`-reflection (predicate bridge PROVED; fibre domination isolated). -/

/-- The second-register reflection `k ↦ (2^ℓ − k) mod 2^ℓ` (an involution on `Fin(2^ℓ)`; it sends
    `2^m·k ↦ −2^m·k` mod `2^(ℓ+m)`, the sign flip between the plus and minus good-pair predicates). -/
def kReflect (ℓ k : ℕ) : ℕ := (2 ^ ℓ - k) % 2 ^ ℓ

theorem kReflect_lt (ℓ k : ℕ) : kReflect ℓ k < 2 ^ ℓ := Nat.mod_lt _ (by positivity)

theorem kReflect_involutive (ℓ k : ℕ) (hk : k < 2 ^ ℓ) : kReflect ℓ (kReflect ℓ k) = k := by
  unfold kReflect
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0; simp
  · rw [Nat.mod_eq_of_lt (by omega : 2 ^ ℓ - k < 2 ^ ℓ)]
    rw [Nat.sub_sub_self (by omega : k ≤ 2 ^ ℓ), Nat.mod_eq_of_lt hk]

/-- `|Int.bmod (−a) n| = |Int.bmod a n|` (reflection symmetry of the balanced remainder, `Int.neg_bmod`). -/
theorem abs_bmod_neg (a : ℤ) (n : ℕ) : |Int.bmod (-a) n| = |Int.bmod a n| := by
  rw [Int.neg_bmod]; split_ifs <;> simp [abs_neg]

/-- **★ THE GOOD-PAIR PREDICATE BRIDGE (PROVED).**  The sibling MINUS predicate at the reflected `k` equals
    the CFS PLUS predicate: `EHGoodPair m ℓ d j (kReflect ℓ k) ↔ EHGoodPairPlus ℓ m d j k`.  Because
    `2^m·(kReflect ℓ k) ≡ −2^m·k [ZMOD 2^(ℓ+m)]`, the two `Int.bmod` arguments are negatives of each other
    (mod `2^(ℓ+m)`) — so their `Int.bmod`s are equal-up-to-sign (`Int.emod_bmod` + congruence), and `|·|` is
    reflection-symmetric (`abs_bmod_neg`).  Pure `Int.bmod`/`Int.emod` algebra, no amplitude content. -/
theorem ehGoodPair_kReflect_iff_ehGoodPairPlus (m ℓ d j k : ℕ) (hk : k < 2 ^ ℓ) :
    FormalRV.Audit.Gidney2025.EkeraHastad.EHGoodPair m ℓ d j (kReflect ℓ k)
      ↔ EHGoodPairPlus ℓ m d j k := by
  have hmod : ((d : ℤ) * j + 2 ^ m * ((kReflect ℓ k : ℕ) : ℤ)) % ((2 ^ (ℓ + m) : ℕ) : ℤ)
      = (-(2 ^ m * (k : ℤ) - (d : ℤ) * j)) % ((2 ^ (ℓ + m) : ℕ) : ℤ) := by
    have hdvd : ((2 ^ (ℓ + m) : ℕ) : ℤ)
        ∣ (-(2 ^ m * (k : ℤ) - (d : ℤ) * j)) - ((d : ℤ) * j + 2 ^ m * ((kReflect ℓ k : ℕ) : ℤ)) := by
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · have hkr : kReflect ℓ k = 0 := by rw [hk0]; simp [kReflect]
        rw [hkr, hk0]; simp
      · have hkr : ((kReflect ℓ k : ℕ) : ℤ) = 2 ^ ℓ - (k : ℤ) := by
          unfold kReflect; rw [Nat.mod_eq_of_lt (by omega : 2 ^ ℓ - k < 2 ^ ℓ),
            Nat.cast_sub (by omega : k ≤ 2 ^ ℓ)]; push_cast; ring
        rw [hkr]
        have heq : (-(2 ^ m * (k : ℤ) - (d : ℤ) * j)) - ((d : ℤ) * j + 2 ^ m * (2 ^ ℓ - (k : ℤ)))
            = -((2 ^ (ℓ + m) : ℕ) : ℤ) := by push_cast; rw [pow_add]; ring
        rw [heq]; exact (dvd_neg).mpr dvd_rfl
    exact Int.modEq_iff_dvd.mpr hdvd
  have hbm : Int.bmod ((d : ℤ) * j + 2 ^ m * ((kReflect ℓ k : ℕ) : ℤ)) (2 ^ (ℓ + m))
      = Int.bmod (-(2 ^ m * (k : ℤ) - (d : ℤ) * j)) (2 ^ (ℓ + m)) := by
    rw [← Int.emod_bmod ((d : ℤ) * j + 2 ^ m * ((kReflect ℓ k : ℕ) : ℤ)) (2 ^ (ℓ + m)),
        ← Int.emod_bmod (-(2 ^ m * (k : ℤ) - (d : ℤ) * j)) (2 ^ (ℓ + m)), hmod]
  unfold FormalRV.Audit.Gidney2025.EkeraHastad.EHGoodPair EHGoodPairPlus
    FormalRV.Audit.Gidney2025.EkeraHastad.cresid
  rw [hbm, abs_bmod_neg]

/-- **The plus/minus good-OUTCOME sets coincide** (the first-register `j` sets): via the predicate bridge
    and the `kReflect` involution, `∃k EHGoodPair m ℓ d j k ↔ ∃k EHGoodPairPlus ℓ m d j k`. -/
theorem ehCfsGoodOutcomesPlus_eq (ℓ m d : ℕ) :
    ehCfsGoodOutcomesPlus ℓ m d = goodOutcomes ℓ m d := by
  unfold ehCfsGoodOutcomesPlus goodOutcomes
  apply Finset.filter_congr
  intro j _
  constructor
  · rintro ⟨k, hk, hgp⟩
    exact ⟨kReflect ℓ k, kReflect_lt ℓ k, (ehGoodPair_kReflect_iff_ehGoodPairPlus m ℓ d j k hk).mpr hgp⟩
  · rintro ⟨k, hk, hgp⟩
    refine ⟨kReflect ℓ k, kReflect_lt ℓ k, ?_⟩
    exact (ehGoodPair_kReflect_iff_ehGoodPairPlus m ℓ d j (kReflect ℓ k) (kReflect_lt ℓ k)).mp
      (by rwa [kReflect_involutive ℓ k hk])

/-! ## §5. The convention/target bridge (concrete↔concrete) and the CFS plus floor. -/

/-- **The remaining CFS↔sibling convention/target bridge — CONCRETE↔CONCRETE (no free `ℝ`).**  The all-pair
    CFS plus ideal Born (`ehMinusFibrePlusGoodPairProbBornAll`) dominates the proven-floored sibling minus ideal
    Born.

    ⚠ HONEST scope of the remaining gap.  The `k`-reflection PROVED here is at the PREDICATE level only
    (`ehGoodPair_kReflect_iff_ehGoodPairPlus`, `ehCfsGoodOutcomesPlus_eq`).  It does NOT by itself discharge
    this bridge, because the sibling `groupFibreSum` is the Born marginal of the MINUS target
    `ehModexpGroupTarget = g^{x−d·y}` (a valid `EHWeldSetting` FORCES `y_inv = (g^d)⁻¹`), while the CFS event is
    PLUS (`ehCfsTarget = g^{x+d·y}`); under no-wrap `groupFibreSum S j k = ehProb ℓ m d j k` (minus phase), and
    the plus-good `(j,k)` are NOT the minus-good ones — so the per-pair floor does NOT transfer by the partner
    reflection alone.  Discharging this needs the TARGET-INVERSE amplitude reflection (reindexing inside
    `fiberCtrl`, conjugating the QFT kernel and inverting the group target), a concrete-but-deep math step.
    Carried here as a NAMED concrete-vs-concrete premise (NOT empirical, NOT a free `ℝ`, NOT the misleading
    `kPair`-vs-`Classical.choose`-partner reduction of the previous round). -/
def EHPlusMinusConventionBridge (S : EHWeldSetting) : Prop :=
  ehIdealGroupGoodProbBorn S ≤ ehMinusFibrePlusGoodPairProbBornAll S

/-- Given the concrete convention/target bridge, the CONCRETE CFS all-pair plus ideal Born inherits the sibling
    PROVEN `≥ 1/8` floor. -/
theorem ehMinusFibrePlusGoodPairProbBornAll_ge_eighth_of_bridge (S : EHWeldSetting)
    (hnw : EHNoWrap S) (hbridge : EHPlusMinusConventionBridge S) :
    (1 / 8 : ℝ) ≤ ehMinusFibrePlusGoodPairProbBornAll S :=
  le_trans (ehIdealGroupGoodProbBorn_ge_eighth S hnw) hbridge

/-! ## §6. The conditional success theorem — NO free ideal real, ALL-PAIR concrete event. -/

/-- ⚠ **LEGACY (off-main-line, MINUS-convention route; superseded cont. 60).**  This wrapper routes through the
    auxiliary MINUS-target Born `ehMinusFibrePlusGoodPairProbBornAll` + the `EHPlusMinusConventionBridge` premise.
    The MAIN-LINE end-to-end theorem is now `EHDirectPlusNoWrapReindex.ehWeldedEHConditionalSuccess_directPlusGroupLegB`,
    which floors the ACTUAL DIRECT-PLUS group event `ehGroupPlusGoodPairProbBornAll` with NO convention bridge.
    Kept for provenance; do NOT build new work on this or on `EHPlusMinusConventionBridge`.

    **★★★ WELDED EH CONDITIONAL SUCCESS with a CONCRETE ALL-PAIR ideal Born (`_concreteLegB`).**  The former
    free `cfsIdealPlus : ℝ` (and the `Classical.choose`-partner object) are GONE — the ideal event is the
    CONCRETE all-pair `ehMinusFibrePlusGoodPairProbBornAll S` (same shape as the actual `ehWeldedGoodPairProbPlus`),
    whose `≥ 1/8` floor is via `ehMinusFibrePlusGoodPairProbBornAll_ge_eighth_of_bridge` (`EHNoWrap` + the
    concrete↔concrete `EHPlusMinusConventionBridge`).  Parameter bridge enforced STRUCTURALLY (`S.g/S.N/S.ℓ/
    S.m/S.d`).  Remaining premises, all NAMED & non-arbitrary: `hbridge` (concrete target-inverse reflection,
    math — see its ⚠ note), `hnw` (`EHNoWrap`, number-theoretic), `hDeficit` (Leg A, dischargeable), `hdeg`
    (EMPIRICAL Assumption 2 on the CONCRETE all-pair event).  ⚠ Still CONDITIONAL, NO free ideal real remains. -/
theorem ehWeldedEHConditionalSuccess_concreteLegB (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin M accBits t : ℕ) (W : ℕ)
    (S : EHWeldSetting) (pDeviant Sprop deficit εS : ℝ)
    (hnw : EHNoWrap S) (hbridge : EHPlusMinusConventionBridge S)
    (hDeficit : deficit ≤ εS) (hA2 : WeldedMaskingA2 pDeviant Sprop deficit)
    (hdeg : (1 - pDeviant) * ehMinusFibrePlusGoodPairProbBornAll S
      ≤ ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin S.g S.N S.ℓ S.m S.d M accBits t
          (ehUniformAmp S.ℓ S.m) W)
    (_hSprop : 0 ≤ Sprop) (_hεS : 0 ≤ εS) (hsum_le : Sprop + εS ≤ 1) :
    (1 - (Sprop + εS)) * (1 / 8 : ℝ)
      ≤ ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin S.g S.N S.ℓ S.m S.d M accBits t
          (ehUniformAmp S.ℓ S.m) W := by
  have hpD : pDeviant ≤ Sprop + εS := le_trans hA2 (by linarith [hDeficit])
  have hfloor : (1 / 8 : ℝ) ≤ ehMinusFibrePlusGoodPairProbBornAll S :=
    ehMinusFibrePlusGoodPairProbBornAll_ge_eighth_of_bridge S hnw hbridge
  have h1 : (1 - (Sprop + εS)) * (1 / 8 : ℝ) ≤ (1 - pDeviant) * ehMinusFibrePlusGoodPairProbBornAll S :=
    mul_le_mul (by linarith [hpD]) hfloor (by norm_num) (by linarith [hpD, hsum_le])
  exact le_trans h1 hdeg

#verify_clean ehIdealGroupGoodProbBorn_ge_eighth
#verify_clean ehComposedGoodProbBorn_ge_eighth
#verify_clean kReflect_involutive
#verify_clean ehGoodPair_kReflect_iff_ehGoodPairPlus
#verify_clean ehCfsGoodOutcomesPlus_eq
#verify_clean ehMinusFibrePlusGoodPairProbBornAll_ge_eighth_of_bridge
#verify_clean ehWeldedEHConditionalSuccess_concreteLegB

end FormalRV.CFS
