/-
  FormalRV.Shor.CFS.EHIdealBornFloorBridge — the PROVEN plus/minus good-pair predicate-reflection block
  (kernel-clean, pure `Int.bmod`, NO amplitude content).

  ## What is PROVEN here (kernel-clean, no assertion-wiring)

  `kReflect_involutive`, `ehGoodPair_kReflect_iff_ehGoodPairPlus`, `ehCfsGoodOutcomesPlus_eq` — the good-pair
  predicate `k`-reflection (`k ↦ (2^ℓ − k) mod 2^ℓ`) and the induced good-`j` OUTCOME set equality
  (`ehCfsGoodOutcomesPlus = goodOutcomes`).  These are load-bearing for the E(shots) capstone
  (`ehCfsGoodOutcomesPlus_eq` is consumed by the money theorem).  No `sorry`/`admit`/axioms.

  ## Historical note (deleted stack)

  This file previously also carried a deprecated MINUS-convention Born-mass stack (an ideal group / composed-
  circuit good-event probability with a `≥ 1/8` floor, a plus-good event over the minus-target `groupFibreSum`,
  a named convention-bridge premise, and a legacy conditional-success wrapper).  That route was off-the-main-
  line: the sibling `FormalRV.Audit.GidneyEkera2021` Born marginal is the INVERSE-BASE MINUS target `g^{x−d·y}`,
  whereas the paper (Gidney25 main.tex:832,835) and the CFS line are DIRECT-PLUS `g^{x+d·y}`, so it required a
  swampy target-inverse amplitude reflection and was never on the success path.  It has been DELETED; the
  DIRECT-PLUS main-line (`EHDirectPlusNoWrapReindex.ehWeldedEHConditionalSuccess_directPlusGroupLegB`, flooring
  the actual direct-plus group event `ehGroupPlusGoodPairProbBornAll` with no convention bridge) supersedes it
  entirely.
-/
import FormalRV.Audit.GidneyEkera2021.Setting.EHNoWrapReindex
import FormalRV.Audit.GidneyEkera2021.Oracle.OracleWeld.EHComposedCircuitWeld
import FormalRV.Shor.CFS.EHWeldedStateOverlap

namespace FormalRV.CFS

open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld
open FormalRV.Audit.GidneyEkera2021.EHNoWrapReindex
open FormalRV.Audit.GidneyEkera2021.EHComposedCircuitWeld
open FormalRV.Shor.EkeraHastad.EkeraEndToEnd
open scoped BigOperators Classical

/-! ## §3. The CONCRETE CFS plus-convention ideal good-event probability (no free `ℝ`). -/

/-- Plus-convention good first-register outcomes: `j` admitting a `EHGoodPairPlus` partner. -/
noncomputable def ehCfsGoodOutcomesPlus (ℓ m d : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ (ℓ + m))).filter (fun j => ∃ k : ℕ, k < 2 ^ ℓ ∧ EHGoodPairPlus ℓ m d j k)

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
    FormalRV.Shor.EkeraHastad.EkeraHastad.EHGoodPair m ℓ d j (kReflect ℓ k)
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
  unfold FormalRV.Shor.EkeraHastad.EkeraHastad.EHGoodPair EHGoodPairPlus
    FormalRV.Shor.EkeraHastad.EkeraHastad.cresid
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

#verify_clean kReflect_involutive
#verify_clean ehGoodPair_kReflect_iff_ehGoodPairPlus
#verify_clean ehCfsGoodOutcomesPlus_eq

end FormalRV.CFS

#verify_clean FormalRV.CFS.ehCfsMemGoodOutcomesPlus_lt
#verify_clean FormalRV.CFS.kReflect_lt
#verify_clean FormalRV.CFS.abs_bmod_neg
