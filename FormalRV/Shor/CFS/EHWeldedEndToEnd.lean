/-
  FormalRV.Shor.CFS.EHWeldedEndToEnd — the END-TO-END conditional CFS/EH semantic theorem on the welded circuit.

  This pushes past the good-pair lower bound toward the actual Shor/CFS statement: on the EXACT syntactic welded
  circuit `ehPeriodFindingCircuitBR` / oracle `selectTruncEHModexpOf`, under three clearly-named conditions —
    (A2)  Gidney's masked-measurement-stability Assumption 2 (`Gidney25WeldedAssumption2EH`, cont. 73);
    (L1/L2)  the Ekerå Lemma-1 / Lemma-2 distributional obligations on the welded `(j,k)` marginal (these are NOT
             implied by the good-pair probability alone, so they are carried as explicit named hypotheses); and
    (EH)  the Ekerå–Håstad factoring data `d = p+q-2`, `N = p·q` —
  the welded good-pair probability meets the proven `1/8` floor (degraded by A2), the welded-derived Ekerå success
  quantity meets its two-factor bound, AND the factors are recovered.

  ⚠ Honesty:
  • NO free real probability; every bound lands on a CONCRETE welded object.
  • NO arbitrary carried `EkeraDLPSuccess`: the Ekerå bound is `ehWeldedEkeraSuccess_ge_of_decomposition`, which
    CONSTRUCTS the success instance from the welded marginals + L1/L2 (the superseded free-`S`
    `ehWeldedEkeraShortDLPSuccess_ge` is NOT used).
  • The `1/8` floor conjunct is via the cont.-73 canonical `gidney25_welded_EH_semantic_success_under_Assumption2`
    (proven direct-plus group floor + the A2 transfer), NOT the legacy `WeldedDirectPlusMaskingA2` route.
  • CONDITIONAL on A2 + L1/L2; the factor recovery is the PROVEN classical `ekera_hastad_recovery`.  NOT
    unconditional closure; NO resource counting.  No `sorry`/`admit`/`axiom`/`native_decide`.
-/
import FormalRV.Shor.CFS.EHWeldedAssumption2
import FormalRV.Shor.CFS.EHWeldedEkeraDecomposition
import FormalRV.Shor.CFS.EkeraHastad
import FormalRV.Verifier.ProofGate

namespace FormalRV.CFS

open scoped BigOperators

/-- **★★★ END-TO-END CONDITIONAL CFS/EH SEMANTIC THEOREM (welded syntactic circuit).**  On the exact welded
    circuit `ehPeriodFindingCircuitBR` / oracle `selectTruncEHModexpOf`, under Gidney Assumption 2 (`hA2`), the
    NAMED Ekerå Lemma-1/Lemma-2 welded obligations (`hL1 : WeldedLemma1Plus`, `hL2 : WeldedLemma2Plus`; `hbal_sub`
    the balanced-set side condition), and the Ekerå–Håstad factoring data (`hd`, `hNpq`), the following THREE hold
    simultaneously:
    (1) the actual welded good-pair probability meets the proven `1/8` group floor degraded by `2√(2·ε/S)`;
    (2) the welded-derived Ekerå two-factor success quantity is met on the actual welded good-mass marginal
        (instance CONSTRUCTED from the welded marginals — no free `EkeraDLPSuccess`);
    (3) the factors are recovered: `p·(d−p+2) = N ∧ p² + N = (d+2)·p`.

    ⚠ SCOPE of conjunct (3) — factor recovery (P5).  This is the DETERMINISTIC Ekerå–Håstad recovery of the factors
    FROM a known discrete log `d` (`ekera_hastad_recovery`, pure number theory on the `hd : d = p+q−2`, `hNpq` data).
    The SAMPLED-measurement → `d` postprocessing is what conjunct (2) represents: the Ekerå two-factor SUCCESS
    quantity `ekeraGoodFactor·ekeraBalancedFactor` lower-bounds the good-mass on the balanced set, and Ekerå's
    lattice postprocessing recovers `d` from a good balanced pair with that success probability.  Chaining (2)→`d`
    is exactly what `WeldedLemma1Plus`/`WeldedLemma2Plus` encode as the still-OPEN distributional content (see the
    STEP-A blocker below); this theorem does NOT yet prove "sampling the welded circuit yields `d` with probability
    `≥ …`" unconditionally — it is conditional on `hL1`/`hL2`.

    ⚠ The `hL1`/`hL2` fields are NOT discharged here (Ekerå 2023 Lemma 1/2).  ⚠ They must NOT be proved directly on
    the truncated/masked welded marginal (that marginal is NOT the ideal short-DLP distribution — Gidney A2 is
    precisely the gap between them).  The correct route SPLITS into: (i) `IdealStepAPlus` — the EXACT direct-plus
    group Born marginal (`ehCircuitMeasProbPlus`/`groupFibreSumPlus`) equals the canonical short-DLP distribution;
    (ii) the ideal Ekerå Lemma-1 (trigamma good fraction) and Lemma-2 (balanced-lattice mass) on THAT ideal
    distribution; (iii) an A2 success-event transfer moving the ideal Ekerå success to this welded circuit with the
    `pDeviant` loss.  The per-pair PEAK floor is provably incommensurable with `ekeraGoodFactor` and does NOT close
    Lemma 1.  This is the strongest current repo-compatible "welded circuit ⇒ (A2, L1/L2) ⇒ good pair + factor
    recovery" statement; the ideal-lemmas + A2-transfer route is the path to discharging `hL1`/`hL2`. -/
theorem gidney25_welded_EH_end_to_end_under_Assumption2
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g h N ℓ m d M accBits t : ℕ) (W S eps r : ℕ)
    (τ Δ tE : ℕ) (balancedJ : Finset ℕ) (p q : ℕ)
    (h_pow : h ≡ g ^ d [MOD N]) (h_period : g ^ r ≡ 1 [MOD N]) (hr : 0 < r)
    (h_min : ∀ s, 0 < s → s < r → ¬ (g ^ s ≡ 1 [MOD N])) (hN : 0 < N) (hbitsN : N ≤ 2 ^ bits)
    (hnwR : 2 ^ (ℓ + m) + 2 ^ ℓ * d ≤ r) (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hd0 : 0 < d) (hdlt : d < 2 ^ m)
    (hA2 : Gidney25WeldedAssumption2EH P ainvssOf numP w bits numWin g h N ℓ m d M accBits t W S eps)
    (hbal_sub : balancedJ ⊆ Finset.range (2 ^ (ℓ + m)))
    (hL1 : WeldedLemma1Plus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W τ balancedJ)
    (hL2 : WeldedLemma2Plus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W τ Δ tE balancedJ)
    (hd : d = p + q - 2) (hNpq : N = p * q) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ((1 / 8 : ℝ) - 2 * Real.sqrt (2 * ((eps : ℝ) / (S : ℝ)))
        ≤ ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W)
      ∧ (ekeraGoodFactor τ * ekeraBalancedFactor Δ tE τ
          ≤ ∑ j ∈ balancedJ,
              ehWeldedGoodMassPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W j)
      ∧ (p * (d - p + 2) = N ∧ p * p + N = (d + 2) * p) :=
  ⟨gidney25_welded_EH_semantic_success_under_Assumption2 P ainvssOf numP w bits numWin g h N ℓ m d M accBits t
      W S eps r h_pow h_period hr h_min hN hbitsN hnwR hℓ hm hd0 hdlt hA2,
   ehWeldedEkeraSuccess_ge_of_decomposition P ainvssOf numP w bits numWin g N ℓ m d M accBits t
      (ehUniformAmp ℓ m) W τ Δ tE balancedJ hbal_sub hL1.bal_pos hL1.good_ratio hL2.balanced,
   ekera_hastad_recovery p q d N hd hNpq hp hq⟩

#verify_clean gidney25_welded_EH_end_to_end_under_Assumption2

end FormalRV.CFS
