/-
  FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass
  ════════════════════════════════════════════════════════════════════════════
  DISCHARGING `ResourceSeparatingMassBound` (EHResourceCircuitMultiRunEndToEnd §4) — the resource
  circuit's multi-run SEPARATING success — via a DEVIATION BRIDGE to the flat ladder, NOT a per-outcome
  floor (the resource circuit's deviation ledger lacks one).

  ──────────────────────────────────────────────────────────────────────────────
  ★ THE INSIGHT (why a deviation bridge works).
  • The flat ladder IS the ideal: `composedGoodMeasProb = groupGoodMeasProb = ehProb` at good outcomes
    under `EHNoWrap`, and its multi-run SEPARATING mass is ALREADY PROVEN:
      `EHFlatLadderEndToEnd.eh_multiSeparating_success_ge`:
        `(1/2)(1/8)^s ≤ ∑ J ∈ sepGoodTuples, ∏ i, composedGoodMeasProb S … (J i)`.
  • The resource circuit `ehTwoBaseWindowedInPlaceReducedFoldAtMul` is `pmDist`-close to that same ideal
    (`EHMulFoldTwoBase.ehTwoBaseWindowedInPlaceReducedFoldAtMul_pmDist_le`, an L2 STATE distance).
  • Product distributions TELESCOPE: for per-run sub-probabilities `P` (resource) and `Q` (ideal),
      `|∑_J ∏_i P(J i) − ∑_J ∏_i Q(J i)| ≤ s · ∑_x |P x − Q x|`   (NOT exponential in #tuples).
    So `resource_sep_mass ≥ ideal_sep_mass − s·(L1 deviation) ≥ (1/2)(1/8)^s − s·dev > 0` whenever
    `s·dev < (1/2)(1/8)^s` (`hdev`).  ⚠️ See the PADDING FINDING below: `hdev` is NOT met by the MINIMAL
    ≥1/16 padding — it requires a LARGER coset pad (a bigger circuit).

  ──────────────────────────────────────────────────────────────────────────────
  ★ WHAT IS PROVEN HERE (kernel-clean).
    §1 PART 1 — the MULTI-RUN PRODUCT-DEVIATION lemma (the one new result, fully abstract & reusable):
       • `multiRun_sum_abs_prod_dev_le` — `∑_J |∏P − ∏Q| ≤ s·∑_x|P x − Q x|` over ALL tuples, by
         induction on `s` (telescoping through `Fin.cons`; each dropped coordinate contributes a marginal
         sum `≤ 1`, so NO blow-up).  This is the standard "product-measure TV ≤ sum of marginal TVs".
       • `multiRun_prod_dev_le` — the same bound for the DIFFERENCE OF SUMS over any tuple subset `T`.
       • `multiRun_prod_lower_of_dev` — the LOWER-bound corollary: `L ≤ ∑_T ∏Q` and `∑|P−Q| ≤ dev` ⟹
         `L − s·dev ≤ ∑_T ∏P`.
    §2 PART 2 — the DEVIATION BRIDGE to the resource circuit's separating mass:
       • `resource_multiSeparating_success_ge` — feeds the PROVEN flat-ladder ideal bound
         `eh_multiSeparating_success_ge` into PART 1: `(1/2)(1/8)^s − s·dev ≤ ∑_{sepGoodTuples} ∏ P`.
       • `resource_multiSeparating_success_pos` — a POSITIVE constant under `hdev : s·dev < (1/2)(1/8)^s`.
    §3 PART 3 — discharging the §4 obligation + the SEPARATING capstone:
       • `resourceSeparatingMassBound_of_bridge` — from the bridge lower bound + `goodMass ≤ 1`,
         `ResourceSeparatingMassBound goodMass sepMass c` with `c = (1/2)(1/8)^s − s·dev > 0`.
       • `ge2021_resourceCircuit_multiRun_separating_end_to_end` — the capstone with the ALL-GOOD conjunct
         REPLACED by the SEPARATING success (positive constant) + REAL `ehMultiRecover = d` + factors.

  ★ HONEST SCOPE — WHAT `P` IS, and the remaining concrete residual (named, NOT faked).
  ⚠️ WHAT `P` IS (this is load-bearing — an earlier draft got it wrong).  `P x` is the resource circuit's
  Born probability at the CANONICAL-PARTNER control `(x, kPair … x)` — the resource analog of
  `composedGoodMeasProb` (which is exactly the IDEAL's Born prob at that same canonical control: `= 0` off
  good outcomes, total mass `≈ 1/8`).  `P` is NOT the full first-register control marginal `∑_k prob(x,k)`
  (mass `≈ 1`): that object is `Ω(1)`-far in L1 from `Q := composedGoodMeasProb` (which is `0` on the
  `≈ 7/8` bad outcomes), so NO padding could make its deviation small.  With the correct canonical-partner
  `P`, both `P` and `Q` are the SAME kind of sub-distribution (mass `≈ 1/8`, `0` off good), and
  `∏_i P(J i)` is the joint prob of the `s` runs landing on the good tuple `J` at its canonical partners —
  the quantity the bridge bounds.
  ─ The per-run L1 deviation `hdevL1 : ∑_x |P x − composedGoodMeasProb … x| ≤ dev` is carried EXPLICITLY,
    but it is NOT an unexposed gap.  The repo already proves the `[0,1]`-weighted 2-Lipschitz bound
    `E2SuccessDeviation.prob_success_weighted_diff_le_two_dist` (`|∑ c·P(·|φ) − ∑ c·P(·|ψ)| ≤ 2·pmDist`),
    and `sum_abs_le_two_of_weighted` (§1, PROVEN here) turns ANY such weighted bound into the per-outcome
    L1 `∑_x |P − Q| ≤ 2·(weighted bound) ≤ 4·pmDist` (a direct Born argument
    `||a|²−|b|²| ≤ |a−b|(|a|+|b|)` + Cauchy–Schwarz sharpens the constant to `≤ 2·pmDist` — the value the
    PADDING FINDING below uses; either constant leaves `hdev` failing at the minimal ≥1/16 padding).
    So `hdevL1` REDUCES to: (i) the `pmDist` bound
    `ehTwoBaseWindowedInPlaceReducedFoldAtMul_pmDist_le` (at the padding the finding below requires), and
    (ii) IDENTIFYING `composedGoodMeasProb`'s reference state (the flat-ladder ideal) with the resource
    fold's ideal target so the weighted lemma's `φ,ψ` are the resource-fold and ideal states.
    `resource_multiSeparating_success_ge_of_weighted` exposes this reduction directly (takes the weighted
    bound `D`, gives `dev = 2·D`).  Step (ii) — the state bookkeeping tying the two ideal descriptions
    together — is the genuine remaining work; mechanical (no new physics, no number theory), carried rather
    than fabricated.  The Born facts (`hP0/hP1/hQ0/hQ1`, nonneg and sum `≤ 1`) are standard, carried explicitly.

  ⚠️⚠️ PADDING FINDING (corrected — the MINIMAL ≥1/16 padding is NOT enough; do not fake).  `hdev :
  s·dev < (1/2)(1/8)^s` is a concrete, satisfiable padding+run-count inequality — but it is NOT met by
  the MINIMAL padding the ≥1/16 theorem requires.  That padding (`8192·(nY+nX)²·mulNumWin ≤ 2^cm`) only
  forces the ≥1/16 error `2·(nY+nX)·√(8·mulNumWin/2^cm) ≤ 1/16`, i.e. `pmDist ≤ 1/32`, so the GUARANTEED
  L1 bound is only `dev ≤ 2·pmDist ≤ 1/16`.  Then `s·dev ≤ s/16`, which at `s = 2` is `1/8 ≫ 1/128 =
  (1/2)(1/8)^2` — `hdev` FAILS at the minimal ≥1/16 padding.  To GUARANTEE `hdev` one needs
  `dev < (1/2)(1/8)^s / s`, hence (via `dev ≤ 2·(nY+nX)·√(8·mulNumWin/2^cm)`) roughly
  `2^cm ≳ 2^{7+6s}·s²·(nY+nX)²·mulNumWin` — at `s = 2` about `2^{21}·(nY+nX)²·mulNumWin`, a `256×` factor
  (**≈ +8 bits of `cm`**) over the ≥1/16 padding `2^{13}·(nY+nX)²·mulNumWin`, and growing ~`+6` bits per
  extra run (`s=3`: +15 bits; `s=4`: +22 bits).  So POSITIVE separating mass needs a coset pad LARGER than
  the ≥1/16 one — a bigger circuit (more coset-pad qubits), NOT the same object at the same padding.
  ★ DOES GE2021's ACTUAL `cm` satisfy `hdev`? — RESOLVED in §5 (all facts PROVEN there).  The paper's
  reported error `WindowedCostModel.totalDeviation = 41/2^29 ≈ 7.64e-8` is a LINEAR wrap deviation
  (`numAdds·n/(1024·2^gpad)`, `∝ 1/2^cm`), NOT the L2 √-`pmDist` bound `(nY+nX)·√(…/2^cm)` (`∝ √(1/2^cm)`)
  that `hdev` rides — a categorical LINEAR-vs-√ difference (the naive check conflates them).  GE2021's
  ACTUAL pad is `2^gpad = n²·n_e·1024 = 13009455939584 ≈ 2^43.57` (RSA-2048; `WindowedCostModel`), and the
  PROVEN √-`pmDist` threshold for `hdev` is `cm ≥ 45` (`≈ 2^44.4`; `hdev_of_sqrt_dev` +
  `hdev_rsa2048_sqrt_clears_cm45`/`_fails_cm44`) — so GE2021's real pad is BELOW the √-threshold by `< 1`
  bit (`ge2021_gpad_below_sqrt_threshold`).  ★★ ROUND-6 ADVANCE (§6 + `EHFoldTightPmDist`): the LOOSE √ bound
  (`cm ≥ 45`) is SUPERSEDED by a `√(nY+nX) ≈ 25`× TIGHTER bound.  `EHFoldTightPmDist.pmDist_tight_of_union_agree_off`
  (PROVEN, kernel-clean) applies `pmDist_le_of_agree_off` ONCE at the UNION bad set (Born-weight
  ℓ²-subadditivity `bornWeightOn_biUnion_le`) instead of the coherent per-pass triangle, giving
  `pmDist ≤ 2√((nY+nX)·coset_ε)`.  Its threshold constant `A'²·B'` is `(nY+nX)`× smaller
  (`tight_vs_loose_threshold_factor` — EXACT, `mulNumWin`-independent), dropping the `hdev` threshold
  `~9.25` bits: to `cm ≥ 36` at the optimistic `mulNumWin = 30` (`hdev_tight_clears_cm36` / `_fails_cm35`)
  or `cm ≥ 39` at the realistic `mulNumWin = ⌈bits/wMmax⌉ ≈ 410`.  Either way GE2021's `cm ≈ 43.57` CLEARS
  — robustly for ANY `mulNumWin ≤ 4096` (`hdev_tight_ge2021_clears_param`; true cutoff `≈ 6909`), so the
  same-object conclusion does NOT depend on the exact `mulNumWin`.  ⇒ VERDICT (round 6): under the tight bound the separating success is
  SAME-OBJECT at GE2021's ACTUAL `cm` — NOT a bigger circuit, and the prior "loose √ is ~1 bit short" is
  SUPERSEDED.  The abstract tight-bound ENGINE and the threshold arithmetic are PROVEN; same-object now rests
  on exactly ONE concrete open obligation, `EHFoldTightPmDist.FoldTightAgreeOff` (the fold agrees with the
  ideal off the INPUT-indexed ideal-wrap set + per-pass masses ≤ `coset_ε` — the milestone the repo avoided
  via the triangle; NOT via a naive union of the per-pass bad sets, which are not gate-invariant — see that
  file's STEP-0 verdict).  `hdev` and `hdevL1` remain carried EXPLICITLY, now reduced to that one agree-off
  plus the coset-marginal identification.  (`totalDeviation`'s `7.64e-8` is the WRAP component, still not
  identical to the coset-band L1 — but the tight √-bound no longer needs it.)

  ★ SAME OBJECT / RESOURCE COUNT.  `P` is INTENDED to be the canonical-partner probability (above) of the
  SAME `ehTwoBaseWindowedInPlaceReducedFoldAtMul` FAMILY whose T/Toffoli count is proven separately
  (`EHOracleTCount`) — but in THIS file `P` is carried ABSTRACTLY (a free `Fin (2^(ℓ+m)) → ℝ` with the Born
  + L1 hypotheses); it is NOT yet instantiated to that circuit's realized `prob_partial_meas` distribution
  (doing so is residual step (ii) above).  Per §5's resolution, GE2021's ACTUAL coset pad (`2^gpad ≈ 2^43.6`)
  sits essentially AT the √-`pmDist` `hdev` threshold (`cm ≈ 45`, `< 1` bit short), and a `7.64e-8`-magnitude
  fidelity WOULD clear `hdev` (`hdev_holds_at_true_deviation`) — so same-object at GE2021's real parameters is
  PLAUSIBLE/LIKELY but NOT PROVEN, reduced to ONE open sub-lemma (a tighter √→linear coset-band `pmDist`
  bound, `~1` bit from the boundary), NOT the "+8 bits bigger circuit" the minimal-≥1/16-padding reading
  suggested (that `+8` was vs the loose ≥1/16 minimum `cm ≈ 36`, not GE2021's real `cm ≈ 43.6`).  The gap to
  a KERNEL proof is that `<1`-bit-loose √-vs-linear `pmDist` bound (§5), NOT a bigger circuit; neither count
  is re-derived here.  `EHNoWrap` is the sole NUMBER-THEORETIC assumption (→ small-gcd via `EHNoWrapRSASetup`); the OTHER
  live carried hypotheses are `hdevL1` (the pmDist-marginal L1 step + coset-ideal↔`composedGoodMeasProb`
  bridge — the un-discharged §4 residual, NOT number-theoretic but also NOT yet proven here), `hdev` (the
  bigger-pad padding inequality above), `hregime`, and the Born facts — all satisfiable/non-analytic but
  explicitly LIVE (do not read `EHNoWrap`-sole as "everything else discharged").  Still the resource
  in-place REDUCED-fold object — NOT the ≥1/16 flat-ladder variant nor a separate weld.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.Deviation.Resource.EHResourceCircuitMultiRunEndToEnd
import FormalRV.Audit.GidneyEkera2021.Capstone.EHFlatLadderEndToEnd
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass

open scoped BigOperators
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting EHNoWrap)
open FormalRV.Audit.GidneyEkera2021.EHComposedCircuitWeld (composedGoodMeasProb)
open FormalRV.Audit.GidneyEkera2021.EHFlatLadderEndToEnd (eh_multiSeparating_success_ge)
open FormalRV.Audit.GidneyEkera2021.EHResourceCircuitMultiRunEndToEnd
  (ResourceSeparatingMassBound ge2021_resourceCircuit_multiRun_recovery)
open FormalRV.Shor.EkeraHastad.EkeraHastad (EHGoodPair ekera_recover_actual)
open FormalRV.Shor.EkeraHastad.EHMultiRunSeparating (sepGoodTuples ehMultiRecover)

/-! ## §1. PART 1 — the multi-run PRODUCT-DEVIATION lemma (abstract, reusable). -/

/-- **★★ PART 1 core — product-distribution L1 deviation TELESCOPES (no blow-up).**  For per-run
    sub-probabilities `P, Q : α → ℝ` (`0 ≤ ·`, marginal `∑ ≤ 1`), the total L1 distance between the
    `s`-fold product distributions, summed over ALL tuples, is at most `s ·` the single-run L1
    distance: `∑_J |∏_i P(J i) − ∏_i Q(J i)| ≤ s·∑_x |P x − Q x|`.  This is the standard "product-measure
    total variation ≤ sum of marginal total variations", proven by induction on `s` via `Fin.cons`:
    the step splits `∏ = (head)·(tail)`, the head contributes one L1 term and the tail's marginal sums
    (`∑ P ≤ 1`, `∑ Q ≤ 1`) keep the recursion linear rather than exponential in `#tuples`. -/
theorem multiRun_sum_abs_prod_dev_le {α : Type*} [Fintype α] (P Q : α → ℝ)
    (hP0 : ∀ x, 0 ≤ P x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hP1 : ∑ x, P x ≤ 1) (hQ1 : ∑ x, Q x ≤ 1) (s : ℕ) :
    ∑ J : Fin s → α, |(∏ i, P (J i)) - (∏ i, Q (J i))| ≤ (s : ℝ) * ∑ x, |P x - Q x| := by
  have hD0 : 0 ≤ ∑ x, |P x - Q x| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hSQ0 : 0 ≤ ∑ x, Q x := Finset.sum_nonneg (fun x _ => hQ0 x)
  induction s with
  | zero => simp
  | succ s ih =>
    have hA0 : 0 ≤ ∑ J : Fin s → α, |(∏ i, P (J i)) - (∏ i, Q (J i))| :=
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have hSQpow : (∑ x, Q x) ^ s ≤ 1 := pow_le_one₀ hSQ0 hQ1
    have hdecomp : (∑ J : Fin (s + 1) → α, |(∏ i, P (J i)) - (∏ i, Q (J i))|)
        = ∑ a : α, ∑ J' : Fin s → α,
            |P a * (∏ i, P (J' i)) - Q a * (∏ i, Q (J' i))| := by
      rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ => α))
            (fun p => |(∏ i, P ((Fin.cons p.1 p.2 : Fin (s + 1) → α) i))
                      - (∏ i, Q ((Fin.cons p.1 p.2 : Fin (s + 1) → α) i))|)
            (fun J => |(∏ i, P (J i)) - (∏ i, Q (J i))|) (fun p => by rfl)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun J' _ => ?_))
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]; simp
    rw [hdecomp]
    have hbound : ∀ a : α, ∀ J' : Fin s → α,
        |P a * (∏ i, P (J' i)) - Q a * (∏ i, Q (J' i))|
          ≤ P a * |(∏ i, P (J' i)) - (∏ i, Q (J' i))|
            + |P a - Q a| * (∏ i, Q (J' i)) := by
      intro a J'
      have hYnn : 0 ≤ ∏ i, Q (J' i) := Finset.prod_nonneg (fun i _ => hQ0 (J' i))
      calc |P a * (∏ i, P (J' i)) - Q a * (∏ i, Q (J' i))|
          = |P a * ((∏ i, P (J' i)) - (∏ i, Q (J' i))) + (P a - Q a) * (∏ i, Q (J' i))| := by
            congr 1; ring
        _ ≤ |P a * ((∏ i, P (J' i)) - (∏ i, Q (J' i)))| + |(P a - Q a) * (∏ i, Q (J' i))| :=
            abs_add_le _ _
        _ = P a * |(∏ i, P (J' i)) - (∏ i, Q (J' i))| + |P a - Q a| * (∏ i, Q (J' i)) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (hP0 a), abs_of_nonneg hYnn]
    have e1 : ∑ a : α, ∑ J' : Fin s → α, P a * |(∏ i, P (J' i)) - (∏ i, Q (J' i))|
        = (∑ a, P a) * (∑ J' : Fin s → α, |(∏ i, P (J' i)) - (∏ i, Q (J' i))|) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun a _ => (Finset.mul_sum _ _ _).symm)
    have e2 : ∑ a : α, ∑ J' : Fin s → α, |P a - Q a| * (∏ i, Q (J' i))
        = (∑ a, |P a - Q a|) * (∑ x, Q x) ^ s := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← Finset.mul_sum]; congr 1
      rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]; simp
    calc (∑ a : α, ∑ J' : Fin s → α, |P a * (∏ i, P (J' i)) - Q a * (∏ i, Q (J' i))|)
        ≤ ∑ a : α, ∑ J' : Fin s → α,
            (P a * |(∏ i, P (J' i)) - (∏ i, Q (J' i))| + |P a - Q a| * (∏ i, Q (J' i))) :=
          Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun J' _ => hbound a J'))
      _ = (∑ a : α, ∑ J' : Fin s → α, P a * |(∏ i, P (J' i)) - (∏ i, Q (J' i))|)
            + (∑ a : α, ∑ J' : Fin s → α, |P a - Q a| * (∏ i, Q (J' i))) := by
          simp only [Finset.sum_add_distrib]
      _ = (∑ a, P a) * (∑ J' : Fin s → α, |(∏ i, P (J' i)) - (∏ i, Q (J' i))|)
            + (∑ a, |P a - Q a|) * (∑ x, Q x) ^ s := by rw [e1, e2]
      _ ≤ (∑ J' : Fin s → α, |(∏ i, P (J' i)) - (∏ i, Q (J' i))|) + (∑ x, |P x - Q x|) := by
          have h1 : (∑ a, P a) * (∑ J' : Fin s → α, |(∏ i, P (J' i)) - (∏ i, Q (J' i))|)
              ≤ (∑ J' : Fin s → α, |(∏ i, P (J' i)) - (∏ i, Q (J' i))|) := by
            calc (∑ a, P a) * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hP1 hA0
              _ = _ := one_mul _
          have h2 : (∑ a, |P a - Q a|) * (∑ x, Q x) ^ s ≤ (∑ x, |P x - Q x|) := by
            calc (∑ a, |P a - Q a|) * (∑ x, Q x) ^ s ≤ (∑ x, |P x - Q x|) * 1 :=
                  mul_le_mul_of_nonneg_left hSQpow hD0
              _ = _ := mul_one _
          linarith
      _ ≤ (s : ℝ) * (∑ x, |P x - Q x|) + (∑ x, |P x - Q x|) := by linarith [ih]
      _ = (↑(s + 1) : ℝ) * ∑ x, |P x - Q x| := by push_cast; ring

/-- **★ PART 1 headline — the difference of tuple-sums over any subset `T`.**  For any
    `T : Finset (Fin s → α)`, `|∑_{J∈T} ∏_i P(J i) − ∑_{J∈T} ∏_i Q(J i)| ≤ s·∑_x |P x − Q x|`
    (triangle inequality + `T ⊆ univ` + `multiRun_sum_abs_prod_dev_le`). -/
theorem multiRun_prod_dev_le {α : Type*} [Fintype α] (P Q : α → ℝ)
    (hP0 : ∀ x, 0 ≤ P x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hP1 : ∑ x, P x ≤ 1) (hQ1 : ∑ x, Q x ≤ 1) (s : ℕ) (T : Finset (Fin s → α)) :
    |(∑ J ∈ T, ∏ i, P (J i)) - (∑ J ∈ T, ∏ i, Q (J i))| ≤ (s : ℝ) * ∑ x, |P x - Q x| := by
  calc |(∑ J ∈ T, ∏ i, P (J i)) - (∑ J ∈ T, ∏ i, Q (J i))|
      = |∑ J ∈ T, ((∏ i, P (J i)) - (∏ i, Q (J i)))| := by rw [Finset.sum_sub_distrib]
    _ ≤ ∑ J ∈ T, |(∏ i, P (J i)) - (∏ i, Q (J i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ J : Fin s → α, |(∏ i, P (J i)) - (∏ i, Q (J i))| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun J _ _ => abs_nonneg _)
    _ ≤ (s : ℝ) * ∑ x, |P x - Q x| := multiRun_sum_abs_prod_dev_le P Q hP0 hQ0 hP1 hQ1 s

/-- **★ PART 1 lower-bound corollary.**  If `L ≤ ∑_{J∈T} ∏Q` (an ideal lower bound) and the single-run
    L1 deviation is `≤ dev`, then the perturbed product mass is at least `L − s·dev`. -/
theorem multiRun_prod_lower_of_dev {α : Type*} [Fintype α] (P Q : α → ℝ)
    (hP0 : ∀ x, 0 ≤ P x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hP1 : ∑ x, P x ≤ 1) (hQ1 : ∑ x, Q x ≤ 1) (s : ℕ) (T : Finset (Fin s → α))
    (dev L : ℝ) (hdev : ∑ x, |P x - Q x| ≤ dev) (hL : L ≤ ∑ J ∈ T, ∏ i, Q (J i)) :
    L - (s : ℝ) * dev ≤ ∑ J ∈ T, ∏ i, P (J i) := by
  have hkey := multiRun_prod_dev_le P Q hP0 hQ0 hP1 hQ1 s T
  have habs := abs_le.mp hkey
  have hmono : (s : ℝ) * ∑ x, |P x - Q x| ≤ (s : ℝ) * dev :=
    mul_le_mul_of_nonneg_left hdev (by positivity)
  linarith [habs.1, habs.2]

/-- **★ PART 1 — per-outcome L1 FROM the `[0,1]`-weighted deviation (the missing Born-L1 step, PROVEN).**
    If EVERY `[0,1]`-weighted difference is bounded by `D` (`|∑_x c x·(P x − Q x)| ≤ D` for all
    `c : α → [0,1]`), then the per-OUTCOME L1 distance is `≤ 2·D`.  Proof: split by the sign of `P − Q`
    with two `{0,1}` indicator weights; each half is a nonneg weighted sum `≤ D`.  This is EXACTLY the
    reduction that turns the repo's already-proven `[0,1]`-weighted 2-Lipschitz bound
    `E2SuccessDeviation.prob_success_weighted_diff_le_two_dist` (`|∑ c·P(·|φ) − ∑ c·P(·|ψ)| ≤ 2·pmDist`)
    into the per-outcome L1 bound `∑_x |P x − Q x| ≤ 4·pmDist` that the bridge's `hdevL1` needs — so
    `hdevL1` is NOT an unexposed gap, it is REDUCIBLE to the in-repo weighted lemma (see header). -/
theorem sum_abs_le_two_of_weighted {α : Type*} [Fintype α] (P Q : α → ℝ) (D : ℝ)
    (hw : ∀ c : α → ℝ, (∀ x, 0 ≤ c x) → (∀ x, c x ≤ 1) → |∑ x, c x * (P x - Q x)| ≤ D) :
    ∑ x, |P x - Q x| ≤ 2 * D := by
  classical
  set cp : α → ℝ := fun x => if Q x ≤ P x then 1 else 0 with hcp
  set cm : α → ℝ := fun x => if Q x ≤ P x then 0 else 1 with hcm
  have hcp0 : ∀ x, 0 ≤ cp x := by intro x; simp only [hcp]; split <;> norm_num
  have hcp1 : ∀ x, cp x ≤ 1 := by intro x; simp only [hcp]; split <;> norm_num
  have hcm0 : ∀ x, 0 ≤ cm x := by intro x; simp only [hcm]; split <;> norm_num
  have hcm1 : ∀ x, cm x ≤ 1 := by intro x; simp only [hcm]; split <;> norm_num
  have hdecomp : ∑ x, |P x - Q x|
      = (∑ x, cp x * (P x - Q x)) + (∑ x, cm x * (Q x - P x)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _
    simp only [hcp, hcm]
    split
    · rename_i h; rw [abs_of_nonneg (by linarith)]; ring
    · rename_i h; rw [abs_of_neg (by linarith)]; ring
  have h1 : ∑ x, cp x * (P x - Q x) ≤ D := by
    have hnn : 0 ≤ ∑ x, cp x * (P x - Q x) := by
      apply Finset.sum_nonneg; intro x _; simp only [hcp]; split
      · rename_i h; have : (0 : ℝ) ≤ P x - Q x := by linarith
        positivity
      · norm_num
    calc ∑ x, cp x * (P x - Q x) = |∑ x, cp x * (P x - Q x)| := (abs_of_nonneg hnn).symm
      _ ≤ D := hw cp hcp0 hcp1
  have h2 : ∑ x, cm x * (Q x - P x) ≤ D := by
    have heq : ∑ x, cm x * (Q x - P x) = -(∑ x, cm x * (P x - Q x)) := by
      rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero; intro x _; ring
    have hnn : 0 ≤ ∑ x, cm x * (Q x - P x) := by
      apply Finset.sum_nonneg; intro x _; simp only [hcm]; split
      · norm_num
      · rename_i h; have : (0 : ℝ) ≤ Q x - P x := by linarith
        positivity
    calc ∑ x, cm x * (Q x - P x) = |∑ x, cm x * (Q x - P x)| := (abs_of_nonneg hnn).symm
      _ = |∑ x, cm x * (P x - Q x)| := by rw [heq, abs_neg]
      _ ≤ D := hw cm hcm0 hcm1
  linarith [hdecomp, h1, h2]

/-! ## §2. PART 2 — the DEVIATION BRIDGE to the resource circuit's separating mass. -/

/-- **★★ PART 2 — resource separating mass `≥ (1/2)(1/8)^s − s·dev`.**  Feeding the PROVEN flat-ladder
    ideal separating bound `eh_multiSeparating_success_ge` (`Q := composedGoodMeasProb`, the ideal) and
    the per-run L1 deviation `hdevL1` into `multiRun_prod_lower_of_dev`.  `P x` is the resource circuit's
    Born prob at the CANONICAL-PARTNER control `(x, kPair … x)` (the resource analog of
    `composedGoodMeasProb`, mass `≈ 1/8` — NOT the full control marginal; see header); the Born facts
    (`hP0/hP1/hQ0/hQ1`) and the L1 deviation `hdevL1` (reducible to the `pmDist` bound via
    `sum_abs_le_two_of_weighted` + `prob_success_weighted_diff_le_two_dist` — the named residual) are
    carried explicitly. -/
theorem resource_multiSeparating_success_ge
    (S : EHWeldSetting) (w numWin ginv y_inv_inv s : ℕ)
    (hw : 0 < w) (hbits : numWin * w = S.bits) (hN2 : 2 * S.N ≤ 2 ^ S.bits)
    (hg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hnw : EHNoWrap S) (hs : 1 ≤ s) (hregime : S.m + 2 * s + 2 ≤ s * S.ℓ)
    (P : Fin (2 ^ (S.ℓ + S.m)) → ℝ) (dev : ℝ)
    (hP0 : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x ≤ 1)
    (hQ0 : ∀ x : Fin (2 ^ (S.ℓ + S.m)), 0 ≤ composedGoodMeasProb S w numWin ginv y_inv_inv (x : ℕ))
    (hQ1 : ∑ x : Fin (2 ^ (S.ℓ + S.m)), composedGoodMeasProb S w numWin ginv y_inv_inv (x : ℕ) ≤ 1)
    (hdevL1 : ∑ x : Fin (2 ^ (S.ℓ + S.m)),
        |P x - composedGoodMeasProb S w numWin ginv y_inv_inv (x : ℕ)| ≤ dev) :
    (1 / 2 : ℝ) * (1 / 8) ^ s - (s : ℝ) * dev
      ≤ ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i, P (J i) := by
  have hideal := eh_multiSeparating_success_ge S w numWin ginv y_inv_inv s hw hbits hN2 hg hyi hnw hs hregime
  exact multiRun_prod_lower_of_dev P (fun x => composedGoodMeasProb S w numWin ginv y_inv_inv (x : ℕ))
    hP0 hQ0 hP1 hQ1 s (sepGoodTuples S.m S.ℓ s S.d) dev ((1 / 2 : ℝ) * (1 / 8) ^ s) hdevL1 hideal

/-- **★★ PART 2 — the bridge from a `[0,1]`-WEIGHTED deviation bound (the repo-lemma-shaped interface).**
    Takes the weighted-difference bound `hwt` (`|∑_x c x·(P x − Q x)| ≤ D` for all `c : [0,1]`) — the exact
    shape `E2SuccessDeviation.prob_success_weighted_diff_le_two_dist` produces with `D = 2·pmDist` — and,
    via `sum_abs_le_two_of_weighted` (`∑|P−Q| ≤ 2·D`), yields the resource separating mass bound with
    `dev = 2·D`.  This makes the reduction of `hdevL1` to the in-repo 2-Lipschitz weighted lemma EXPLICIT:
    the only remaining concrete step is instantiating `hwt` at the resource-fold and ideal states (the
    state-identification residual named in the header). -/
theorem resource_multiSeparating_success_ge_of_weighted
    (S : EHWeldSetting) (w numWin ginv y_inv_inv s : ℕ)
    (hw : 0 < w) (hbits : numWin * w = S.bits) (hN2 : 2 * S.N ≤ 2 ^ S.bits)
    (hg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hnw : EHNoWrap S) (hs : 1 ≤ s) (hregime : S.m + 2 * s + 2 ≤ s * S.ℓ)
    (P : Fin (2 ^ (S.ℓ + S.m)) → ℝ) (D : ℝ)
    (hP0 : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x ≤ 1)
    (hQ0 : ∀ x : Fin (2 ^ (S.ℓ + S.m)), 0 ≤ composedGoodMeasProb S w numWin ginv y_inv_inv (x : ℕ))
    (hQ1 : ∑ x : Fin (2 ^ (S.ℓ + S.m)), composedGoodMeasProb S w numWin ginv y_inv_inv (x : ℕ) ≤ 1)
    (hwt : ∀ c : Fin (2 ^ (S.ℓ + S.m)) → ℝ, (∀ x, 0 ≤ c x) → (∀ x, c x ≤ 1) →
        |∑ x, c x * (P x - composedGoodMeasProb S w numWin ginv y_inv_inv (x : ℕ))| ≤ D) :
    (1 / 2 : ℝ) * (1 / 8) ^ s - (s : ℝ) * (2 * D)
      ≤ ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i, P (J i) :=
  resource_multiSeparating_success_ge S w numWin ginv y_inv_inv s hw hbits hN2 hg hyi hnw hs hregime
    P (2 * D) hP0 hP1 hQ0 hQ1
    (sum_abs_le_two_of_weighted P (fun x => composedGoodMeasProb S w numWin ginv y_inv_inv (x : ℕ)) D hwt)

/-- **★ PART 2 positivity — the resource separating mass is a POSITIVE constant.**  Under the
    satisfiable side-condition `hdev : s·dev < (1/2)(1/8)^s` (GE2021 padding + small `s`), the resource
    separating mass exceeds the positive constant `(1/2)(1/8)^s − s·dev > 0`. -/
theorem resource_multiSeparating_success_pos
    (S : EHWeldSetting) (w numWin ginv y_inv_inv s : ℕ)
    (hw : 0 < w) (hbits : numWin * w = S.bits) (hN2 : 2 * S.N ≤ 2 ^ S.bits)
    (hg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hnw : EHNoWrap S) (hs : 1 ≤ s) (hregime : S.m + 2 * s + 2 ≤ s * S.ℓ)
    (P : Fin (2 ^ (S.ℓ + S.m)) → ℝ) (dev : ℝ)
    (hP0 : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x ≤ 1)
    (hQ0 : ∀ x : Fin (2 ^ (S.ℓ + S.m)), 0 ≤ composedGoodMeasProb S w numWin ginv y_inv_inv (x : ℕ))
    (hQ1 : ∑ x : Fin (2 ^ (S.ℓ + S.m)), composedGoodMeasProb S w numWin ginv y_inv_inv (x : ℕ) ≤ 1)
    (hdevL1 : ∑ x : Fin (2 ^ (S.ℓ + S.m)),
        |P x - composedGoodMeasProb S w numWin ginv y_inv_inv (x : ℕ)| ≤ dev)
    (hdev : (s : ℝ) * dev < (1 / 2 : ℝ) * (1 / 8) ^ s) :
    0 < ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i, P (J i) := by
  have hge := resource_multiSeparating_success_ge S w numWin ginv y_inv_inv s hw hbits hN2 hg hyi hnw hs
    hregime P dev hP0 hP1 hQ0 hQ1 hdevL1
  linarith

/-! ## §3. PART 3 — discharge `ResourceSeparatingMassBound` + the SEPARATING capstone. -/

/-- **★★ PART 3 — discharging `ResourceSeparatingMassBound` from the bridge.**  With the resource
    all-good mass `goodMass ≤ 1` (a Born probability), the positive constant `c := (1/2)(1/8)^s − s·dev`,
    and the bridge lower bound `c ≤ sepMass`, the §4 obligation
    `ResourceSeparatingMassBound goodMass sepMass c` holds: `0 < c ∧ c·goodMass ≤ sepMass` (since
    `c·goodMass ≤ c·1 = c ≤ sepMass`).  This is the honest discharge — `c` is a genuine positive
    constant and `sepMass` is the resource circuit's separating mass, related by the deviation bridge. -/
theorem resourceSeparatingMassBound_of_bridge (goodMass sepMass c : ℝ)
    (hgood1 : goodMass ≤ 1) (hc0 : 0 < c) (hsep : c ≤ sepMass) :
    ResourceSeparatingMassBound goodMass sepMass c := by
  refine ⟨hc0, ?_⟩
  calc c * goodMass ≤ c * 1 := mul_le_mul_of_nonneg_left hgood1 hc0.le
    _ = c := mul_one c
    _ ≤ sepMass := hsep

/-- **★★ PART 3 — concrete `ResourceSeparatingMassBound` for the resource circuit.**  Instantiates the
    §4 obligation with `goodMass` (the resource all-good mass, `≤ 1`), `sepMass := ∑_{sepGoodTuples} ∏ P`
    (the resource separating mass), and `c := (1/2)(1/8)^s − s·dev`.  Discharged by the PART 2 bridge
    (`sepMass ≥ c`) + `hdev` (`0 < c`) + `hgood1` (`goodMass ≤ 1`).  This CLOSES the named §4 gap for the
    resource circuit, MODULO the per-run L1 deviation `hdevL1` (the pmDist-marginal residual). -/
theorem resourceSeparatingMassBound_resource
    (S : EHWeldSetting) (w numWin ginv y_inv_inv s : ℕ)
    (hw : 0 < w) (hbits : numWin * w = S.bits) (hN2 : 2 * S.N ≤ 2 ^ S.bits)
    (hg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hnw : EHNoWrap S) (hs : 1 ≤ s) (hregime : S.m + 2 * s + 2 ≤ s * S.ℓ)
    (P : Fin (2 ^ (S.ℓ + S.m)) → ℝ) (dev goodMass : ℝ)
    (hP0 : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x ≤ 1)
    (hQ0 : ∀ x : Fin (2 ^ (S.ℓ + S.m)), 0 ≤ composedGoodMeasProb S w numWin ginv y_inv_inv (x : ℕ))
    (hQ1 : ∑ x : Fin (2 ^ (S.ℓ + S.m)), composedGoodMeasProb S w numWin ginv y_inv_inv (x : ℕ) ≤ 1)
    (hdevL1 : ∑ x : Fin (2 ^ (S.ℓ + S.m)),
        |P x - composedGoodMeasProb S w numWin ginv y_inv_inv (x : ℕ)| ≤ dev)
    (hdev : (s : ℝ) * dev < (1 / 2 : ℝ) * (1 / 8) ^ s) (hgood1 : goodMass ≤ 1) :
    ResourceSeparatingMassBound goodMass
        (∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i, P (J i))
        ((1 / 2 : ℝ) * (1 / 8) ^ s - (s : ℝ) * dev) :=
  resourceSeparatingMassBound_of_bridge goodMass _ _ hgood1 (by linarith)
    (resource_multiSeparating_success_ge S w numWin ginv y_inv_inv s hw hbits hN2 hg hyi hnw hs hregime
      P dev hP0 hP1 hQ0 hQ1 hdevL1)

/-- **★★★ RESOURCE-CIRCUIT MULTI-RUN SEPARATING END-TO-END (all-good conjunct UPGRADED to SEPARATING).**
    On the SAME `ehTwoBaseWindowedInPlaceReducedFoldAtMul` (whose T/Toffoli count is proven separately),
    under `EHNoWrap` + the register regime `hregime` + the padding side-condition `hdev` + the per-run
    Born facts + the L1 deviation `hdevL1`:
      (1) [SEPARATING success] the resource circuit's separating-tuple mass is at least the POSITIVE
          constant `(1/2)(1/8)^s − s·dev` (`resource_multiSeparating_success_ge`), which is `> 0`
          (`resource_multiSeparating_success_pos`);
      (2) [REAL recovery] on every s-separating good tuple, `ehMultiRecover … = S.d`
          (`ge2021_resourceCircuit_multiRun_recovery`, NOT `fun _ => d`);
      (3) [factors] `d = a+b` yields the RSA factors of `N = (2a+1)(2b+1)` (`ekera_recover_actual`).
    This REPLACES the ALL-GOOD conjunct of `ge2021_resourceCircuit_multiRun_end_to_end` with the
    SEPARATING success (the set on which `ehMultiRecover` fires) — closing the §4 gap MODULO the named
    per-run L1 deviation residual `hdevL1`.  Still `EHNoWrap` the sole analytic assumption. -/
theorem ge2021_resourceCircuit_multiRun_separating_end_to_end
    (S : EHWeldSetting) (w numWin ginv y_inv_inv s : ℕ)
    (hw : 0 < w) (hbits : numWin * w = S.bits) (hN2 : 2 * S.N ≤ 2 ^ S.bits)
    (hg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hnw : EHNoWrap S) (hs : 1 ≤ s) (hregime : S.m + 2 * s + 2 ≤ s * S.ℓ)
    (P : Fin (2 ^ (S.ℓ + S.m)) → ℝ) (dev : ℝ)
    (hP0 : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x ≤ 1)
    (hQ0 : ∀ x : Fin (2 ^ (S.ℓ + S.m)), 0 ≤ composedGoodMeasProb S w numWin ginv y_inv_inv (x : ℕ))
    (hQ1 : ∑ x : Fin (2 ^ (S.ℓ + S.m)), composedGoodMeasProb S w numWin ginv y_inv_inv (x : ℕ) ≤ 1)
    (hdevL1 : ∑ x : Fin (2 ^ (S.ℓ + S.m)),
        |P x - composedGoodMeasProb S w numWin ginv y_inv_inv (x : ℕ)| ≤ dev)
    (hdev : (s : ℝ) * dev < (1 / 2 : ℝ) * (1 / 8) ^ s)
    (a b : ℕ) (hab : b ≤ a) (hd : S.d = a + b) (hNfac : S.N = (2 * a + 1) * (2 * b + 1)) :
    ((1 / 2 : ℝ) * (1 / 8) ^ s - (s : ℝ) * dev ≤ ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i, P (J i))
      ∧ (0 < ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i, P (J i))
      ∧ (∀ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∀ K : Fin s → ℕ,
          (∀ i, EHGoodPair S.m S.ℓ S.d (J i : ℕ) (K i)) →
            ehMultiRecover S.m S.ℓ s (fun i => (J i : ℕ)) K = S.d)
      ∧ ((S.d + 1) + ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * a + 1
          ∧ (S.d + 1) - ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * b + 1) :=
  ⟨resource_multiSeparating_success_ge S w numWin ginv y_inv_inv s hw hbits hN2 hg hyi hnw hs hregime
      P dev hP0 hP1 hQ0 hQ1 hdevL1,
   resource_multiSeparating_success_pos S w numWin ginv y_inv_inv s hw hbits hN2 hg hyi hnw hs hregime
      P dev hP0 hP1 hQ0 hQ1 hdevL1 hdev,
   (fun J hJ K hK => ge2021_resourceCircuit_multiRun_recovery S s J hJ K hK),
   ekera_recover_actual hab hd hNfac⟩

/-! ## §4. `hdev` is SATISFIABLE at GE2021 padding (arithmetic sanity — not faked). -/

/-- **★ `hdev` is satisfiable — arithmetic witness (at a padding LARGER than the ≥1/16 minimum).**  IF the
    per-run L1 deviation is `dev ≤ 1e-6` then `s·dev = 2e-6 < 1/128 = (1/2)(1/8)^2` at `s = 2`, so `hdev`
    holds.  ⚠️ The premise `dev ≤ 1e-6` is NOT guaranteed by the minimal ≥1/16 padding, which only forces
    `dev ≤ 1/16` (see the PADDING FINDING in the header): reaching `dev ≤ 1e-6` needs a coset pad ≈ +8 bits
    of `cm` beyond the ≥1/16 minimum (a bigger circuit).  This lemma is the arithmetic half only — it shows
    the side-condition IS satisfiable at that larger padding, WITHOUT fabricating the circuit's `pmDist`. -/
theorem hdev_margin_example (dev : ℝ) (_hdev0 : 0 ≤ dev) (hsmall : dev ≤ 1 / 1000000) :
    (2 : ℝ) * dev < (1 / 2 : ℝ) * (1 / 8) ^ 2 := by
  have : (1 / 2 : ℝ) * (1 / 8) ^ 2 = 1 / 128 := by norm_num
  rw [this]; nlinarith [hsmall]

/-! ## §5. RESOLVED — does GE2021's ACTUAL padding satisfy `hdev`?  (The user's decisive question.)

  ★ TWO DEVIATIONS, NOT ONE (the crux the naive check misses).  The paper's reported approximation error
  `WindowedCostModel.totalDeviation = 41/536870912 ≈ 7.64e-8` (`totalDeviation_eq_const`) is the LINEAR
  wrap deviation `LookupAdditionCount · n/(1024·2^gpad)` (`∝ 1/2^gpad`, `2^gpad = n²·n_e·1024`,
  WindowedCostModel.lean:171).  It is NOT the quantity `hdev` needs: the resource circuit's success rides
  the L2 `ehTwoBaseWindowedInPlaceReducedFoldAtMul_pmDist_le` bound `≈ (nY+nX)·√(4·mulNumWin/2^cm)`
  (`∝ √(1/2^cm)`) — categorically LOOSER.  So the `7.64e-8` figure does NOT settle `hdev`.

  ⚠️ TWO DIFFERENT ERROR COMPONENTS (do not conflate — this is the load-bearing subtlety).  `hdev`'s `dev`
  is the per-run L1 deviation of the COSET-BAND FOLD (what `ehTwoBaseWindowedInPlaceReducedFoldAtMul_pmDist_le`
  bounds — the √ form).  `totalDeviation = 7.64e-8` is the accumulated per-add WRAP deviation — a DIFFERENT
  (linear) component.  They MAY coincide (if the fold error is just the accumulated per-add wrap error, the
  √-`pmDist` is merely a loose Cauchy–Schwarz overestimate of the same linear quantity) or differ; the repo
  PROVES only the √ upper bound on the coset-band L1, and does NOT prove the coset-band L1 equals the linear
  `totalDeviation`.  So `7.64e-8` does NOT, by itself, discharge `hdev`.

  ★ THE RESOLUTION (all three facts PROVEN below):
   1. `hdev_holds_at_true_deviation` — a deviation of magnitude `7.64e-8` WOULD clear `hdev` with a `~5·10⁴`
      margin (`2·7.64e-8 ≪ 1/128`).  So IF the fold's true per-run coset-band L1 dev matches the paper's
      reported linear fidelity (`totalDeviation`, strongly suggested — that IS the paper's stated error) and
      not the loose √ bound, then `hdev` holds and the separating success is same-object at GE2021's `cm`.
      This is an arithmetic sufficiency fact, NOT a proof that the coset-band L1 IS `7.64e-8`.
   2. `hdev_of_sqrt_dev` + `hdev_rsa2048_sqrt_clears_cm45` / `hdev_rsa2048_sqrt_fails_cm44` — the REPO's
      PROVEN (√) coset-band bound discharges `hdev` only when `2^cm > A²·B·(s/target)²`; at RSA-2048 EH scale
      (`A = 2(nY+nX) ≈ 1214`, `B = 8·mulNumWin ≈ 240`, `s = 2`, `target = 1/128`) that is `cm ≥ 45`.
   3. `ge2021_gpad_below_sqrt_threshold` — GE2021's ACTUAL pad `2^gpad = n²·n_e·1024 = 13009455939584 ≈
      2^43.57` (RSA-2048, `n = 2048`, `n_e = 3029`) is BELOW that √-threshold `≈ 2^44.4` — by only `~0.8` bit.

  ★ VERDICT (corrects the prior round's pessimistic "+8 bits / bigger circuit", which was vs the MINIMAL
  ≥1/16 padding).  At GE2021's ACTUAL `cm = gpad ≈ 43.6`, same-object is PLAUSIBLE/LIKELY but NOT PROVEN:
  the paper's reported fidelity `7.64e-8` ≪ `hdev`'s need (item 1) strongly suggests `hdev` holds, but the
  repo proves only the √ coset-band bound, which is `~0.8` bit short at that `cm` (items 2–3).  A KERNEL
  proof needs EITHER a TIGHTER, LINEAR coset-band `pmDist` bound (proving the coset-band L1 matches the
  paper's linear `1/2^cm` fidelity — the genuine open sub-lemma, ~1 bit from the √ boundary) OR `~+1` bit of
  coset pad.  So the honest status is: same-object at GE2021's `cm` is reduced to ONE clean open sub-lemma
  (√→linear coset-band bound, ~1 bit) — NOT the "+8 bits, bigger circuit" the minimal-padding reading
  suggested, and NOT settled by the `totalDeviation` figure (a different, linear error component). -/

/-- **★★ ABSTRACT THRESHOLD — when the √-`pmDist` deviation discharges `hdev`.**  If `dev ≤ A·√(B/2^cm)`
    (the shape of `ehTwoBaseWindowedInPlaceReducedFoldAtMul_pmDist_le` after `dev ≤ 2·pmDist`), then
    `s·dev < target` follows from the concrete RATIONAL inequality `B/2^cm < (target/(s·A))²` — reducing
    the √-`hdev` question to a `norm_num`-checkable bound on `cm`. -/
theorem hdev_of_sqrt_dev (s : ℕ) (hs : 0 < s) (dev A B target : ℝ) (cm : ℕ)
    (hA : 0 < A) (hB : 0 ≤ B) (htarget : 0 < target)
    (hdevb : dev ≤ A * Real.sqrt (B / 2 ^ cm))
    (hrat : B / (2 : ℝ) ^ cm < (target / ((s : ℝ) * A)) ^ 2) :
    (s : ℝ) * dev < target := by
  have hsA : 0 < (s : ℝ) * A := by positivity
  have hBcm : 0 ≤ B / (2 : ℝ) ^ cm := by positivity
  have hsqrt : Real.sqrt (B / 2 ^ cm) < target / ((s : ℝ) * A) := by
    have h := Real.sqrt_lt_sqrt hBcm hrat
    rwa [Real.sqrt_sq (div_pos htarget hsA).le] at h
  have hX : A * Real.sqrt (B / 2 ^ cm) < target / (s : ℝ) := by
    calc A * Real.sqrt (B / 2 ^ cm) < A * (target / ((s : ℝ) * A)) :=
          mul_lt_mul_of_pos_left hsqrt hA
      _ = target / (s : ℝ) := by field_simp
  calc (s : ℝ) * dev ≤ (s : ℝ) * (A * Real.sqrt (B / 2 ^ cm)) :=
        mul_le_mul_of_nonneg_left hdevb (by positivity)
    _ < (s : ℝ) * (target / (s : ℝ)) := mul_lt_mul_of_pos_left hX (by exact_mod_cast hs)
    _ = target := by field_simp

/-- **★ At RSA-2048 EH scale, the √ bound CLEARS `hdev` once `cm ≥ 45`** (`A = 1214`, `B = 240`, `s = 2`,
    `target = 1/128`).  Concrete instance of `hdev_of_sqrt_dev` at `cm = 45`. -/
theorem hdev_rsa2048_sqrt_clears_cm45 (dev : ℝ) (hdevb : dev ≤ 1214 * Real.sqrt (240 / 2 ^ 45)) :
    (2 : ℝ) * dev < (1 / 2 : ℝ) * (1 / 8) ^ 2 :=
  hdev_of_sqrt_dev 2 (by norm_num) dev 1214 240 ((1 / 2 : ℝ) * (1 / 8) ^ 2) 45
    (by norm_num) (by norm_num) (by norm_num) hdevb (by norm_num)

/-- **★ …but the √ bound does NOT clear at `cm = 44`** — the `hdev_of_sqrt_dev` rational inequality FAILS
    (the √ bound is too big).  So the √-`pmDist` threshold is exactly `cm ≥ 45` at these params. -/
theorem hdev_rsa2048_sqrt_fails_cm44 :
    ¬ (240 / (2 : ℝ) ^ 44 < ((1 / 2 * (1 / 8) ^ 2) / ((2 : ℝ) * 1214)) ^ 2) := by norm_num

/-- **★★ A `7.64e-8`-magnitude deviation WOULD clear `hdev` with a `~5·10⁴` margin.**  `WindowedCostModel`'s
    proven `totalDeviation = 41/536870912 ≈ 7.64e-8` (`totalDeviation_eq_const`, the accumulated per-add WRAP
    deviation) satisfies `2·dev < 1/128`.  So IF the coset-band fold's true per-run L1 dev matches this linear
    figure (the paper's reported fidelity — plausible but NOT proven in-repo; the repo proves only the LOOSER
    √-`pmDist` coset-band bound, §5 header), then `hdev` (`s = 2`) holds and the separating success is
    same-object at GE2021's `cm`.  This is arithmetic sufficiency, NOT a proof that the coset-band L1 IS
    `7.64e-8` (that is the open √→linear tightening). -/
theorem hdev_holds_at_true_deviation : (2 : ℝ) * (41 / 536870912) < (1 / 2 : ℝ) * (1 / 8) ^ 2 := by
  norm_num

/-- **★★ GE2021's ACTUAL coset pad is BELOW the √-`pmDist` threshold — by `~0.8` bit.**  GE2021 sets
    `2^gpad = n²·n_e·1024` (`WindowedCostModel.perAddDeviation`); at RSA-2048 (`n = 2048`, `n_e = 3029`)
    that is `13009455939584 ≈ 2^43.57`, whereas the √-`pmDist` threshold for `hdev` (§5 item 2) is
    `A²·B·s²·target⁻²·… = 1214²·240·256² ≈ 2^44.4`.  So GE2021's real pad does NOT clear the LOOSE √ bound
    (missing by `< 1` bit) — even though a `7.64e-8`-magnitude deviation would (`hdev_holds_at_true_deviation`).
    This is the precise same-object status: PLAUSIBLE (paper fidelity ≪ need) but provable only modulo the
    ~1-bit-loose √-vs-linear coset-band bound (the open sub-lemma), NOT settled by `totalDeviation` alone. -/
theorem ge2021_gpad_below_sqrt_threshold :
    (2048 : ℚ) ^ 2 * 3029 * 1024 < 1214 ^ 2 * 240 * 256 ^ 2 := by norm_num

/-! ## §6. The TIGHT bound RESOLVES same-object at GE2021's cm (modulo `FoldTightAgreeOff`).

  `EHFoldTightPmDist.pmDist_tight_of_union_agree_off` (PROVEN, kernel-clean) gives the gidney2019-ONCE
  fold bound `pmDist ≤ 2√((nY+nX)·coset_ε)` — a factor `√(nY+nX) ≈ 25` tighter than the coherent-triangle
  `(nY+nX)·2√(coset_ε)` — MODULO the concrete `FoldTightAgreeOff` obligation (the fold agrees with the ideal
  off the INPUT-indexed ideal-wrap set + per-pass masses; the milestone the repo avoided, see that file's
  STEP-0 verdict).  Under it, `dev ≤ 2·pmDist ≤ 4√(B'/2^cm)` with `B' = 2(nY+nX)·mulNumWin = 36420` and
  `A' = 4` at RSA-2048 scale — so `A'²·B' = 582720 = (loose `A²·B` = 1214²·240) / (nY+nX)`, dropping the
  `hdev` threshold by `lg(nY+nX) ≈ 9.25` bits from `cm ≥ 45` to `cm ≥ 36`.  GE2021's actual `cm ≈ 43.6`
  clears `cm ≥ 36` with `~7.6` bits of margin ⇒ SAME-OBJECT at GE2021's parameters, modulo `FoldTightAgreeOff`. -/

/-- **★★ TIGHT threshold — `cm ≥ 36` clears `hdev`** (9 bits below the loose `cm ≥ 45`).  Under the tight
    fold bound (`dev ≤ 4·√(36420/2^cm)`, `36420 = 2(nY+nX)·mulNumWin`), `hdev` (`s = 2`) holds once
    `cm ≥ 36`.  Concrete instance of `hdev_of_sqrt_dev` (`A = 4`, `B = 36420`).  ⚠️ This uses the OPTIMISTIC
    `mulNumWin = 30`; the true `mulNumWin = ⌈bits/wMmax⌉ ≈ 410` gives `cm ≥ 39` — see the mulNumWin-ROBUST
    `hdev_tight_ge2021_clears_param`, under which GE2021's `cm ≈ 43.6` clears for any `mulNumWin ≤ 4096`. -/
theorem hdev_tight_clears_cm36 (dev : ℝ) (hdevb : dev ≤ 4 * Real.sqrt (36420 / 2 ^ 36)) :
    (2 : ℝ) * dev < (1 / 2 : ℝ) * (1 / 8) ^ 2 :=
  hdev_of_sqrt_dev 2 (by norm_num) dev 4 36420 ((1 / 2 : ℝ) * (1 / 8) ^ 2) 36
    (by norm_num) (by norm_num) (by norm_num) hdevb (by norm_num)

/-- **★ …and `cm = 35` does not** — the tight threshold is exactly `cm ≥ 36`. -/
theorem hdev_tight_fails_cm35 :
    ¬ ((36420 : ℝ) / 2 ^ 35 < (((1 / 2) * (1 / 8) ^ 2) / ((2 : ℝ) * 4)) ^ 2) := by norm_num

/-- **★★★ GE2021's ACTUAL `cm` CLEARS `hdev` via the TIGHT bound — SAME-OBJECT.**  At GE2021's `cm ≥ 43`
    (`2^gpad = n²·n_e·1024 ≈ 2^43.57`), the tight fold bound gives `2·dev < 1/128` with `~7` bits of margin.
    So under the tight bound (`EHFoldTightPmDist`, modulo the `FoldTightAgreeOff` obligation) `hdev` HOLDS at
    GE2021's real parameters — the resource circuit's separating success is SAME-OBJECT at GE2021's `cm`, NOT
    a bigger circuit.  This is the round-6 result: the tight bound drops the threshold below GE2021's actual
    pad, so the prior "√ bound is ~1 bit short at GE2021's cm" is SUPERSEDED (that was the LOOSE bound). -/
theorem hdev_tight_ge2021_clears (dev : ℝ) (hdevb : dev ≤ 4 * Real.sqrt (36420 / 2 ^ 43)) :
    (2 : ℝ) * dev < (1 / 2 : ℝ) * (1 / 8) ^ 2 :=
  hdev_of_sqrt_dev 2 (by norm_num) dev 4 36420 ((1 / 2 : ℝ) * (1 / 8) ^ 2) 43
    (by norm_num) (by norm_num) (by norm_num) hdevb (by norm_num)

/-- **★★★ GE2021's ACTUAL `cm` clears `hdev` for ANY `mulNumWin M ≤ 4096` (mulNumWin-ROBUST).**  The
    `mulNumWin = 30` used in `hdev_tight_clears_cm36` is optimistic — the true `mulNumWin = ⌈bits/wMmax⌉` is
    `≈ ⌈2048/5⌉ ≈ 410` for RSA-2048.  This robust version uses `B' = 2(nY+nX)·M = 1214·M` PARAMETRIC in
    `M`: at GE2021's `cm = 43`, the tight bound `dev ≤ 4√(1214·M/2^43)` clears `hdev` for EVERY `M ≤ 4096`
    (comfortably covering the realistic `≈ 410`; the true cutoff is `M < 2^23/1214 ≈ 6909`).  So the
    same-object-at-GE2021's-cm conclusion is INDEPENDENT of the exact `mulNumWin` — the `(nY+nX)`-factor
    tightening (`tight_vs_loose_threshold_factor`) is what carries it, not the specific `M`.  (At the
    realistic `M ≈ 410` the tight threshold is `cm ≥ 39`, still `~4.6` bits below GE2021's `cm ≈ 43.6`.) -/
theorem hdev_tight_ge2021_clears_param (M : ℕ) (hM : M ≤ 4096) (dev : ℝ)
    (hdevb : dev ≤ 4 * Real.sqrt ((2 * 607 * (M : ℝ)) / 2 ^ 43)) :
    (2 : ℝ) * dev < (1 / 2 : ℝ) * (1 / 8) ^ 2 := by
  refine hdev_of_sqrt_dev 2 (by norm_num) dev 4 (2 * 607 * (M : ℝ)) ((1 / 2 : ℝ) * (1 / 8) ^ 2) 43
    (by norm_num) (by positivity) (by norm_num) hdevb ?_
  have hMr : (M : ℝ) ≤ 4096 := by exact_mod_cast hM
  have h1 : (2 * 607 * (M : ℝ)) ≤ 2 * 607 * 4096 := by nlinarith
  calc (2 * 607 * (M : ℝ)) / 2 ^ 43 ≤ (2 * 607 * 4096) / 2 ^ 43 := by
        apply div_le_div_of_nonneg_right h1; norm_num
    _ < (((1 / 2 : ℝ) * (1 / 8) ^ 2) / ((2 : ℝ) * 4)) ^ 2 := by norm_num

/-- **★ The tight bound's threshold constant `A'²·B'` is `(nY+nX)`× smaller than the loose one** — the exact
    `lg(nY+nX) ≈ 9.25`-bit improvement (`1214²·240 = 607 · (4²·36420)`, `nY+nX = 607`). -/
theorem tight_vs_loose_threshold_factor : (1214 : ℚ) ^ 2 * 240 = 607 * (4 ^ 2 * 36420) := by norm_num

/-! ## §7. CONCRETE-`P` LAYOUT WELD — the path is CORE-DIM ASSEMBLY (an earlier "scratch pmDist milestone" was a MIS-DIAGNOSIS).

  ⚠️ CORRECTION (a prior round claimed a "per-outcome pmDist lift through scratch" milestone — that was WRONG,
  refuted by the actual code).  There is NO scratch-level per-outcome pmDist, and none is needed:

  • POST-QFT CORE pmDist EXISTS.  `EHMulSuccess.adapter_post_qft_pmDist_leAtMul` (:129) proves
    `pmDist(φ_core-real, ψ_core-ideal) ≤ (nY+nX)·√(4·(Σ‖c‖²·2·mulNumWin/2^cm))` at the CORE dim (no scratch),
    where BOTH states are the FULL post-fold pipeline `liftedTwoRegQFT · flatControlBitReverse · colReindex ·
    permState · (·)` applied to the real fold output resp. `twoBaseFoldIdealTargetStateAtMul`.  Proof =
    `pmDist_matrix_unitary_invariant` (QFT) + `pmDist_colReindex_invariant` + `pmDist_permState_invariant` on
    the pre-QFT fold `pmDist` — the adapter/QFT/permState are ISOMETRIES, so the deviation SURVIVES them.
  • SCRATCH strips at the PROBABILITY level, NOT via a pmDist lift.  The clean `2·(cm+rest)` scratch is
    `basis0` at the control measurement; the from-|0…0⟩ capstone (`EHMulFromZeroCapstone`:684-731) factors the
    lifted pipeline stage-by-stage (`uc_eval_control_register_circuit_kron_vec` + `permState_cosetBandSwap_kron_basis0`
    + `colReindex_kron_left`) and finishes with `prob_partial_meas_kron_basis0` — giving, per outcome,
    `prob_partial_meas(basis x, FULL from-|0…0⟩ state) = prob_partial_meas(basis x, CORE state)`.  It inherits
    the CORE bound by `le_of_le_of_eq hcap (Finset.sum_congr …)`.  So `P(x)` (full) `= P_core(x)` literally.
  • `composedGoodMeasProb` = the IDEAL good-marginal.  `adapter_ideal_qft_marginal_group_fibreAtMul` (:458) gives
    the good-marginal of `ψ_core-ideal` = the `fiberCtrl` group-fibre sum; under the canonical schedule
    (`prefixW_widthsOf`: LX=ℓ+m, LY=ℓ; `eBaseDefaultVMul = bits`; `c = ehInput`) this is `groupFibreSum`, and
    `ehComposedCircuit_control_marginal_eq_groupFibreSum` / `composedGoodMeasProb_eq` identify it with
    `composedGoodMeasProb`.

  ★ THE ACTUAL REMAINING WORK (core-dim assembly, NO scratch pmDist).  hdevL1 = the WEIGHTED bridge
  (`prob_success_weighted_diff_le_two_dist` marginalizing `eBaseDefaultVMul` + `sum_abs_le_two_of_weighted`)
  on the CORE `pmDist` (:129), giving `∑_x |P_core − Q_core| ≤ 4·pmDist`; then `P(x)=P_core(x)`
  (`prob_partial_meas_kron_basis0`) and `Q_core(x)=composedGoodMeasProb(x)` (the ideal-marginal chain).

  ★ STEP 1 (lemma B) is DONE.  The ideal-marginal identity `Q_core(x) = composedGoodMeasProb(x)` — the piece an
  earlier round wrongly feared as a "cast blocker" — is PROVEN kernel-clean as
  `EHFoldIdealComposedWeld.foldIdeal_post_qft_marginal_eq_composedGoodMeasProb`: the good-control marginal of
  the FULL wrapped ideal state (`liftedTwoRegQFT · flatControlBitReverse · colReindex · permState ·
  twoBaseFoldIdealTargetStateAtMul`) = `composedGoodMeasProb`, assembled from LINK-1
  (`adapter_ideal_qft_marginal_group_fibreAtMul`) ∘ LINK-2 (`groupFibre_width_bridge`, the dependent-`Fin`
  schedule reconciliation — the cast DOES close, deterministic) ∘ LINK-3 (`composedGoodMeasProb_eq_groupFibreSum`).
  So the ideal (Q) side of `hdevL1` is fully built.

  ★ REMAINING (STEP 2 + STEP 3, the honest frontier).  (2) the REAL-side identity: the from-|0…0⟩ circuit's
  good-control marginal = the core-state marginal, by the SAME probability-level scratch strip the from-zero
  capstone uses (`prob_partial_meas_kron_basis0` + the 5-stage `kron`-factoring, `EHMulFromZeroCapstone`:684-731);
  (3) `P` := the real good-control Born prob, then `hwt` via `prob_success_weighted_diff_le_two_dist` on the CORE
  `pmDist` (`adapter_post_qft_pmDist_leAtMul`) + `sum_abs_le_two_of_weighted`, with a good-supported joint weight
  (the crux being that the NON-good control terms vanish so the socket's `Fin (2^(ℓ+m))`-indexed sum matches the
  pair-indexed weighted lemma).  These give `hdevL1` with `dev = 4·pmDist` at the LOOSE cm (~45–49, a `~+1..3`
  pad-qubit delta over GE2021's `cm ≈ 43.6`).  The tighter-bound (`FoldTightAgreeOff`) is a SEPARATE optional
  milestone (shaves those pad qubits) — gidney2019 Thm 2.13 does NOT dissolve it (its subadditivity needs a
  fixed encoding frame = exactly `FoldTightAgreeOff`), out of scope here.

  STATUS: STEP 1 (lemma B) LANDED (`EHFoldIdealComposedWeld`, 2 `#verify_clean`); the round-7 "per-outcome
  scratch pmDist lift" milestone was a MIS-DIAGNOSIS (scratch strips at the probability level; a core-dim
  post-QFT `pmDist` exists — `adapter_post_qft_pmDist_leAtMul`) and is RETRACTED.  `P` in the capstone below is
  still abstract and `hdevL1` still a hypothesis — STEP 2 + STEP 3 (core-dim bookkeeping + the good-supported
  weight) are the mechanical remainder, NOT a milestone. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass.multiRun_sum_abs_prod_dev_le
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass.multiRun_prod_dev_le
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass.multiRun_prod_lower_of_dev
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass.sum_abs_le_two_of_weighted
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass.resource_multiSeparating_success_ge
#verify_clean
  FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass.resource_multiSeparating_success_ge_of_weighted
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass.resource_multiSeparating_success_pos
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass.resourceSeparatingMassBound_of_bridge
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass.resourceSeparatingMassBound_resource
#verify_clean
  FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass.ge2021_resourceCircuit_multiRun_separating_end_to_end
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass.hdev_margin_example
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass.hdev_of_sqrt_dev
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass.hdev_rsa2048_sqrt_clears_cm45
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass.hdev_rsa2048_sqrt_fails_cm44
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass.hdev_holds_at_true_deviation
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass.ge2021_gpad_below_sqrt_threshold
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass.hdev_tight_clears_cm36
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass.hdev_tight_fails_cm35
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass.hdev_tight_ge2021_clears
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass.hdev_tight_ge2021_clears_param
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass.tight_vs_loose_threshold_factor

end FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass
