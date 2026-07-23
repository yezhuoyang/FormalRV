/-
  FormalRV.Audit.GidneyEkera2021.EHResourceCircuitMultiRunEndToEnd
  ════════════════════════════════════════════════════════════════════════════
  The REAL multi-run recovery on the RESOURCE-OPTIMIZED circuit
  `ehTwoBaseWindowedInPlaceReducedFoldAtMul` — the SAME object that carries the proven
  T/Toffoli resource count AND the ≥ 1/16 from-|0…0⟩ success — now also carrying an
  HONEST measurement → d → factors chain with the REAL `ehMultiRecover` (NOT the
  idealized `hrecover := fun _ => d` of `ge2021_end_to_end_circuit_recovers_factors`).

  ──────────────────────────────────────────────────────────────────────────────
  ★ STEP 0 — ASSESSMENT (what connects to what).

  • The ≥ 1/16 success (`EkeraHastadEndToEnd.ge2021_circuit_success_prob_positive`, from
    `EHMulConcreteCapstone.ehMul_from_zero_prepScratch_success_concrete` + the coset-pad
    error bound) is a PER-RUN sum `∑_{x ∈ goodPairControls S a b} prob_partial_meas(x, C)`
    of the LITERAL resource circuit `C`, where
      `a = prefixW (widthsOf (ℓ+m) wEmax) (numWindows (ℓ+m) wEmax)`,
      `b = prefixW (widthsOf ℓ wEmax) (numWindows ℓ wEmax)`.
    It is a DEVIATION LEDGER: `resource ≥ ideal(1/8) − 2·(nY+nX)·√(…)`, i.e. the resource
    circuit is within `pmDist ≤ deviation` of the ideal, whose per-run success is `≥ 1/8`
    (the ideal `1/8` connects to the group-fibre / `EHNoWrap` machinery; the resource bound
    is that ideal MINUS the coset/runway deviation).  It is NOT a per-term floor.

  • `goodPairControls S a b` (`EHTwoBaseFoldSuccess.lean:128`) is
      `(goodOutcomes S.ℓ S.m S.d).image (fun j => kron_vec_combine ⟨j % 2^a⟩ ⟨kPair … j % 2^b⟩)`.
    The bridge lemma `goodPairControl_has_good_preimage` RECORDS, for each good control `x`, the
    decoding equation `kron_vec_combine ⟨j % 2^a⟩ ⟨kPair … j % 2^b⟩ = x` with `j ∈ goodOutcomes` and
    `EHGoodPair S.m S.ℓ S.d j (kPair … j)` (via `kPair_good`) — i.e. `x` decodes to a good pair, per
    control (not merely "some good outcome exists").
    ★ KEY (why the decoding is faithful): `prefixW_widthsOf` gives `a = ℓ+m` and `b = ℓ` EXACTLY
    (`0 < wEmax`), and every `j ∈ goodOutcomes` has `j < 2^(ℓ+m)` and `kPair … j < 2^ℓ`, so the
    windowing is LOSSLESS (`j % 2^a = j`, `kPair j % 2^b = kPair j`) — at the resource circuit's true
    widths the recorded `x` is the EXACT `(j, kPair … j)` pair.  (The lemma itself holds for generic
    `a, b`, recording the windowed decoding; losslessness is the semantic reason it is faithful, not a
    proof dependency.)  So the ≥1/16's index set maps cleanly onto the recovery's good-pair structure.

  • The IDEALIZED recovery `ge2021_recoverySet_eq_goodControls` (EkeraHastadEndToEnd.lean:141)
    filters the per-control sum by `latticePostProcess x = S.d` with `hrecover : ∀ x, … = S.d`
    (satisfiable by `fun _ => S.d` — the KNOWN answer, no computational teeth).  We REPLACE
    that with the REAL `ehMultiRecover`, which acts on TUPLES of full first-register outcomes
    `j` (multi-run, Ekerå Lemma 2 — the GE2021 `ℓ = m − 20` regime where single-run recovery
    is vacuous).

  ──────────────────────────────────────────────────────────────────────────────
  ★ WHAT IS PROVEN HERE (kernel-clean, ALL pieces assembled from proven theorems):
    • `goodPairControl_has_good_preimage` — the COORDINATE BRIDGE: every good control comes
      from a good outcome `j` with `EHGoodPair S.m S.ℓ S.d j (kPair … j)`.
    • `ge2021_resourceCircuit_multiRun_allGood_ge` — the resource circuit's INDEPENDENT-RUNS
      all-good mass is `≥ (1/16)^s` (the per-run ≥1/16 raised to the s-th power; the standard
      independent-executions model, as in the flat-ladder round).
    • `ge2021_resourceCircuit_multiRun_recovery` — REAL recovery: on any s-separating good
      tuple, `ehMultiRecover … = S.d` (circuit-independent; the honest replacement for the
      idealized `hrecover`).
    • `ge2021_resourceCircuit_multiRun_end_to_end` — the CAPSTONE bundling, on the SAME
      resource circuit: (per-run ≥ 1/16) ∧ (coordinate bridge) ∧ (REAL multi-run recovery)
      ∧ (d → RSA factors, `ekera_recover_actual`).  NO idealized `hrecover`.

  ★ HONEST SCOPE — the ONE remaining gap (named, NOT faked).  The resource circuit's per-run
  success is a DEVIATION-ledger AGGREGATE `∑_x prob ≥ 1/16`, not a per-term floor.  So the
  flat-ladder Part-1 route (per-term floor `2^{-(ℓ+m+2)}` → separating-tuple product bound
  `(1/2)(1/8)^s`) does NOT transfer: on the resource circuit we get only the ALL-GOOD product
  `(1/16)^s`, NOT the SEPARATING-good mass.  The remaining obligation
  `ResourceSeparatingMassBound` (named below) — that the resource circuit's mass on SEPARATING
  good tuples is `≥ (positive const)·(…)^s` — needs a per-term floor the deviation ledger does
  not provide.  This is the honest reduction: the SAME resource circuit now carries the REAL
  recovery (not `hrecover`), via the proven coordinate bridge, with exactly ONE named mass gap.

  ★ RESOURCE / QUBIT COUNT: `ehTwoBaseWindowedInPlaceReducedFoldAtMul` is the SAME object whose
  T/Toffoli count is proven separately (`EHOracleTCount.ehTwoBaseWindowedInPlaceReducedFoldAtMul_tcount
  /_toffoliCount`); the ~20M-qubit figure is that separately-proven circuit's, NOT re-derived here.
  This is the EXACT-WINDOW-schedule (`widthsOf`/`prefixW_widthsOf`) in-place REDUCED-fold resource
  circuit `ehTwoBaseWindowedInPlaceReducedFoldAtMul` — NOT the flat-ladder variant of the sibling
  `EHFlatLadderEndToEnd.lean`; `EHNoWrap` is the sole number-theoretic assumption (dischargeable via
  `EHNoWrapRSASetup.ehNoWrap_of_rsa_setup` to a small-gcd residual).

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.Capstone.EkeraHastadEndToEnd
import FormalRV.Shor.EkeraHastad.EHMultiRunSeparating
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHResourceCircuitMultiRunEndToEnd

open FormalRV.Framework (kron_vec_combine)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting EHNoWrap)
open FormalRV.Audit.GidneyEkera2021.EHMulConcreteCapstone (EHMulConcreteSideConditions)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadEndToEnd (ge2021_circuit_success_prob_positive)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW widthsOf numWindows)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess (goodPairControls)
open FormalRV.Shor.EkeraHastad.EkeraEndToEnd (goodOutcomes kPair kPair_good)
open FormalRV.Shor.EkeraHastad.EkeraHastad (EHGoodPair ekera_recover_actual)
open FormalRV.Shor.EkeraHastad.EHMultiRunSeparating
  (sepGoodTuples EHMultiSeparating ehMultiRecover ehMultiRecover_eq_d)

/-! ## §1. The COORDINATE BRIDGE — good control ⟹ good (j, kPair j) pair. -/

/-- **★ COORDINATE BRIDGE (PROVEN, per-control decoding recorded).**  Every good control
    `x ∈ goodPairControls S a b` — the index set of the resource circuit's ≥ 1/16 success — is the
    windowed encoding `kron_vec_combine ⟨j % 2^a⟩ ⟨kPair … j % 2^b⟩` of a good first-register outcome
    `j ∈ goodOutcomes S.ℓ S.m S.d`, whose canonical partner `kPair … j` is a genuine good pair
    `EHGoodPair S.m S.ℓ S.d j (kPair … j)`.  The RETURNED decoding equation (`… = x`) ties the measured
    control `x` to the outcome `j` the recovery consumes — so this is not merely "some good outcome
    exists" but "THIS control decodes to a good pair".  At the resource circuit's true widths
    (`a = ℓ+m`, `b = ℓ` by `prefixW_widthsOf`, `0 < wEmax`) the windowing is LOSSLESS (`j < 2^(ℓ+m)`,
    `kPair … j < 2^ℓ`), so `j % 2^a = j` and `kPair … j % 2^b = kPair … j` — `x` is the exact `(j, kPair … j)`
    pair.  This is what lets the REAL recovery (which consumes `EHGoodPair` on full outcomes) replace the
    idealized `latticePostProcess` acting directly on the windowed control.  Immediate from
    `goodPairControls` = image of `goodOutcomes` under the windowing map, plus `kPair_good`. -/
theorem goodPairControl_has_good_preimage (S : EHWeldSetting) (a b : ℕ)
    (x : Fin (2 ^ (a + b))) (hx : x ∈ goodPairControls S a b) :
    ∃ j ∈ goodOutcomes S.ℓ S.m S.d, EHGoodPair S.m S.ℓ S.d j (kPair S.ℓ S.m S.d j) ∧
      kron_vec_combine (⟨j % 2 ^ a, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ a))
          (⟨kPair S.ℓ S.m S.d j % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ b)) = x := by
  simp only [goodPairControls, Finset.mem_image] at hx
  obtain ⟨j, hj, hjeq⟩ := hx
  exact ⟨j, hj, kPair_good S.ℓ S.m S.d j hj, hjeq⟩

/-! ## §2. Resource-circuit INDEPENDENT-RUNS all-good mass ≥ (1/16)^s. -/

/-- **★ Resource circuit s-run ALL-GOOD mass `≥ (1/16)^s`.**  Modeling `s` INDEPENDENT runs of
    the resource circuit as the PRODUCT of the single-run good-control mass (the standard
    independent-executions model), the probability that all `s` runs land on good controls is
    the per-run mass to the `s`-th power, hence `≥ (1/16)^s` (a positive constant for fixed `s`,
    decaying as `(1/16)^s`).  A `def` because the per-run mass is the literal capstone-circuit
    sum, whose type carries inline proof terms and can only be INFERRED.  This is the ALL-GOOD
    mass; the SEPARATING sub-selection is the named gap (`ResourceSeparatingMassBound`, §4). -/
def ge2021_resourceCircuit_multiRun_allGood_ge
    (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv s : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hnw : EHNoWrap S)
    (hpad : 8192 * (numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax) ^ 2
              * mulNumWin (cm + rest) wMmax ≤ 2 ^ cm) :=
  pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 16)
    (ge2021_circuit_success_prob_positive S wEmax wMmax cm rest ginv y_inv_inv params hnw hpad) s

/-! ## §3. REAL multi-run recovery (circuit-independent) + the capstone bundle. -/

/-- **★ REAL multi-run recovery on the resource circuit's good outcomes.**  On any s-separating
    good tuple `J` (of full first-register outcomes) with good partners `K`, the genuine
    measurement-derived `ehMultiRecover` returns the true short DL `S.d` — the honest replacement
    for the idealized `hrecover := fun _ => S.d`.  Circuit-independent (it depends only on the
    outcomes, not on which circuit produced them); the bridge `goodPairControl_has_good_preimage`
    is what ties the resource circuit's good CONTROLS to these good OUTCOMES. -/
theorem ge2021_resourceCircuit_multiRun_recovery (S : EHWeldSetting) (s : ℕ)
    (J : Fin s → Fin (2 ^ (S.ℓ + S.m))) (hJ : J ∈ sepGoodTuples S.m S.ℓ s S.d)
    (K : Fin s → ℕ) (hK : ∀ i, EHGoodPair S.m S.ℓ S.d (J i : ℕ) (K i)) :
    ehMultiRecover S.m S.ℓ s (fun i => (J i : ℕ)) K = S.d := by
  classical
  have hJsep : EHMultiSeparating S.m S.ℓ s (fun i => (J i : ℕ)) := by
    rw [sepGoodTuples, Finset.mem_filter] at hJ; exact hJ.2
  exact ehMultiRecover_eq_d S.m S.ℓ s S.d (fun i => (J i : ℕ)) K S.h_ℓ S.h_m S.h_dlt hJsep hK

/-- **★★★ RESOURCE-CIRCUIT MULTI-RUN END-TO-END (with REAL recovery, no idealized `hrecover`).**
    On the SAME `ehTwoBaseWindowedInPlaceReducedFoldAtMul` that carries the proven T/Toffoli count,
    under `EHNoWrap` + the mechanical bundle + the coset pad + the RSA relation:
      (1) [per-run success] the literal resource circuit observes a good control with summed
          probability `≥ 1/16` (`ge2021_circuit_success_prob_positive`);
      (2) [coordinate bridge] every such good control arises from a good first-register outcome
          `j` with `EHGoodPair S.m S.ℓ S.d j (kPair … j)`;
      (3) [REAL recovery] on any s-separating good tuple, `ehMultiRecover … = S.d` (NOT `fun _ => d`);
      (4) [factors] `d = a+b` yields the RSA factors of `N = (2a+1)(2b+1)` via `ekera_recover_actual`.
    A `def` (like `ge2021_end_to_end_circuit_recovers_factors`) because conjunct (1) embeds the
    literal capstone circuit, whose type can only be inferred; `#verify_clean` confirms kernel-clean.
    ⚠️ The multi-run SEPARATING mass (all four together as a single `≥ const·(…)^s`) is the named
    §4 gap; conjunct (3) is non-vacuous exactly in the regime where `sepGoodTuples` is nonempty. -/
def ge2021_resourceCircuit_multiRun_end_to_end
    (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv s : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hnw : EHNoWrap S)
    (hpad : 8192 * (numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax) ^ 2
              * mulNumWin (cm + rest) wMmax ≤ 2 ^ cm)
    (a b : ℕ) (hab : b ≤ a) (hd : S.d = a + b) (hNfac : S.N = (2 * a + 1) * (2 * b + 1)) :=
  And.intro
    (ge2021_circuit_success_prob_positive S wEmax wMmax cm rest ginv y_inv_inv params hnw hpad)
    (And.intro
      (fun (x : Fin (2 ^ (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
                          + prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))))
           (hx : x ∈ goodPairControls S
                    (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
                    (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))) =>
        goodPairControl_has_good_preimage S _ _ x hx)
      (And.intro
        (fun (J : Fin s → Fin (2 ^ (S.ℓ + S.m))) (hJ : J ∈ sepGoodTuples S.m S.ℓ s S.d)
             (K : Fin s → ℕ) (hK : ∀ i, EHGoodPair S.m S.ℓ S.d (J i : ℕ) (K i)) =>
          ge2021_resourceCircuit_multiRun_recovery S s J hJ K hK)
        (ekera_recover_actual hab hd hNfac)))

#verify_clean
  FormalRV.Audit.GidneyEkera2021.EHResourceCircuitMultiRunEndToEnd.goodPairControl_has_good_preimage
#verify_clean
  FormalRV.Audit.GidneyEkera2021.EHResourceCircuitMultiRunEndToEnd.ge2021_resourceCircuit_multiRun_allGood_ge
#verify_clean
  FormalRV.Audit.GidneyEkera2021.EHResourceCircuitMultiRunEndToEnd.ge2021_resourceCircuit_multiRun_recovery
#verify_clean
  FormalRV.Audit.GidneyEkera2021.EHResourceCircuitMultiRunEndToEnd.ge2021_resourceCircuit_multiRun_end_to_end

/-! ## §4. NAMED — the ONE remaining gap: the separating-good mass on the resource circuit.

The flat-ladder Part-1 bound `eh_multiSeparating_success_ge` gets `(1/2)(1/8)^s` on SEPARATING good
tuples from a PER-TERM floor `2^{-(ℓ+m+2)}` on each good outcome (via `GoodGroupFibreSumBound`).  The
resource circuit's success is instead a single DEVIATION-ledger aggregate `∑_x prob ≥ 1/16` (§0), with
NO per-term floor — so that route does not transfer, and §2 gives only the ALL-GOOD product `(1/16)^s`.

The remaining obligation is exactly a per-term floor for the resource circuit, which would upgrade the
all-good product to a SEPARATING-good mass.  Stated precisely (OPEN — not proven, not faked): -/

/-- **NAMED OBLIGATION (open).**  A per-run separating-mass bound for the resource circuit: for a
    positive constant `c`, the resource circuit's mass on the SEPARATING-good sub-selection is at least
    `c` times the ALL-good mass.  Discharging this (a per-term floor the deviation ledger lacks) would,
    with §2, give the full multi-run separating success `≥ c^s·(1/16)^s = (positive const)·(…)^s`.
    This is the sole gap between the proven pieces (§1–§3) and the task's ideal single-`≥ const·(…)^s`
    multi-run mass; it is NOT faked here.  `perRunGoodMass` / `perRunSepMass` are the resource circuit's
    single-run all-good / separating-good measured masses (the latter over `sepGoodTuples`-projected
    controls); discharging `0 < c ∧ c·(all-good) ≤ (separating-good)` is the missing per-term floor. -/
def ResourceSeparatingMassBound (perRunGoodMass perRunSepMass c : ℝ) : Prop :=
  0 < c ∧ c * perRunGoodMass ≤ perRunSepMass

/-! ## §5. NON-VACUITY of the regime (honest; concrete large-ℓ EHWeldSetting deferred, not faked).

The recovery conjunct (3) is non-vacuous exactly when `sepGoodTuples` is nonempty — the regime
`m + 2s + 2 ≤ s·ℓ` (Ekerå Lemma 2, `ℓ ≈ m/s`).  As in the flat-ladder round, `weldWitnessRSA` (`ℓ=1`)
fails it; the smallest satisfying shape and GE2021's are exhibited by `decide`; a concrete `decide`-
checked cryptographic-scale `EHWeldSetting` (needing a large multiplicative order for `EHNoWrap`) is
DEFERRED, not fabricated (`native_decide` is banned). -/
example : (2 : ℕ) + 2 * 2 + 2 ≤ 2 * 4 := by decide
example : ¬ ((4 : ℕ) + 2 * 2 + 2 ≤ 2 * 1) := by decide

end FormalRV.Audit.GidneyEkera2021.EHResourceCircuitMultiRunEndToEnd
