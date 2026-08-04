/-
  FormalRV.Shor.CFS.EHWeldedStateOverlap — the CANONICAL (paper-faithful) masking route: the two-register
  masked pre-measurement STATE-OVERLAP / infidelity bound, and the conditional Ekerå–Håstad success theorem.

  This realises Gidney 2025's ACTUAL masking-proof architecture (arXiv:2505.15917, main.tex ~476–506,
  784–815) — a STATE-OVERLAP argument on the PRE-MEASUREMENT accumulator state, BEFORE the period-finding
  IQFT/measurement — rather than the (auxiliary) deviant/nondeviant/cross-term split of the final Born
  marginal (`EHWeldedDeviantSplit`, now marked auxiliary).

  ## The paper's two independent legs (meeting only at the final success bound)

  * **Leg A (masking / fidelity), THIS FILE.**  The ideal masked accumulator state `|ψ₁⟩` (exact target
    `f(e) = ehCfsTarget`) and the actual welded masked state `|ψ̃₁⟩` (approximate target `f̃(e)`) are, per
    exponent `e`, uniform superpositions over two width-`W` windows offset by the per-`e` deviation `d_e`.
    Their per-`e` conditioned fidelity is `(W − d_e)/W` (`MaskedAmplitude.masked_amplitude_identity`), and
    `global_fidelity_ge` (paper line 501: "true for every condition, so also bounds the total infidelity")
    lifts this to the GLOBAL two-register state: `1 − (Re⟨ψ₁|ψ̃₁⟩/M)² ≤ 2·(ε/S)` (Gidney eq. line ~504).
    Because the IQFT is unitary, `⟨ψ₁|ψ̃₁⟩` is invariant, so this pre-IQFT bound transfers post-IQFT.  The
    per-`e` offset `d_e` is GROUNDED in the ACTUAL welded gate's proven readout deviation
    (`selectTruncEHModexpOf_seed_deviation_global`).

  * **Leg B (EH good-pair floor).**  On the IDEAL, exact, unmasked state, the two-register Born marginal
    equals `ehPlusLemma7Expr` (Ekerå–Håstad Lemma 7, 1702.00249 ~453–671), which is `≥ 2^{-(ℓ+m+2)}`
    (`ekera_lemma7_unconditional_plus`).  The identity ideal-Born = `ehPlusLemma7Expr` is a large Gauss-sum /
    change-of-basis proof (the `e = x + d·y` fibre rewrite); it is NOT closed here — it is carried as the
    TRUE premise `IdealBornEqLemma7Expr` (on the IDEAL state — an improvement over the wrong-shape masked
    `WeldedPlusFibreExpr`).

  Leg A (state overlap ≤ ε/S) + Gidney's EMPIRICAL "Assumption 2" (main.tex ~785, self-labelled a modeling
  assumption — NOT a theorem) `pDeviant ≤ S + ε/S ≤ 2√ε`, together with Leg B, give the actual welded
  good-pair `≥ (1 − 2√ε)·2^{-(ℓ+m+2)}`.

  ## What THIS FILE proves (kernel-clean) vs. carries — ⚠ SUCCESS IS NOT CLOSED

  PROVED (Leg A, at the DECODED-READOUT level): the global two-register masked infidelity bound
  `ehGlobalMaskedInfidelity_sq_le` and the paper-matching LINEAR deficit `ehGlobalLinearDeficit_le`
  (`1 − Re⟨ψ₁|ψ̃₁⟩/M ≤ ε/S`), instantiated on the ACTUAL welded gate readouts `gidney_target_val
  (Gate.applyNat (selectTruncEHModexpOf …) …)·2^t` (`ehWeldedLinearDeficit_le`).

  ⚠ STILL OPEN (do NOT read the "conditional success" theorem below as full semantic success):
    • **Full syntactic state-overlap bridge** — Leg A is proved at the DECODED-readout/window level, NOT yet
      as an inner-product theorem over the FULL pre-IQFT state `uc_eval (Gate.toUCom … selectTruncEHModexpOf)`
      on the uniform `(x,y,s)` input (with non-target registers agreeing branchwise).
    • **Leg B (`IdealBornEqLemma7Expr`)** — the ideal exact-target two-register Born marginal = `ehPlusLemma7Expr`
      (`e=x+d·y` fibre rewrite).  CARRIED as a premise with an ARBITRARY `idealGoodProb : ℝ` — this is the real
      remaining semantic gap, NOT yet a concrete Born-marginal theorem.
    • **Ideal-to-actual event degradation** (`hdeg`) — the step "state infidelity ⇒ good-outcome probability
      degradation".  This is Gidney's EMPIRICAL Assumption 2 in event-probability form; carried, NOT proved.

  So `ehWeldedEHConditionalSuccess_of_stateOverlap` is an HONEST CONDITIONAL theorem (Leg A load-bearing +
  the two carried items), NOT a closed proof of welded EH/CFS success.  No `sorry`/`admit`/`native_decide`/axioms.
-/
import FormalRV.Shor.CFS.MaskedAmplitude
import FormalRV.Shor.CFS.EHWeldedGoodPair

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.BQAlgo
open scoped BigOperators ComplexConjugate

/-! ## §1. The global (exponent-indexed) ideal / actual masked states and their overlap. -/

/-- The **ideal** global masked pre-measurement state: for each exponent index `e : Fin M`, the uniform
    superposition over the width-`W` window based at the EXACT target `base e` (`= f(e) = ehCfsTarget`). -/
noncomputable def ehMaskedIdealGlobal (D M : ℕ) (base : Fin M → ℕ) (W : ℕ) : Fin M → Fin D → ℂ :=
  fun e => maskedIdeal D (base e) W

/-- The **actual** global masked pre-measurement state: for each exponent `e`, the uniform superposition
    over the width-`W` window based at `base e` but offset by the per-`e` deviation `dev e` (`= f̃(e)`). -/
noncomputable def ehMaskedActualGlobal (D M : ℕ) (base dev : Fin M → ℕ) (W : ℕ) : Fin M → Fin D → ℂ :=
  fun e => maskedApprox D (base e) (dev e) W

/-- The **global overlap** `⟨ψ₁|ψ̃₁⟩` between the ideal and actual global masked states (sum over the joint
    exponent × output index). -/
noncomputable def ehGlobalOverlap (D M : ℕ) (base dev : Fin M → ℕ) (W : ℕ) : ℂ :=
  ∑ p : Fin M × Fin D,
    conj (ehMaskedIdealGlobal D M base W p.1 p.2) * ehMaskedActualGlobal D M base dev W p.1 p.2

/-- **The global overlap's real part is the sum of the per-`e` conditioned fidelities** `(W − d_e)/W`.
    Direct from `MaskedAmplitude.masked_amplitude_identity` per exponent + `Complex.re_sum`. -/
theorem ehGlobalOverlap_re_eq (D M : ℕ) (base dev : Fin M → ℕ) (W : ℕ) (hW : 0 < W)
    (hfit : ∀ e, base e + W ≤ D) (hdev : ∀ e, dev e ≤ W) :
    (ehGlobalOverlap D M base dev W).re = ∑ e : Fin M, ((W - dev e : ℕ) : ℝ) / W := by
  have hper : ∀ e : Fin M,
      (∑ x, conj (ehMaskedIdealGlobal D M base W e x) * ehMaskedActualGlobal D M base dev W e x)
        = ((W - dev e : ℕ) : ℂ) / W := by
    intro e
    simpa [ehMaskedIdealGlobal, ehMaskedActualGlobal] using
      masked_amplitude_identity (base e) (dev e) W hW (hdev e) (hfit e)
  unfold ehGlobalOverlap
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl (fun e _ => hper e), Complex.re_sum]
  apply Finset.sum_congr rfl; intro e _
  rw [show ((W - dev e : ℕ) : ℂ) / (W : ℂ) = (((W - dev e : ℕ) : ℝ) / (W : ℝ) : ℝ) by push_cast; ring,
    Complex.ofReal_re]

/-! ## §2. The GLOBAL two-register masked infidelity bound (Leg A). -/

/-- The per-`e` conditioned overlap real part `≥ 1 − ε/S` (`masked_fidelity_ge`, cast to `ℝ`) — the
    hypothesis `global_fidelity_ge` consumes. -/
theorem ehPerE_fidelity_ge (D M : ℕ) (base dev : Fin M → ℕ) (W N S eps : ℕ) (hW : 0 < W) (hN : 0 < N)
    (hS : 0 < S) (hfit : ∀ e, base e + W ≤ D) (hdev : ∀ e, dev e ≤ W)
    (hdevN : ∀ e, dev e ≤ N * eps) (hmask : S * N ≤ W) (e : Fin M) :
    (1 - (eps : ℝ) / S)
      ≤ (∑ x, conj (ehMaskedIdealGlobal D M base W e x) * ehMaskedActualGlobal D M base dev W e x).re := by
  have hov : (∑ x, conj (ehMaskedIdealGlobal D M base W e x) * ehMaskedActualGlobal D M base dev W e x)
      = ((W - dev e : ℕ) : ℂ) / W := by
    simpa [ehMaskedIdealGlobal, ehMaskedActualGlobal] using
      masked_amplitude_identity (base e) (dev e) W hW (hdev e) (hfit e)
  rw [hov, show ((W - dev e : ℕ) : ℂ) / (W : ℂ) = (((W - dev e : ℕ) : ℝ) / (W : ℝ) : ℝ) by push_cast; ring,
    Complex.ofReal_re]
  have hq : (1 : ℚ) - (eps : ℚ) / S ≤ ((W - dev e : ℕ) : ℚ) / W :=
    masked_fidelity_ge (base e) (dev e) W N S eps (hdev e) (hfit e) hN hS (hdevN e) hmask
  calc (1 : ℝ) - (eps : ℝ) / S = ((1 - (eps : ℚ) / S : ℚ) : ℝ) := by push_cast; ring
    _ ≤ (((W - dev e : ℕ) : ℚ) / W : ℝ) := by exact_mod_cast hq
    _ = ((W - dev e : ℕ) : ℝ) / (W : ℝ) := by push_cast; ring

/-- **★★★ GLOBAL TWO-REGISTER MASKED INFIDELITY BOUND (Leg A — Gidney eq:max-infidelity, lifted).**  The
    global masked pre-measurement states (`ehMaskedIdealGlobal` exact target, `ehMaskedActualGlobal`
    deviation-offset) have global (normalised-by-`M`) infidelity `1 − (Re⟨ψ₁|ψ̃₁⟩/M)² ≤ 2·(ε/S)`.  This is
    the paper's line-501 argument ("true for every condition ⇒ bounds the total infidelity"): `global_fidelity_ge`
    lifts the per-`e` conditioned fidelity `(W − d_e)/W ≥ 1 − ε/S` (`masked_fidelity_ge`) to the full
    two-register state.  Hypotheses are the genuine geometric/algorithmic preconditions (window fits,
    per-`e` offset `d_e ≤ N·ε` below the mask width, mask `S·N ≤ W`).  The `ε/S → 2` factor is the honest
    squared-infidelity linearisation (as in `masked_infidelity_sq_le`). -/
theorem ehGlobalMaskedInfidelity_sq_le (D M : ℕ) (base dev : Fin M → ℕ) (W N S eps : ℕ)
    (hW : 0 < W) (hN : 0 < N) (hS : 0 < S) (hM : 0 < M) (hfit : ∀ e, base e + W ≤ D)
    (hdev : ∀ e, dev e ≤ W) (hdevN : ∀ e, dev e ≤ N * eps) (hmask : S * N ≤ W) :
    (1 : ℝ) - ((ehGlobalOverlap D M base dev W).re / M) ^ 2 ≤ 2 * ((eps : ℝ) / S) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  -- lower bound via global_fidelity_ge
  have hlow : (M : ℝ) * (1 - (eps : ℝ) / S) ≤ (ehGlobalOverlap D M base dev W).re :=
    global_fidelity_ge (ehMaskedIdealGlobal D M base W) (ehMaskedActualGlobal D M base dev W)
      (1 - (eps : ℝ) / S) (ehPerE_fidelity_ge D M base dev W N S eps hW hN hS hfit hdev hdevN hmask)
  -- upper bound: Re overlap = ∑ (W-dev e)/W ≤ M
  have hupRe : (ehGlobalOverlap D M base dev W).re ≤ (M : ℝ) := by
    rw [ehGlobalOverlap_re_eq D M base dev W hW hfit hdev]
    calc ∑ e : Fin M, ((W - dev e : ℕ) : ℝ) / W
        ≤ ∑ _e : Fin M, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro e _
          rw [div_le_one (by exact_mod_cast hW)]; exact_mod_cast Nat.sub_le W (dev e)
      _ = (M : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  set F : ℝ := (ehGlobalOverlap D M base dev W).re / M with hF
  have hF_lo : 1 - (eps : ℝ) / S ≤ F := by
    rw [hF, le_div_iff₀ hMr]; linarith [hlow]
  have hF_hi : F ≤ 1 := by rw [hF, div_le_one hMr]; exact hupRe
  have heps : (0 : ℝ) ≤ (eps : ℝ) / S := by positivity
  nlinarith [hF_lo, hF_hi, heps, sq_nonneg (1 - F)]

/-! ## §2b. The SYMMETRIC (modular-distance) window overlap and the LINEAR global deficit.

    The §1/§2 model offsets the actual window FORWARD by `dev` (`maskedApprox = maskedIdeal (base+dev)`) — but
    the welded gate only supplies a MODULAR-distance bound (`ehWeldedGateOffset_le`, `modDev`), NOT a signed
    forward offset.  This section replaces it with GENERAL actual bases `actualBase e` (either side of the
    ideal `base e`) and a SIGN-INDEPENDENT overlap `(W − dist(base, actualBase))/W`, and proves the LINEAR
    deficit `1 − Re⟨ψ₁|ψ̃₁⟩/M ≤ ε/S` — matching Gidney's `S + ε/S` (no squared-infidelity factor 2). -/

/-- Two equal-width windows at ARBITRARY bases `a, b` (either order) overlap in `W − dist(a,b)` values —
    the overlap region is `[max a b, min a b + W)`.  Sign-independent version of `winFin_inter_card`. -/
theorem winFin_inter_card_dist {D a b W : ℕ} (hab : Nat.dist a b ≤ W) (hfa : a + W ≤ D)
    (hfb : b + W ≤ D) : (winFin D a W ∩ winFin D b W).card = W - Nat.dist a b := by
  have hset : winFin D a W ∩ winFin D b W = winFin D (max a b) (W - Nat.dist a b) := by
    ext x; simp only [Finset.mem_inter, mem_winFin, Nat.dist]; omega
  rw [hset, winFin_card (by simp only [Nat.dist]; omega)]

/-- **Symmetric masked amplitude identity.**  Two width-`W` ideal masked states at arbitrary bases `a, b`
    have overlap `(W − dist(a,b))/W` — orientation-independent (no forward-offset assumption). -/
theorem masked_amplitude_identity_dist {D : ℕ} (a b W : ℕ) (hW : 0 < W) (hab : Nat.dist a b ≤ W)
    (hfa : a + W ≤ D) (hfb : b + W ≤ D) :
    (∑ x, conj (maskedIdeal D a W x) * maskedIdeal D b W x) = ((W - Nat.dist a b : ℕ) : ℂ) / W := by
  unfold maskedIdeal
  rw [unifSuper_inner W hW (winFin D a W) (winFin D b W), winFin_inter_card_dist hab hfa hfb]

/-- The global masked state at arbitrary per-exponent bases (both ideal-form; the ideal uses `base`, the
    actual uses `actualBase`). -/
noncomputable def ehMaskedGlobal (D M : ℕ) (base : Fin M → ℕ) (W : ℕ) : Fin M → Fin D → ℂ :=
  fun e => maskedIdeal D (base e) W

/-- The **general-base global overlap** `⟨ψ₁|ψ̃₁⟩` (ideal `base` vs actual `actualBase`). -/
noncomputable def ehGlobalOverlapGen (D M : ℕ) (base actualBase : Fin M → ℕ) (W : ℕ) : ℂ :=
  ∑ p : Fin M × Fin D,
    conj (ehMaskedGlobal D M base W p.1 p.2) * ehMaskedGlobal D M actualBase W p.1 p.2

/-- The general-base global overlap's real part is `∑_e (W − dist(base e, actualBase e))/W`. -/
theorem ehGlobalOverlapGen_re_eq (D M : ℕ) (base actualBase : Fin M → ℕ) (W : ℕ) (hW : 0 < W)
    (hfa : ∀ e, base e + W ≤ D) (hfb : ∀ e, actualBase e + W ≤ D)
    (hdist : ∀ e, Nat.dist (base e) (actualBase e) ≤ W) :
    (ehGlobalOverlapGen D M base actualBase W).re
      = ∑ e : Fin M, ((W - Nat.dist (base e) (actualBase e) : ℕ) : ℝ) / W := by
  have hper : ∀ e : Fin M,
      (∑ x, conj (ehMaskedGlobal D M base W e x) * ehMaskedGlobal D M actualBase W e x)
        = ((W - Nat.dist (base e) (actualBase e) : ℕ) : ℂ) / W := by
    intro e
    simpa [ehMaskedGlobal] using
      masked_amplitude_identity_dist (base e) (actualBase e) W hW (hdist e) (hfa e) (hfb e)
  unfold ehGlobalOverlapGen
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl (fun e _ => hper e), Complex.re_sum]
  apply Finset.sum_congr rfl; intro e _
  rw [show ((W - Nat.dist (base e) (actualBase e) : ℕ) : ℂ) / (W : ℂ)
      = (((W - Nat.dist (base e) (actualBase e) : ℕ) : ℝ) / (W : ℝ) : ℝ) by push_cast; ring,
    Complex.ofReal_re]

/-- **★★★ LINEAR GLOBAL MASKED DEFICIT (Leg A, Gidney's boxed `ε/S`).**  The global (M-normalised)
    infidelity DEFICIT `1 − Re⟨ψ₁|ψ̃₁⟩/M ≤ ε/S` for arbitrary actual bases with per-exponent modular offset
    `dist(base e, actualBase e) ≤ N·ε` (and `≤ W`), mask `S·N ≤ W`.  This is the LINEAR overlap deficit the
    paper trades (line 499–500), matching `WeldedDeviantUpperBound`'s `S + ε/S` with NO squared factor 2.
    Per-`e` `(W − d_e)/W ≥ 1 − ε/S` (`masked_fidelity_ge` at `d := d_e`) summed by `Finset.sum_le_sum`. -/
theorem ehGlobalLinearDeficit_le (D M : ℕ) (base actualBase : Fin M → ℕ) (W N S eps : ℕ)
    (hW : 0 < W) (hN : 0 < N) (hS : 0 < S) (hM : 0 < M)
    (hfa : ∀ e, base e + W ≤ D) (hfb : ∀ e, actualBase e + W ≤ D)
    (hdist : ∀ e, Nat.dist (base e) (actualBase e) ≤ W)
    (hdistN : ∀ e, Nat.dist (base e) (actualBase e) ≤ N * eps) (hmask : S * N ≤ W) :
    1 - (ehGlobalOverlapGen D M base actualBase W).re / M ≤ (eps : ℝ) / S := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  rw [ehGlobalOverlapGen_re_eq D M base actualBase W hW hfa hfb hdist]
  have hlow : (M : ℝ) * (1 - (eps : ℝ) / S)
      ≤ ∑ e : Fin M, ((W - Nat.dist (base e) (actualBase e) : ℕ) : ℝ) / W := by
    have hconst : (M : ℝ) * (1 - (eps : ℝ) / S) = ∑ _e : Fin M, (1 - (eps : ℝ) / S) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hconst]
    apply Finset.sum_le_sum; intro e _
    have hq : (1 : ℚ) - (eps : ℚ) / S ≤ ((W - Nat.dist (base e) (actualBase e) : ℕ) : ℚ) / W :=
      masked_fidelity_ge (base e) (Nat.dist (base e) (actualBase e)) W N S eps (hdist e) (hfa e) hN hS
        (hdistN e) hmask
    calc (1 : ℝ) - (eps : ℝ) / S = ((1 - (eps : ℚ) / S : ℚ) : ℝ) := by push_cast; ring
      _ ≤ (((W - Nat.dist (base e) (actualBase e) : ℕ) : ℚ) / W : ℝ) := by exact_mod_cast hq
      _ = ((W - Nat.dist (base e) (actualBase e) : ℕ) : ℝ) / (W : ℝ) := by push_cast; ring
  have hdiv : 1 - (eps : ℝ) / S
      ≤ (∑ e : Fin M, ((W - Nat.dist (base e) (actualBase e) : ℕ) : ℝ) / W) / M := by
    rw [le_div_iff₀ hMr]; linarith [hlow]
  linarith [hdiv]

/-! ## §3. Grounding Leg A's per-exponent offset in the ACTUAL welded gate deviation. -/

/-- **The per-exponent window offset used by Leg A IS the actual welded gate's proven readout deviation.**
    Consumes `selectTruncEHModexpOf_seed_deviation_global` (the SAME syntactic gate whose
    readout/deviation/tcount are proved) to discharge the `dev e ≤ N·eps` hypothesis of
    `ehGlobalMaskedInfidelity_sq_le`: the offset between the ideal target `ehCfsTarget g h N x y` and the
    actual (mask-free, `s=0`) welded readout `· 2^t` is bounded by the gate's deviation
    `A·Δ_N(∏P) + A·2^t` (`A = numP·bits`), which `heps` caps below `N·eps`.  So the `ε` in the state
    infidelity bound is exactly the gate's proven (Assumption-1-carried) modular deviation, NOT an abstract
    parameter.  (The actual window BASE is grounded via `selectTruncEHModexpOf_seed_readout`, consumed in the
    sibling bridge `EHWeldedDeviantSplit.ehBranch_unmasked_readout_eq_truncCleanReadout`.) -/
theorem ehWeldedGateOffset_le (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g h N ℓ m dbits d M accBits t : ℕ)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hQfit : N / 2 ^ t ≤ 2 ^ accBits) (hNge : 2 ≤ N) (hM : 1 ≤ M)
    (hco : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (P i.val) (P j.val))
    (hL : N ^ M ≤ ∏ i : Fin numP, P i.val) (h_pow : h ≡ g ^ d [MOD N])
    (x y : ℕ) (hx : x < 2 ^ (ℓ + m)) (hy : y < 2 ^ ℓ) (hd : d < 2 ^ dbits)
    (hnx : ℓ + m < M) (hdny : dbits + ℓ < M)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < M → ainvssOf (x + d * y) j k < P j ∧
        residueConst g N (P j) (x + d * y) k * ainvssOf (x + d * y) j k % (P j) = 1)
    (eps : ℕ)
    (heps : (numP * bits) * modDev N (∏ i : Fin numP, P i.val) 0 + (numP * bits) * 2 ^ t ≤ N * eps) :
    modDev N (EHCfsTarget.ehCfsTarget g h N x y)
        (gidney_target_val (accBits + 1)
          (Gate.applyNat
            (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t)
            (selectTruncSeedInput accBits w bits numWin numP ((ℓ + m) + ℓ)
              (x + 2 ^ (ℓ + m) * y) 0)) * 2 ^ t)
      ≤ N * eps :=
  le_trans (selectTruncEHModexpOf_seed_deviation_global P ainvssOf numP w bits numWin g h N (ℓ + m) ℓ
    dbits d M accBits t hnumP hw hbits haccBits h2t hQfit hNge hM hco hL h_pow x y hx hy hd hnx hdny hP)
    heps

/-- **★★★ WELDED LINEAR MASKED DEFICIT (Leg A, on the ACTUAL `selectTruncEHModexpOf` gate).**  The global
    linear masked deficit `1 − Re⟨ψ₁|ψ̃₁⟩/M ≤ ε/S` where the IDEAL window bases are the exact EH targets
    `ehCfsTarget g h N x_e y_e` and the ACTUAL window bases are the LITERAL welded gate readouts
    `gidney_target_val … (Gate.applyNat (selectTruncEHModexpOf …) (selectTruncSeedInput … 0)) · 2^t` over the
    exponent branches `xy e`.  The per-`e` offset bound `dist ≤ N·ε` is DERIVED by consuming
    `ehWeldedGateOffset_le` (⇒ `modDev ≤ N·ε`) composed with the no-wrap premise `hnw` (`dist ≤ modDev`,
    forcing `dist = modDev` — the paper's no-wrap condition), then fed to `ehGlobalLinearDeficit_le`.  This is
    Leg A on the REAL syntactic gate object; only the geometric no-wrap/window-fit facts are carried. -/
theorem ehWeldedLinearDeficit_le (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g h N ℓ m dbits d M accBits t : ℕ) (Mexp : ℕ) (xy : Fin Mexp → ℕ × ℕ)
    (W S eps : ℕ)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hQfit : N / 2 ^ t ≤ 2 ^ accBits) (hNge : 2 ≤ N) (hMge : 1 ≤ M)
    (hco : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (P i.val) (P j.val))
    (hL : N ^ M ≤ ∏ i : Fin numP, P i.val) (h_pow : h ≡ g ^ d [MOD N])
    (hd : d < 2 ^ dbits) (hnx : ℓ + m < M) (hdny : dbits + ℓ < M)
    (hS : 0 < S) (hMexp : 0 < Mexp) (hmask : S * N ≤ W)
    (hx : ∀ e, (xy e).1 < 2 ^ (ℓ + m)) (hy : ∀ e, (xy e).2 < 2 ^ ℓ)
    (hP : ∀ e, ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < M → ainvssOf ((xy e).1 + d * (xy e).2) j k < P j ∧
        residueConst g N (P j) ((xy e).1 + d * (xy e).2) k
          * ainvssOf ((xy e).1 + d * (xy e).2) j k % (P j) = 1)
    (heps : (numP * bits) * modDev N (∏ i : Fin numP, P i.val) 0 + (numP * bits) * 2 ^ t ≤ N * eps)
    (hfitI : ∀ e, EHCfsTarget.ehCfsTarget g h N (xy e).1 (xy e).2 + W ≤ N)
    (hfitA : ∀ e, gidney_target_val (accBits + 1)
        (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t)
          (selectTruncSeedInput accBits w bits numWin numP ((ℓ + m) + ℓ)
            ((xy e).1 + 2 ^ (ℓ + m) * (xy e).2) 0)) * 2 ^ t + W ≤ N)
    (hdistW : ∀ e, Nat.dist (EHCfsTarget.ehCfsTarget g h N (xy e).1 (xy e).2)
        (gidney_target_val (accBits + 1)
          (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t)
            (selectTruncSeedInput accBits w bits numWin numP ((ℓ + m) + ℓ)
              ((xy e).1 + 2 ^ (ℓ + m) * (xy e).2) 0)) * 2 ^ t) ≤ W)
    (hnw : ∀ e, Nat.dist (EHCfsTarget.ehCfsTarget g h N (xy e).1 (xy e).2)
        (gidney_target_val (accBits + 1)
          (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t)
            (selectTruncSeedInput accBits w bits numWin numP ((ℓ + m) + ℓ)
              ((xy e).1 + 2 ^ (ℓ + m) * (xy e).2) 0)) * 2 ^ t)
      ≤ modDev N (EHCfsTarget.ehCfsTarget g h N (xy e).1 (xy e).2)
        (gidney_target_val (accBits + 1)
          (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t)
            (selectTruncSeedInput accBits w bits numWin numP ((ℓ + m) + ℓ)
              ((xy e).1 + 2 ^ (ℓ + m) * (xy e).2) 0)) * 2 ^ t)) :
    1 - (ehGlobalOverlapGen N Mexp
        (fun e => EHCfsTarget.ehCfsTarget g h N (xy e).1 (xy e).2)
        (fun e => gidney_target_val (accBits + 1)
          (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t)
            (selectTruncSeedInput accBits w bits numWin numP ((ℓ + m) + ℓ)
              ((xy e).1 + 2 ^ (ℓ + m) * (xy e).2) 0)) * 2 ^ t) W).re / Mexp
      ≤ (eps : ℝ) / S := by
  have hN : 0 < N := by omega
  have hWpos : 0 < W := lt_of_lt_of_le (Nat.mul_pos hS hN) hmask
  have hdistN : ∀ e, Nat.dist (EHCfsTarget.ehCfsTarget g h N (xy e).1 (xy e).2)
      (gidney_target_val (accBits + 1)
        (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t)
          (selectTruncSeedInput accBits w bits numWin numP ((ℓ + m) + ℓ)
            ((xy e).1 + 2 ^ (ℓ + m) * (xy e).2) 0)) * 2 ^ t) ≤ N * eps := fun e =>
    le_trans (hnw e) (ehWeldedGateOffset_le P ainvssOf numP w bits numWin g h N ℓ m dbits d M accBits t
      hnumP hw hbits haccBits h2t hQfit hNge hMge hco hL h_pow (xy e).1 (xy e).2 (hx e) (hy e) hd hnx
      hdny (hP e) eps heps)
  exact ehGlobalLinearDeficit_le N Mexp _ _ W N S eps hWpos hN hS hMexp hfitI hfitA hdistW hdistN
    hmask

/-- **The canonical EH exponent domain decoding.**  `Fin (2^(ℓ+m) · 2^ℓ) ≃ Fin(2^(ℓ+m)) × Fin(2^ℓ)` via
    `e ↦ (e mod 2^(ℓ+m), e / 2^(ℓ+m))` — the div/mod bijection, so it enumerates every `(x,y)` pair EXACTLY
    once (no duplicate, no omission), `x = e mod 2^(ℓ+m) < 2^(ℓ+m)` and `y = e / 2^(ℓ+m) < 2^ℓ`. -/
def ehCanonicalXY (ℓ m : ℕ) : Fin (2 ^ (ℓ + m) * 2 ^ ℓ) → ℕ × ℕ :=
  fun e => (e.val % 2 ^ (ℓ + m), e.val / 2 ^ (ℓ + m))

/-- `x = ehCanonicalXY.1 < 2^(ℓ+m)`. -/
theorem ehCanonicalXY_fst_lt (ℓ m : ℕ) (e : Fin (2 ^ (ℓ + m) * 2 ^ ℓ)) :
    (ehCanonicalXY ℓ m e).1 < 2 ^ (ℓ + m) := Nat.mod_lt _ (by positivity)

/-- `y = ehCanonicalXY.2 < 2^ℓ`. -/
theorem ehCanonicalXY_snd_lt (ℓ m : ℕ) (e : Fin (2 ^ (ℓ + m) * 2 ^ ℓ)) :
    (ehCanonicalXY ℓ m e).2 < 2 ^ ℓ := Nat.div_lt_of_lt_mul e.isLt

/-- **Recomposition**: `x + 2^(ℓ+m)·y = e` (`Nat.mod_add_div`).  The combined exponent `x + 2^(ℓ+m)·y`
    recovers the index `e`, so the decoding is invertible. -/
theorem ehCanonicalXY_recompose (ℓ m : ℕ) (e : Fin (2 ^ (ℓ + m) * 2 ^ ℓ)) :
    (ehCanonicalXY ℓ m e).1 + 2 ^ (ℓ + m) * (ehCanonicalXY ℓ m e).2 = e.val :=
  Nat.mod_add_div e.val (2 ^ (ℓ + m))

/-- **`ehCanonicalXY` is INJECTIVE** — no duplicate `(x,y)`: equal decodings ⇒ equal indices (via
    recomposition). -/
theorem ehCanonicalXY_injective (ℓ m : ℕ) : Function.Injective (ehCanonicalXY ℓ m) := by
  intro e₁ e₂ h
  apply Fin.ext
  rw [← ehCanonicalXY_recompose ℓ m e₁, ← ehCanonicalXY_recompose ℓ m e₂, h]

/-- **`ehCanonicalXY` is SURJECTIVE onto the EH product domain** — no omission: every `(x,y)` with
    `x < 2^(ℓ+m)`, `y < 2^ℓ` is hit (at index `x + 2^(ℓ+m)·y`).  Together with injectivity this is the
    bijection `Fin(2^(ℓ+m)·2^ℓ) ≃ Fin(2^(ℓ+m)) × Fin(2^ℓ)`. -/
theorem ehCanonicalXY_surjective (ℓ m : ℕ) (x y : ℕ) (hx : x < 2 ^ (ℓ + m)) (hy : y < 2 ^ ℓ) :
    ∃ e : Fin (2 ^ (ℓ + m) * 2 ^ ℓ), ehCanonicalXY ℓ m e = (x, y) := by
  have he : x + 2 ^ (ℓ + m) * y < 2 ^ (ℓ + m) * 2 ^ ℓ := by
    calc x + 2 ^ (ℓ + m) * y < 2 ^ (ℓ + m) + 2 ^ (ℓ + m) * y := by omega
      _ = 2 ^ (ℓ + m) * (1 + y) := by ring
      _ ≤ 2 ^ (ℓ + m) * 2 ^ ℓ := by gcongr; omega
  refine ⟨⟨x + 2 ^ (ℓ + m) * y, he⟩, ?_⟩
  simp only [ehCanonicalXY, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  · rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx, zero_add]

/-- **★★★ WELDED LINEAR DEFICIT ON THE CANONICAL EH DOMAIN (Leg A, canonicalised).**  `ehWeldedLinearDeficit_le`
    specialised to the ACTUAL EH input domain `Fin(2^(ℓ+m)) × Fin(2^ℓ)` (via the div/mod bijection
    `ehCanonicalXY`), NOT an arbitrary `xy : Fin Mexp → ℕ×ℕ`.  The per-branch bounds `x < 2^(ℓ+m)`,
    `y < 2^ℓ` are DISCHARGED internally (`Nat.mod_lt` / `Nat.div_lt_of_lt_mul`), pinning the enumeration to
    the canonical EH domain with no duplicate/omission.  Only the gate/no-wrap/window-fit facts remain. -/
theorem ehWeldedLinearDeficit_canonical (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g h N ℓ m dbits d M accBits t : ℕ) (W S eps : ℕ)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hQfit : N / 2 ^ t ≤ 2 ^ accBits) (hNge : 2 ≤ N) (hMge : 1 ≤ M)
    (hco : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (P i.val) (P j.val))
    (hL : N ^ M ≤ ∏ i : Fin numP, P i.val) (h_pow : h ≡ g ^ d [MOD N])
    (hd : d < 2 ^ dbits) (hnx : ℓ + m < M) (hdny : dbits + ℓ < M)
    (hS : 0 < S) (hmask : S * N ≤ W)
    (hP : ∀ e : Fin (2 ^ (ℓ + m) * 2 ^ ℓ), ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < M → ainvssOf ((ehCanonicalXY ℓ m e).1 + d * (ehCanonicalXY ℓ m e).2) j k < P j ∧
        residueConst g N (P j) ((ehCanonicalXY ℓ m e).1 + d * (ehCanonicalXY ℓ m e).2) k
          * ainvssOf ((ehCanonicalXY ℓ m e).1 + d * (ehCanonicalXY ℓ m e).2) j k % (P j) = 1)
    (heps : (numP * bits) * modDev N (∏ i : Fin numP, P i.val) 0 + (numP * bits) * 2 ^ t ≤ N * eps)
    (hfitI : ∀ e, EHCfsTarget.ehCfsTarget g h N (ehCanonicalXY ℓ m e).1 (ehCanonicalXY ℓ m e).2 + W ≤ N)
    (hfitA : ∀ e, gidney_target_val (accBits + 1)
        (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t)
          (selectTruncSeedInput accBits w bits numWin numP ((ℓ + m) + ℓ)
            ((ehCanonicalXY ℓ m e).1 + 2 ^ (ℓ + m) * (ehCanonicalXY ℓ m e).2) 0)) * 2 ^ t + W ≤ N)
    (hdistW : ∀ e, Nat.dist (EHCfsTarget.ehCfsTarget g h N (ehCanonicalXY ℓ m e).1 (ehCanonicalXY ℓ m e).2)
        (gidney_target_val (accBits + 1)
          (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t)
            (selectTruncSeedInput accBits w bits numWin numP ((ℓ + m) + ℓ)
              ((ehCanonicalXY ℓ m e).1 + 2 ^ (ℓ + m) * (ehCanonicalXY ℓ m e).2) 0)) * 2 ^ t) ≤ W)
    (hnw : ∀ e, Nat.dist (EHCfsTarget.ehCfsTarget g h N (ehCanonicalXY ℓ m e).1 (ehCanonicalXY ℓ m e).2)
        (gidney_target_val (accBits + 1)
          (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t)
            (selectTruncSeedInput accBits w bits numWin numP ((ℓ + m) + ℓ)
              ((ehCanonicalXY ℓ m e).1 + 2 ^ (ℓ + m) * (ehCanonicalXY ℓ m e).2) 0)) * 2 ^ t)
      ≤ modDev N (EHCfsTarget.ehCfsTarget g h N (ehCanonicalXY ℓ m e).1 (ehCanonicalXY ℓ m e).2)
        (gidney_target_val (accBits + 1)
          (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t)
            (selectTruncSeedInput accBits w bits numWin numP ((ℓ + m) + ℓ)
              ((ehCanonicalXY ℓ m e).1 + 2 ^ (ℓ + m) * (ehCanonicalXY ℓ m e).2) 0)) * 2 ^ t)) :
    1 - (ehGlobalOverlapGen N (2 ^ (ℓ + m) * 2 ^ ℓ)
        (fun e => EHCfsTarget.ehCfsTarget g h N (ehCanonicalXY ℓ m e).1 (ehCanonicalXY ℓ m e).2)
        (fun e => gidney_target_val (accBits + 1)
          (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t)
            (selectTruncSeedInput accBits w bits numWin numP ((ℓ + m) + ℓ)
              ((ehCanonicalXY ℓ m e).1 + 2 ^ (ℓ + m) * (ehCanonicalXY ℓ m e).2) 0)) * 2 ^ t) W).re
        / ((2 ^ (ℓ + m) * 2 ^ ℓ : ℕ) : ℝ)
      ≤ (eps : ℝ) / S :=
  ehWeldedLinearDeficit_le P ainvssOf numP w bits numWin g h N ℓ m dbits d M accBits t
    (2 ^ (ℓ + m) * 2 ^ ℓ) (ehCanonicalXY ℓ m) W S eps hnumP hw hbits haccBits h2t hQfit hNge hMge hco hL
    h_pow hd hnx hdny hS (by positivity) hmask
    (fun e => Nat.mod_lt _ (by positivity)) (fun e => Nat.div_lt_of_lt_mul e.isLt) hP heps hfitI hfitA
    hdistW hnw

/-! ## §4. Leg B (ideal Born = Lemma 7) — the deferred Gauss-sum, carried as a TRUE premise. -/

/-- **Leg B premise (ideal Born = Ekerå–Håstad Lemma 7) — the real remaining semantic gap.**  The IDEAL
    (unmasked, exact-target `ehCfsTarget = g^{x+d·y}%N`, `s=0`) two-register Born good-pair probability equals
    `ehPlusLemma7Expr` — the `e = x + d·y` fibre rewrite of 1702.00249 §§453–671.  ⚠ CARRIED as a TRUE
    premise on an ARBITRARY `idealGoodProb : ℝ`; NOT yet a concrete Born-marginal theorem.

    ★ SUPERSEDED for the floor: the DIRECT-PLUS main-line
    (`EHDirectPlusNoWrapReindex.ehWeldedEHConditionalSuccess_directPlusGroupLegB`) REPLACES this free-`idealGoodProb`
    route with a CONCRETE ideal Born whose `≥ 1/8` floor is PROVEN through the sibling GE2021 stack under
    `EHNoWrap`, with NO convention bridge.  (The former legacy MINUS-convention Born-mass route in
    `EHIdealBornFloorBridge` — an ideal group/composed-circuit floor plus a plus/minus convention-bridge premise —
    has been DELETED; only its predicate-reflection block survives there.)  This `IdealBornEqLemma7Expr` (equality
    to `ehPlusLemma7Expr`) is kept only for the exact-equality route (the ~600-line Gauss-sum), which is NOT
    needed if a floor suffices.

    CLOSURE ROADMAP (scoped, KERNEL-VERIFIED reuse targets — for the next round):
      • The sibling `FormalRV.Audit.GidneyEkera2021` stack (kernel-clean) supplies the ideal two-register Born
        marginal `= groupFibreSum` (`EHComposedCircuitWeld.ehComposedCircuit_control_marginal_eq_groupFibreSum`,
        via the proven QFT engine `prob_partial_meas_twoRegQFTMeasState`).  Its `groupFibreSum = ehCircuitMeasProb`
        residue→phase identity is ITSELF OPEN (`faithfulEHMeasurementWeld_of_fibre`'s `hfibre`, flagged "must NOT
        be faked") — but the FLOOR route BYPASSES it: `GroupDominatesEhProb_of_noWrap` (VERIFIED `#verify_clean`,
        `EHNoWrapReindex`) → `GoodGroupFibreSumBound_of_domination` (`#verify_clean`) gives the floor under the
        NAMED `EHNoWrap` hypothesis.  `ehProb` there = `ehPlusLemma7Expr` modulo the plus/minus fibre convention.
      • So a CONCRETE `ehIdealGoodPairProbPlusBorn` with a PROVEN floor IS reachable by SOUND reuse.  The residual
        (all EXPLICIT, provable — NOT to be wired by assertion) is: (i) construct an `EHWeldSetting` from CFS
        `(g, y_inv=(g^d)⁻¹, N, ℓ, m, d, r, bits)`; (ii) plus↔minus convention bridge (`ehModexpGroupTarget =
        g^{x−d·y}` mod r vs `ehCfsTarget = g^{x+d·y}`; `EHPlusConvention`); (iii) event-shape bridge
        (`goodOutcomes`/`kPair` ⇄ `EHGoodPairPlus`); (iv) carry `EHNoWrap`.  These are multi-step and
        error-prone across a live branch, so they are DEFERRED (not rushed into a possibly-wrong weld), with the
        EXACT `= ehPlusLemma7Expr` equality (the ~600-line residue↔centered-phase Gauss-sum) genuinely absent
        (only `≥` domination exists).  Improvement over the frozen `WeldedPlusFibreExpr` (MASKED circuit, wrong
        shape): on the IDEAL state the target is TRUE, so only the bridges + Fourier algebra remain. -/
def IdealBornEqLemma7Expr (idealGoodProb : ℝ) (ℓ m d : ℕ) (c : ℤ) : Prop :=
  idealGoodProb = ehPlusLemma7Expr ℓ m d c

/-- Under the Leg B premise, the ideal good-pair probability inherits the Ekerå–Håstad floor
    `≥ 2^{-(ℓ+m+2)}` (via `ehPlusLemma7Expr_lower` = `ekera_lemma7_unconditional_plus`). -/
theorem IdealBornEqLemma7Expr.floor {idealGoodProb : ℝ} {ℓ m d : ℕ} {c : ℤ}
    (h : IdealBornEqLemma7Expr idealGoodProb ℓ m d c)
    (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hdlt : d < 2 ^ m) (hc : |c| ≤ 2 ^ (m - 2)) :
    (2 : ℝ) ^ (-(ℓ + m + 2 : ℤ)) ≤ idealGoodProb := by
  rw [h]; exact ehPlusLemma7Expr_lower ℓ m d hℓ hm hdlt c hc

/-! ## §5. The success theorems: the A2/smallness wrapper, and the LOAD-BEARING state-overlap theorem. -/

/-- **⚠ A2/SMALLNESS WRAPPER — does NOT consume Leg A.**  This theorem gives the degraded floor
    `(1 − 2√ε)·2^{-(ℓ+m+2)} ≤ ehWeldedGoodPairProbPlus` from the EMPIRICAL `WeldedGidneyAssumption2Plus`
    (degradation) + `WeldedDeviantUpperBound` (`∀S>0, pDeviant ≤ S+ε/S` → `.to_smallness` → `≤2√ε`).  It is a
    thin re-export of `ehWeldedGoodPairProbPlus_ge_of_smallness`; it does NOT reference the proven state
    infidelity `ehGlobalMaskedInfidelity_sq_le`/`ehWeldedLinearDeficit_le` — the `ε` here is an abstract
    parameter.  For the theorem that genuinely CONSUMES the welded Leg A deficit, use
    `ehWeldedEHConditionalSuccess_of_stateOverlap`. -/
theorem ehWeldedEHSuccess_of_A2_smallness (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hdlt : d < 2 ^ m)
    (W : ℕ) (c : ℤ) (hc : |c| ≤ 2 ^ (m - 2)) (pDeviant ε : ℝ) (hε : 0 < ε)
    (hA2 : WeldedGidneyAssumption2Plus P ainvssOf numP w bits numWin g N ℓ m d M accBits t W c pDeviant)
    (hub : WeldedDeviantUpperBound pDeviant ε) :
    (1 - 2 * Real.sqrt ε) * (2 : ℝ) ^ (-(ℓ + m + 2 : ℤ))
      ≤ ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t
          (ehUniformAmp ℓ m) W :=
  ehWeldedGoodPairProbPlus_ge_of_smallness P ainvssOf numP w bits numWin g N ℓ m d M accBits t hℓ hm hdlt
    W c hc pDeviant ε hA2 (hub.to_smallness hε)

/-- **Gidney Assumption 2, in the STATE-INFIDELITY form (empirical).**  The deviant-run probability is at
    most the mask proportion `Sprop` plus the state-overlap infidelity `deficit` (`= 1 − Re⟨ψ₁|ψ̃₁⟩/M`).
    This is Gidney's empirical modeling assumption (main.tex ~785) written to CONSUME Leg A's deficit — so
    that the proven `ehWeldedLinearDeficit_le` becomes load-bearing.  NOT a Lean theorem. -/
def WeldedMaskingA2 (pDeviant Sprop deficit : ℝ) : Prop := pDeviant ≤ Sprop + deficit

/-- **★★ WELDED EH CONDITIONAL SUCCESS — Leg A load-bearing, two items CARRIED.**  ⚠ NOT full semantic
    success.  The ACTUAL welded good-pair probability is at least `(1 − (Sprop + ε/S))·2^{-(ℓ+m+2)}`,
    assembled from:

    • **Leg A (PROVED, welded)** — `hDeficit : deficit ≤ εS` is discharged by `ehWeldedLinearDeficit_le`
      (`deficit := 1 − Re⟨ψ₁|ψ̃₁⟩/M` on the actual `selectTruncEHModexpOf` gate, `εS := ε/S`).  LOAD-BEARING.
    • **Assumption 2 (EMPIRICAL, CARRIED)** — `hA2 : WeldedMaskingA2 pDeviant Sprop deficit` (`pDeviant ≤
      Sprop + deficit`) and `hdeg` (the ideal-to-actual event degradation) — Gidney's modeling assumption in
      event-probability form; NOT proved.
    • **Leg B (CARRIED, the real gap)** — `hbornB : IdealBornEqLemma7Expr idealGoodProb …` with an ARBITRARY
      `idealGoodProb : ℝ`; the concrete ideal Born = `ehPlusLemma7Expr` is NOT yet proved.

    Because `hdeg` and the arbitrary `idealGoodProb` are carried, this is a CONDITIONAL theorem — the honest
    reading is "IF the ideal Born = Lemma 7 (Leg B) AND the empirical event degradation holds (Assumption 2),
    THEN the welded floor holds".  Do NOT cite it as closed success.  (At `Sprop = √ε`, `Sprop+ε/S = 2√ε`.) -/
theorem ehWeldedEHConditionalSuccess_of_stateOverlap (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hdlt : d < 2 ^ m)
    (W : ℕ) (c : ℤ) (hc : |c| ≤ 2 ^ (m - 2)) (pDeviant Sprop deficit εS idealGoodProb : ℝ)
    (hbornB : IdealBornEqLemma7Expr idealGoodProb ℓ m d c)
    (hDeficit : deficit ≤ εS)
    (hA2 : WeldedMaskingA2 pDeviant Sprop deficit)
    (hdeg : (1 - pDeviant) * idealGoodProb
      ≤ ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W)
    (_hSprop : 0 ≤ Sprop) (_hεS : 0 ≤ εS) (hsum_le : Sprop + εS ≤ 1) :
    (1 - (Sprop + εS)) * (2 : ℝ) ^ (-(ℓ + m + 2 : ℤ))
      ≤ ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t
          (ehUniformAmp ℓ m) W := by
  have hpD : pDeviant ≤ Sprop + εS := le_trans hA2 (by linarith [hDeficit])
  have hfloor : (2 : ℝ) ^ (-(ℓ + m + 2 : ℤ)) ≤ idealGoodProb := hbornB.floor hℓ hm hdlt hc
  have hfloor_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (-(ℓ + m + 2 : ℤ)) := by positivity
  have h1 : (1 - (Sprop + εS)) * (2 : ℝ) ^ (-(ℓ + m + 2 : ℤ)) ≤ (1 - pDeviant) * idealGoodProb :=
    mul_le_mul (by linarith [hpD]) hfloor hfloor_nonneg (by linarith [hpD, hsum_le])
  exact le_trans h1 hdeg

#verify_clean ehGlobalOverlap_re_eq
#verify_clean ehPerE_fidelity_ge
#verify_clean ehGlobalMaskedInfidelity_sq_le
#verify_clean winFin_inter_card_dist
#verify_clean masked_amplitude_identity_dist
#verify_clean ehGlobalOverlapGen_re_eq
#verify_clean ehGlobalLinearDeficit_le
#verify_clean ehWeldedGateOffset_le
#verify_clean ehWeldedLinearDeficit_le
#verify_clean ehCanonicalXY_recompose
#verify_clean ehCanonicalXY_injective
#verify_clean ehCanonicalXY_surjective
#verify_clean ehWeldedLinearDeficit_canonical
#verify_clean IdealBornEqLemma7Expr.floor
#verify_clean ehWeldedEHSuccess_of_A2_smallness
#verify_clean ehWeldedEHConditionalSuccess_of_stateOverlap

end FormalRV.CFS

#verify_clean FormalRV.CFS.ehCanonicalXY_fst_lt
#verify_clean FormalRV.CFS.ehCanonicalXY_snd_lt
#verify_clean FormalRV.CFS.IdealBornEqLemma7Expr
