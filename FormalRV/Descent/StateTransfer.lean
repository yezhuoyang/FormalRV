/-
  FormalRV.Descent.StateTransfer — M1: the STATE-LEVEL success transfer.
  ════════════════════════════════════════════════════════════════════════════

  ## Why this module exists

  `FormalRV.SQIRPort.probability_of_success a r N m n anc f`
  (`Shor/MainAlgorithm/QuantumAndContinuedFractions/ShorStatesAndHeadlineStatements.lean:81`)
  varies ONLY in the oracle family `f`.  The QPE skeleton — including the inverse QFT — is
  baked into `Shor_final_state m n anc f = uc_eval (QPE_var_lsb m (n+anc) f) …`.  Consequently
  there was **no way even to STATE** a success bound for a program whose *skeleton* has been
  changed by compilation (e.g. whose exact IQFT has been replaced by a banded/Clifford+T one).

  Every theorem in `FormalRV/Shor/ApproxTransfer.lean` inherits that limitation: all four
  transfer theorems there quantify over `f₁ f₂ : Nat → BaseUCom (n + anc)`.  But their PROOFS
  do not: each one opens with `set s₁ := Shor_final_state m n anc f₁` and never mentions the
  oracle family again.  `ApproxTransfer` is a state-level file wearing an oracle-family costume.

  This module takes the costume off.  It introduces

      probSuccessOfState (a r N m) (Θ : QState full_dim)

  and re-proves the transfer chain about an ARBITRARY final state `Θ`, with the single
  Shor-specific ingredient of the old proofs — `hdvd : 2^m ∣ full_dim` — promoted from a
  `have` to a hypothesis.  Note that `n` and `anc` DROP OUT ENTIRELY: they entered
  `probability_of_success` only through the dimension of `Shor_final_state`.  That is precisely
  what makes a compiled-skeleton bound statable.

  ## What is proved

  §0  `probSuccessOfState`, `probSuccessOfState_nonneg`
      `probability_of_success_eq_probSuccessOfState` — the collapse, **by `rfl`**.
  §1  `probSuccessOfState_transfer_normSqDist`  (Lipschitz constant 1, no normalization hyp)
      `probSuccessOfState_transfer_ampDist`     (constant 1)
      `probSuccessOfState_transfer_l2`          (constant **2**, normalized states)
      `state_transfer_compose`                  (M1 capstone: `P(comp) ≥ P₀ − 2ε`)
  §2  Strict-generalization check: all four `ApproxTransfer` originals re-derived as
      one-line corollaries (`*_via_state`).
  §3  Reusable ℓ² geometry the downstream milestones need and the repo lacked:
      `l2dist_comm`, `l2dist_triangle`, `l2dist_le_add_l2norm`, `sqrt_sum_sq_mono`.
  §4  The duplication unifiers `l2norm = pmNorm`, `l2dist = pmDist`.
  §5  A concrete non-degenerate witness.

  ## Reuse ledger (nothing here is developed that already existed)

  * `normSqDist` / `ampDist` / `l2norm` / `l2dist` — NOT redefined; taken from
    `Shor/ApproxTransfer.lean:116, :246, :291, :295`.
  * `prob_partial_meas_basis_sub_abs_le` (`ApproxTransfer.lean:126`), `sum_jointIdx_eq`
    (`:153`), `jointIdx` (`:67`), `r_found_nonneg`/`r_found_le_one` (`:172`/`:175`),
    `normSqDist_le_ampDist` (`:253`), `ampDist_le_l2` (`:306`), `l2dist_nonneg` (`:301`),
    `sqrt_sum_add_sq_le` (`:280`) — all already state-level; consumed verbatim, never reproved.
  * `shor_dvd` (`Shor/Approx/SuccessStable.lean:22`) — the `2^m ∣ 2^m·2^n·2^anc` fact, reused
    rather than re-inlined (`ApproxTransfer.lean:193` inlines it; so do
    `CosetMarginalShorBound.lean:140` and `SuccessStable.lean:22` — three copies existed).
  * `pmNorm` / `pmDist` (`Shor/Approx/GracefulDegradation.lean:28`/`:33`) — the repo's OTHER
    ℓ² layer, unified with `ApproxTransfer`'s in §4 instead of forked a third time.

  ## Which bound this ports, and which it deliberately does NOT

  The repo contains a competing, strictly WORSE success-stability bound:
  `FormalRV.Shor.Approx.probability_of_success_stable` (`Shor/Approx/SuccessStable.lean:28`)
  concludes `|ΔP| ≤ 2^m · (2δ)`, a factor `2^m` worse, because it applies the per-outcome
  2-Lipschitz bound `2^m` times instead of reindexing the joint index once.  At RSA scale
  `2^m ≈ N²`, so that bound is worthless.  **This module ports `ApproxTransfer`'s constant-2
  chain, which reindexes via `sum_jointIdx_eq`, and never routes through `SuccessStable`.**

  ═══════════════════════════════════════════════════════════════════════════
  ## HONEST SCOPE — what this module does NOT prove
  ═══════════════════════════════════════════════════════════════════════════

  1. **The normalization hypotheses are CARRIED, not DISCHARGED.**  `probSuccessOfState_transfer_l2`
     and `state_transfer_compose` take `l2norm Θ ≤ 1` as hypotheses.  Nothing here — and,
     as of this writing, nothing anywhere in the repo — proves
     `l2norm (Shor_final_state m n anc f) ≤ 1`.  Every occurrence of that predicate in the
     tree is a hypothesis, never a conclusion.  The missing link is
     `UCom.WellTyped (m + (n + anc)) (QPE_var_lsb m (n + anc) f)`, which does not exist:
     `controlled_powers` has no well-typedness lemma.  Budget it; it is not free.

  2. **`n = 0` is a real degeneracy for CONSUMERS (not for the theorems here).**  At `n = 0`,
     `basis_vector (2^0) 1 = 0`, so `Shor_initial_state m 0 anc` is the ZERO vector and
     `l2norm ≤ 1` is satisfied vacuously.  The theorems in this module never mention `n`, so
     they are unaffected — but any future lemma that DISCHARGES hypothesis (1) must carry
     `0 < n`.  Flagged here so the next milestone does not silently admit it.

  3. **No operator-norm bound is consumed or produced.**  Connecting a circuit-level
     `‖uc_eval U − uc_eval V‖` bound (e.g. `Descent/LayerWeld.lean:280`) to the `l2dist`
     hypothesis of `state_transfer_compose` requires the operator-norm → state-distance
     bridge.  That is M2 and is NOT in this file.

  4. **No compiled state is constructed.**  This module makes a compiled-skeleton bound
     *statable*.  It does not exhibit a compiled QFT, does not bound its distance to the ideal
     QFT, and does not instantiate `state_transfer_compose` at any circuit whatsoever.

  5. **Nothing here says the resulting bound is POSITIVE.**  `state_transfer_compose` concludes
     `P ≥ P₀ − 2ε` for whatever `ε` it is handed; at the Clifford+T band the honest `ε` makes
     that quantity negative.  Establishing the sign — in either direction — is M4/M5.

  6. **The §5 witness proves joint satisfiability, not usefulness.**  It exhibits two distinct
     UNIT states at POSITIVE `l2dist` (so neither the zero-state nor the `ε = 0` degeneracy
     applies) and shows the conclusion fires.  It does NOT show `P₀ − 2ε > 0` for any Shor
     instance; at `ε = √2` it certainly is not.

  Kernel-clean: no `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Shor.ApproxTransfer
import FormalRV.Shor.Approx.SuccessStable
import FormalRV.Verifier.ProofGate

namespace FormalRV.Descent.StateTransfer

open FormalRV.SQIRPort
open FormalRV.SQIRPort.ApproxTransfer

/-! ## §0. The state-level success functional. -/

/-- **M1 — the success probability as a functional of the FINAL STATE alone.**

    `probability_of_success a r N m n anc f` sums the `{0,1}` indicator `r_found` against the
    first-register Born probabilities of `Shor_final_state m n anc f`.  Only the state is used.
    This definition takes that state as an argument, so the quantity can be spoken about for a
    final state produced by ANY circuit — in particular one whose inverse-QFT skeleton has been
    replaced by a compiled approximation.

    `n` and `anc` are absent by design: they entered `probability_of_success` only through the
    dimension of the state, which is now the implicit `full_dim`.

    Shaped to match the existing density-level precedent
    `FormalRV.Shor.MeasuredQPE.successProbDensity` (`MeasuredQPE.lean:146`), which already uses
    the `{full_dim} (a r N m) (ρ)` argument order. -/
noncomputable def probSuccessOfState {full_dim : Nat} (a r N m : Nat)
    (Θ : QState full_dim) : ℝ :=
  ∑ x ∈ Finset.range (2 ^ m),
    r_found x m r a N * prob_partial_meas (basis_vector (2 ^ m) x) Θ

/-- **The collapse, and it is free.**  `probability_of_success` IS `probSuccessOfState` at the
    Shor final state — definitionally, closed by `rfl`.

    `probability_of_success` (`ShorStatesAndHeadlineStatements.lean:81`) is a plain
    `noncomputable def` whose body is literally this one with `Θ := Shor_final_state m n anc f`,
    so delta+beta at default transparency suffices.  Consequently §2's corollaries cost nothing
    and no downstream consumer of `ApproxTransfer` is disturbed: this is a strict generalization,
    not a fork.

    (Contrast the density-level analogue `MeasuredQPE.successProbDensity_shor`
    (`MeasuredQPE.lean:165`), which is NOT `rfl` — it needs `Finset.sum_congr` plus
    `partialMeasDensity_outer`.  The `rfl` here is a genuine structural advantage of the
    vector layer.) -/
theorem probability_of_success_eq_probSuccessOfState
    (a r N m n anc : Nat) (f : Nat → BaseUCom (n + anc)) :
    probability_of_success a r N m n anc f
      = probSuccessOfState a r N m (Shor_final_state m n anc f) := rfl

/-- The state-level success probability is nonnegative: `r_found ≥ 0` and Born probabilities
    are sums of `normSq`. -/
theorem probSuccessOfState_nonneg {full_dim : Nat} (a r N m : Nat) (Θ : QState full_dim) :
    0 ≤ probSuccessOfState a r N m Θ := by
  unfold probSuccessOfState
  refine Finset.sum_nonneg (fun x _ => mul_nonneg (r_found_nonneg x m r a N) ?_)
  unfold prob_partial_meas
  split
  · exact Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  · exact le_refl 0

/-! ## §1. The transfer chain, at state level. -/

/-- **M1, distance level (`C = 1`).**  The state-level generalization of
    `FormalRV.SQIRPort.ApproxTransfer.prob_of_success_transfer_normSqDist`
    (`Shor/ApproxTransfer.lean:185`).

    The original's proof `set`s the two final states on its first two lines and never looks at
    the oracle families again; its single Shor-specific ingredient is the divisibility
    `2^m ∣ 2^m·2^n·2^anc` at `ApproxTransfer.lean:193`.  Here that becomes the hypothesis
    `hdvd`, and the rest of the proof (triangle inequality → `Fin.sum_univ_eq_sum_range` →
    drop the `{0,1}` indicator via `r_found_le_one` → `prob_partial_meas_basis_sub_abs_le` →
    reindex with `sum_jointIdx_eq`) is transplanted unchanged.

    **No normalization hypothesis is needed at this level.** -/
theorem probSuccessOfState_transfer_normSqDist {full_dim : Nat} (a r N m : Nat)
    (hdvd : (2 ^ m) ∣ full_dim) (Θ₁ Θ₂ : QState full_dim) :
    |probSuccessOfState a r N m Θ₁ - probSuccessOfState a r N m Θ₂|
      ≤ normSqDist Θ₁ Θ₂ := by
  -- expand the difference of the two success sums into one indexed difference
  have hdecomp : probSuccessOfState a r N m Θ₁ - probSuccessOfState a r N m Θ₂
      = ∑ x ∈ Finset.range (2 ^ m),
          r_found x m r a N *
            (prob_partial_meas (basis_vector (2 ^ m) x) Θ₁
              - prob_partial_meas (basis_vector (2 ^ m) x) Θ₂) := by
    unfold probSuccessOfState
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  rw [hdecomp]
  -- triangle inequality, then convert the range-sum into a Fin (2^m)-sum
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  rw [← Fin.sum_univ_eq_sum_range
    (fun x => |r_found x m r a N *
          (prob_partial_meas (basis_vector (2 ^ m) x) Θ₁
            - prob_partial_meas (basis_vector (2 ^ m) x) Θ₂)|) (2 ^ m)]
  -- per-outcome bound (dropping the {0,1} indicator `r_found ≤ 1`)
  refine le_trans (Finset.sum_le_sum (g := fun x : Fin (2 ^ m) =>
      ∑ y : Fin (full_dim / 2 ^ m),
        |Complex.normSq (Θ₁ (jointIdx hdvd x y) 0)
          - Complex.normSq (Θ₂ (jointIdx hdvd x y) 0)|) ?_) ?_
  · intro x _
    rw [abs_mul, abs_of_nonneg (r_found_nonneg x.val m r a N)]
    calc r_found x.val m r a N *
            |prob_partial_meas (basis_vector (2 ^ m) x.val) Θ₁
              - prob_partial_meas (basis_vector (2 ^ m) x.val) Θ₂|
        ≤ 1 * |prob_partial_meas (basis_vector (2 ^ m) x.val) Θ₁
              - prob_partial_meas (basis_vector (2 ^ m) x.val) Θ₂| :=
          mul_le_mul_of_nonneg_right (r_found_le_one _ _ _ _ _) (abs_nonneg _)
      _ = |prob_partial_meas (basis_vector (2 ^ m) x.val) Θ₁
              - prob_partial_meas (basis_vector (2 ^ m) x.val) Θ₂| := one_mul _
      _ ≤ _ := prob_partial_meas_basis_sub_abs_le Θ₁ Θ₂ x hdvd
  · -- reindex the double sum to the full register — exactly `normSqDist`
    rw [sum_jointIdx_eq hdvd
      (fun i => |Complex.normSq (Θ₁ i 0) - Complex.normSq (Θ₂ i 0)|)]
    rfl

/-- **M1, amplitude-difference level (`C = 1`).**  State-level generalization of
    `ApproxTransfer.prob_of_success_transfer_ampDist` (`Shor/ApproxTransfer.lean:259`).
    Like the original, pure composition: no proof content beyond
    `normSqDist_le_ampDist` (`ApproxTransfer.lean:253`), which was already state-level. -/
theorem probSuccessOfState_transfer_ampDist {full_dim : Nat} (a r N m : Nat)
    (hdvd : (2 ^ m) ∣ full_dim) (Θ₁ Θ₂ : QState full_dim) :
    |probSuccessOfState a r N m Θ₁ - probSuccessOfState a r N m Θ₂|
      ≤ ampDist Θ₁ Θ₂ :=
  le_trans (probSuccessOfState_transfer_normSqDist a r N m hdvd Θ₁ Θ₂)
    (normSqDist_le_ampDist _ _)

/-- **M1, ℓ² level (`C = 2`) — the headline.**  State-level generalization of
    `ApproxTransfer.prob_of_success_transfer_l2` (`Shor/ApproxTransfer.lean:320`).

    Constant **2**, not `2^m`: the proof reindexes the joint index once
    (`sum_jointIdx_eq`) rather than bounding each of the `2^m` outcomes separately.  This is
    the whole reason downstream milestones must route here and not through
    `Shor.Approx.probability_of_success_stable`.

    Reuses `ampDist_le_l2` (`ApproxTransfer.lean:306`) and `l2dist_nonneg` (`:301`) verbatim. -/
theorem probSuccessOfState_transfer_l2 {full_dim : Nat} (a r N m : Nat)
    (hdvd : (2 ^ m) ∣ full_dim) (Θ₁ Θ₂ : QState full_dim)
    (h₁ : l2norm Θ₁ ≤ 1) (h₂ : l2norm Θ₂ ≤ 1) :
    |probSuccessOfState a r N m Θ₁ - probSuccessOfState a r N m Θ₂|
      ≤ 2 * l2dist Θ₁ Θ₂ := by
  refine le_trans (probSuccessOfState_transfer_ampDist a r N m hdvd Θ₁ Θ₂) ?_
  refine le_trans (ampDist_le_l2 Θ₁ Θ₂) ?_
  apply mul_le_mul_of_nonneg_right _ (l2dist_nonneg Θ₁ Θ₂)
  linarith [h₁, h₂]

/-- **M1 CAPSTONE — state-level success transfer.**  State-level generalization of
    `ApproxTransfer.aqft_transfer_compose` (`Shor/ApproxTransfer.lean:349`).

    If the ideal final state achieves success probability at least `P₀`, and the COMPILED final
    state is within ℓ²-distance `ε` of it (both normalized), then the compiled state achieves at
    least `P₀ − 2ε`.

    Crucially — and this is the entire point of M1 — `Θ_comp` and `Θ_ideal` are ARBITRARY states
    of a common dimension.  They need not arise from the same circuit skeleton, so this CAN be
    instantiated at a program whose inverse QFT was replaced by a banded/Clifford+T compilation.
    The oracle-family-indexed original cannot.

    **HONEST SCOPE for this theorem specifically:** it is a pure Lipschitz statement.  It says
    nothing about whether `P₀ − 2ε` is positive; supplying an `ε` small enough for that is a
    separate obligation (M2 provides the operator-norm route to an `ε`; M4/M5 decide the sign). -/
theorem state_transfer_compose {full_dim : Nat} (a r N m : Nat)
    (hdvd : (2 ^ m) ∣ full_dim) (Θ_comp Θ_ideal : QState full_dim) (P₀ ε : ℝ)
    (h_ideal : probSuccessOfState a r N m Θ_ideal ≥ P₀)
    (h_norm_comp : l2norm Θ_comp ≤ 1)
    (h_norm_ideal : l2norm Θ_ideal ≤ 1)
    (h_close : l2dist Θ_comp Θ_ideal ≤ ε) :
    probSuccessOfState a r N m Θ_comp ≥ P₀ - 2 * ε := by
  have htrans := probSuccessOfState_transfer_l2 a r N m hdvd
    Θ_comp Θ_ideal h_norm_comp h_norm_ideal
  have hle : |probSuccessOfState a r N m Θ_comp
        - probSuccessOfState a r N m Θ_ideal| ≤ 2 * ε := by
    refine le_trans htrans ?_
    linarith [h_close]
  have hsub := abs_le.mp hle
  linarith [hsub.1, h_ideal]

/-! ## §2. Strict generalization: the four `ApproxTransfer` originals as corollaries.

    Each of these has the SAME statement as the corresponding theorem in
    `FormalRV/Shor/ApproxTransfer.lean`, but is derived from the state-level version above
    via `probability_of_success_eq_probSuccessOfState` (`rfl`) plus
    `FormalRV.Shor.Approx.shor_dvd` (`Shor/Approx/SuccessStable.lean:22`).

    This is the evidence that §1 is a strict GENERALIZATION and not a FORK: nothing was lost.
    `ApproxTransfer.lean` itself is untouched (this module owns no other file), so both
    spellings coexist and the originals keep their existing consumers. -/

/-- `ApproxTransfer.prob_of_success_transfer_normSqDist` (`:185`), re-derived. -/
theorem prob_of_success_transfer_normSqDist_via_state
    (a r N m n anc : Nat) (f₁ f₂ : Nat → BaseUCom (n + anc)) :
    |probability_of_success a r N m n anc f₁
        - probability_of_success a r N m n anc f₂|
      ≤ normSqDist (Shor_final_state m n anc f₁) (Shor_final_state m n anc f₂) :=
  probSuccessOfState_transfer_normSqDist a r N m (FormalRV.Shor.Approx.shor_dvd m n anc) _ _

/-- `ApproxTransfer.prob_of_success_transfer_ampDist` (`:259`), re-derived. -/
theorem prob_of_success_transfer_ampDist_via_state
    (a r N m n anc : Nat) (f₁ f₂ : Nat → BaseUCom (n + anc)) :
    |probability_of_success a r N m n anc f₁
        - probability_of_success a r N m n anc f₂|
      ≤ ampDist (Shor_final_state m n anc f₁) (Shor_final_state m n anc f₂) :=
  probSuccessOfState_transfer_ampDist a r N m (FormalRV.Shor.Approx.shor_dvd m n anc) _ _

/-- `ApproxTransfer.prob_of_success_transfer_l2` (`:320`), re-derived. -/
theorem prob_of_success_transfer_l2_via_state
    (a r N m n anc : Nat) (f₁ f₂ : Nat → BaseUCom (n + anc))
    (h₁ : l2norm (Shor_final_state m n anc f₁) ≤ 1)
    (h₂ : l2norm (Shor_final_state m n anc f₂) ≤ 1) :
    |probability_of_success a r N m n anc f₁
        - probability_of_success a r N m n anc f₂|
      ≤ 2 * l2dist (Shor_final_state m n anc f₁) (Shor_final_state m n anc f₂) :=
  probSuccessOfState_transfer_l2 a r N m (FormalRV.Shor.Approx.shor_dvd m n anc) _ _ h₁ h₂

/-- `ApproxTransfer.aqft_transfer_compose` (`:349`), re-derived. -/
theorem aqft_transfer_compose_via_state
    (a r N m n anc : Nat) (f_ideal f_compiled : Nat → BaseUCom (n + anc)) (P_ideal ε : ℝ)
    (h_ideal : probability_of_success a r N m n anc f_ideal ≥ P_ideal)
    (h_norm_ideal : l2norm (Shor_final_state m n anc f_ideal) ≤ 1)
    (h_norm_comp : l2norm (Shor_final_state m n anc f_compiled) ≤ 1)
    (h_close : l2dist (Shor_final_state m n anc f_compiled)
                      (Shor_final_state m n anc f_ideal) ≤ ε) :
    probability_of_success a r N m n anc f_compiled ≥ P_ideal - 2 * ε :=
  state_transfer_compose a r N m (FormalRV.Shor.Approx.shor_dvd m n anc) _ _ P_ideal ε
    h_ideal h_norm_comp h_norm_ideal h_close

/-! ## §3. Reusable ℓ² geometry.

    The repo has NO `l2dist_triangle` (checked); downstream milestones that telescope a
    multi-stage compilation in `l2dist` need one.  `sqrt_sum_add_sq_le`
    (`ApproxTransfer.lean:280`, discrete Minkowski) is most of it and is reused here rather
    than reproved. -/

/-- Monotonicity of `√(∑ ·²)` under a pointwise bound between nonnegative sequences.
    The workhorse for the two Minkowski corollaries below. -/
theorem sqrt_sum_sq_mono {dim : Nat} (f g : Fin dim → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) :
    Real.sqrt (∑ i, f i ^ 2) ≤ Real.sqrt (∑ i, g i ^ 2) := by
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum (fun i _ => by
    have := hf i; have := hfg i; nlinarith)

/-- `l2dist` is symmetric. -/
theorem l2dist_comm {dim : Nat} (s₁ s₂ : QState dim) :
    l2dist s₁ s₂ = l2dist s₂ s₁ := by
  unfold l2dist; congr 1
  exact Finset.sum_congr rfl (fun i _ => by rw [norm_sub_rev])

/-- **Triangle inequality for `l2dist`.**  Needed by any milestone that composes a compilation
    stagewise (ideal → intermediate → compiled).  Proved from the pointwise triangle inequality
    plus `ApproxTransfer.sqrt_sum_add_sq_le` (discrete Minkowski, `:280`). -/
theorem l2dist_triangle {dim : Nat} (s₁ s₂ s₃ : QState dim) :
    l2dist s₁ s₃ ≤ l2dist s₁ s₂ + l2dist s₂ s₃ := by
  refine le_trans (sqrt_sum_sq_mono (fun i => ‖s₁ i 0 - s₃ i 0‖)
      (fun i => ‖s₁ i 0 - s₂ i 0‖ + ‖s₂ i 0 - s₃ i 0‖)
      (fun i => norm_nonneg _) (fun i => ?_)) ?_
  · show ‖s₁ i 0 - s₃ i 0‖ ≤ ‖s₁ i 0 - s₂ i 0‖ + ‖s₂ i 0 - s₃ i 0‖
    have h : s₁ i 0 - s₃ i 0 = (s₁ i 0 - s₂ i 0) + (s₂ i 0 - s₃ i 0) := by ring
    rw [h]; exact norm_add_le _ _
  · exact sqrt_sum_add_sq_le _ _ (fun i => norm_nonneg _) (fun i => norm_nonneg _)

/-- `l2dist s₁ s₂ ≤ ‖s₁‖₂ + ‖s₂‖₂`.  In particular two normalized states are always within
    ℓ²-distance `2` — the trivial ceiling against which any claimed `ε` must be compared. -/
theorem l2dist_le_add_l2norm {dim : Nat} (s₁ s₂ : QState dim) :
    l2dist s₁ s₂ ≤ l2norm s₁ + l2norm s₂ := by
  refine le_trans (sqrt_sum_sq_mono (fun i => ‖s₁ i 0 - s₂ i 0‖)
      (fun i => ‖s₁ i 0‖ + ‖s₂ i 0‖)
      (fun i => norm_nonneg _) (fun i => ?_)) ?_
  · show ‖s₁ i 0 - s₂ i 0‖ ≤ ‖s₁ i 0‖ + ‖s₂ i 0‖
    exact norm_sub_le _ _
  · exact sqrt_sum_add_sq_le _ _ (fun i => norm_nonneg _) (fun i => norm_nonneg _)

/-! ## §4. Unifying the repo's TWO ℓ² layers.

    `ApproxTransfer.l2norm`/`l2dist` (`:291`/`:295`) and
    `Shor.Approx.pmNorm`/`pmDist` (`GracefulDegradation.lean:28`/`:33`) are the same objects
    written with `‖·‖^2` versus `Complex.normSq`.  They are propositionally equal but NOT
    definitionally so.  `pmNorm`/`pmDist` are the ones the live GE2021 deviation thread uses
    (15+ modules); `l2norm`/`l2dist` had ZERO consumers outside `ApproxTransfer.lean` before
    this module.  These two lemmas stop the layers diverging further and let a bound proved in
    either spelling feed `state_transfer_compose`. -/

/-- `ApproxTransfer.l2norm` = `Shor.Approx.pmNorm`. -/
theorem l2norm_eq_pmNorm {d : Nat} (s : QState d) :
    l2norm s = FormalRV.Shor.Approx.pmNorm s := by
  unfold l2norm FormalRV.Shor.Approx.pmNorm; congr 1
  exact Finset.sum_congr rfl (fun i _ => (Complex.normSq_eq_norm_sq _).symm)

/-- `ApproxTransfer.l2dist` = `Shor.Approx.pmDist`. -/
theorem l2dist_eq_pmDist {d : Nat} (s₁ s₂ : QState d) :
    l2dist s₁ s₂ = FormalRV.Shor.Approx.pmDist s₁ s₂ := by
  unfold l2dist FormalRV.Shor.Approx.pmDist; congr 1
  exact Finset.sum_congr rfl (fun i _ => (Complex.normSq_eq_norm_sq _).symm)

/-- `state_transfer_compose` restated against the `pmDist`/`pmNorm` spelling, so a deviation
    bound proved in the GE2021 thread's vocabulary plugs in directly. -/
theorem state_transfer_compose_pm {full_dim : Nat} (a r N m : Nat)
    (hdvd : (2 ^ m) ∣ full_dim) (Θ_comp Θ_ideal : QState full_dim) (P₀ ε : ℝ)
    (h_ideal : probSuccessOfState a r N m Θ_ideal ≥ P₀)
    (h_norm_comp : FormalRV.Shor.Approx.pmNorm Θ_comp ≤ 1)
    (h_norm_ideal : FormalRV.Shor.Approx.pmNorm Θ_ideal ≤ 1)
    (h_close : FormalRV.Shor.Approx.pmDist Θ_comp Θ_ideal ≤ ε) :
    probSuccessOfState a r N m Θ_comp ≥ P₀ - 2 * ε :=
  state_transfer_compose a r N m hdvd Θ_comp Θ_ideal P₀ ε h_ideal
    (by rw [l2norm_eq_pmNorm]; exact h_norm_comp)
    (by rw [l2norm_eq_pmNorm]; exact h_norm_ideal)
    (by rw [l2dist_eq_pmDist]; exact h_close)

/-! ## §5. Non-degeneracy witness.

    Per the repo rule that an axiom-clean theorem with jointly unsatisfiable hypotheses is a
    FAILURE, this section exhibits a concrete instance of `state_transfer_compose`'s hypotheses.

    The two degeneracies worth excluding are:
      (a) the ZERO state — `l2norm 0 = 0 ≤ 1` holds vacuously, and at `n = 0` the Shor initial
          state IS zero (see HONEST SCOPE item 2);
      (b) `ε = 0` — i.e. the theorem firing only when the two states coincide, which is the
          degeneracy that makes `PPM/PPMShorMaster.ppm_shor_pipeline_master`'s witness weak.

    The witness below defeats both: both states are UNIT vectors and their distance is `√2 > 0`.
    It does NOT claim the resulting bound is positive — see HONEST SCOPE item 6. -/

/-- Witness state A: `|0⟩` on an 8-dimensional register (`m = 1` phase wire, 4-dimensional
    unmeasured remainder — so `hdvd` is satisfied NON-trivially, quotient 4, not 1). -/
noncomputable def witnessIdeal : QState 8 := basis_vector 8 0

/-- Witness state B: `|3⟩`, distinct from `witnessIdeal`. -/
noncomputable def witnessComp : QState 8 := basis_vector 8 3

theorem witnessIdeal_l2norm : l2norm witnessIdeal = 1 := by
  unfold l2norm witnessIdeal
  rw [show (∑ i : Fin 8, ‖(basis_vector 8 0 : QState 8) i 0‖ ^ 2) = 1 by
    simp [basis_vector, FormalRV.Framework.basis_vector_apply, Fin.sum_univ_eight]]
  exact Real.sqrt_one

theorem witnessComp_l2norm : l2norm witnessComp = 1 := by
  unfold l2norm witnessComp
  rw [show (∑ i : Fin 8, ‖(basis_vector 8 3 : QState 8) i 0‖ ^ 2) = 1 by
    simp [basis_vector, FormalRV.Framework.basis_vector_apply, Fin.sum_univ_eight]]
  exact Real.sqrt_one

/-- The two witness states are at STRICTLY POSITIVE ℓ² distance — this is what rules out
    degeneracy (b). -/
theorem witness_l2dist : l2dist witnessComp witnessIdeal = Real.sqrt 2 := by
  unfold l2dist witnessComp witnessIdeal
  congr 1
  simp [basis_vector, FormalRV.Framework.basis_vector_apply, Fin.sum_univ_eight]
  norm_num

/-- **Joint non-degenerate satisfiability of `state_transfer_compose`.**

    At `m = 1`, `full_dim = 8`: two DISTINCT UNIT states (`l2norm = 1`, so neither is the zero
    state) at STRICTLY POSITIVE distance `ε = √2 > 0`, with all four hypotheses discharged and
    the conclusion firing for every `a r N` and every `P₀` the ideal state achieves. -/
theorem state_transfer_compose_witness :
    l2norm witnessComp = 1 ∧ l2norm witnessIdeal = 1 ∧
      l2dist witnessComp witnessIdeal = Real.sqrt 2 ∧ 0 < Real.sqrt 2 ∧
      ∀ (a r N : Nat) (P₀ : ℝ),
        probSuccessOfState a r N 1 witnessIdeal ≥ P₀ →
          probSuccessOfState a r N 1 witnessComp ≥ P₀ - 2 * Real.sqrt 2 := by
  refine ⟨witnessComp_l2norm, witnessIdeal_l2norm, witness_l2dist,
    Real.sqrt_pos.mpr (by norm_num), ?_⟩
  intro a r N P₀ h_ideal
  exact state_transfer_compose a r N 1 ⟨4, by norm_num⟩ witnessComp witnessIdeal
    P₀ (Real.sqrt 2) h_ideal
    (le_of_eq witnessComp_l2norm) (le_of_eq witnessIdeal_l2norm)
    (le_of_eq witness_l2dist)

/-! ## §6. Gates. -/

#verify_clean FormalRV.Descent.StateTransfer.probability_of_success_eq_probSuccessOfState
#verify_clean FormalRV.Descent.StateTransfer.probSuccessOfState_nonneg
#verify_clean FormalRV.Descent.StateTransfer.probSuccessOfState_transfer_normSqDist
#verify_clean FormalRV.Descent.StateTransfer.probSuccessOfState_transfer_ampDist
#verify_clean FormalRV.Descent.StateTransfer.probSuccessOfState_transfer_l2
#verify_clean FormalRV.Descent.StateTransfer.state_transfer_compose
#verify_clean FormalRV.Descent.StateTransfer.prob_of_success_transfer_normSqDist_via_state
#verify_clean FormalRV.Descent.StateTransfer.prob_of_success_transfer_ampDist_via_state
#verify_clean FormalRV.Descent.StateTransfer.prob_of_success_transfer_l2_via_state
#verify_clean FormalRV.Descent.StateTransfer.aqft_transfer_compose_via_state
#verify_clean FormalRV.Descent.StateTransfer.sqrt_sum_sq_mono
#verify_clean FormalRV.Descent.StateTransfer.l2dist_comm
#verify_clean FormalRV.Descent.StateTransfer.l2dist_triangle
#verify_clean FormalRV.Descent.StateTransfer.l2dist_le_add_l2norm
#verify_clean FormalRV.Descent.StateTransfer.l2norm_eq_pmNorm
#verify_clean FormalRV.Descent.StateTransfer.l2dist_eq_pmDist
#verify_clean FormalRV.Descent.StateTransfer.state_transfer_compose_pm
#verify_clean FormalRV.Descent.StateTransfer.witnessIdeal_l2norm
#verify_clean FormalRV.Descent.StateTransfer.witnessComp_l2norm
#verify_clean FormalRV.Descent.StateTransfer.witness_l2dist
#verify_clean FormalRV.Descent.StateTransfer.state_transfer_compose_witness

end FormalRV.Descent.StateTransfer
