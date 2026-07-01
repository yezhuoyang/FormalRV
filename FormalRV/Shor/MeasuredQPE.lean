/-
  FormalRV.Shor.MeasuredQPE — the reusable MEASURED-QPE success-probability TRANSPORT layer.
  ════════════════════════════════════════════════════════════════════════════════════════════

  AUDIT (what already exists, established before writing this file):
    • `probability_of_success` / `factoringSuccessProb` are defined ONLY over reversible SQIR
      `BaseUCom` QPE families, through the pure vector `Shor_final_state = uc_eval (QPE_var_lsb …) …`
      and the vector Born measure `prob_partial_meas` (`QuantumPrimitives.lean`).
    • The density semantics `c_eval : BaseCom dim → Superoperator dim` EXISTS (`Core/DensitySem.lean`),
      including the genuine measurement channel `Com.meas`, and is linear in ρ (`c_eval_add`, `c_eval_finset_sum`).
    • A full COHERENT channel for the *Cuccaro* measured multiplier exists
      (`MeasuredCoherentCircuit.physMeasWindowedModNMulInPlace_channel`) but currently DEAD-ENDS — no
      downstream theorem turns it into a measured success probability.
    • There is NO density Born-measure success probability, NO density/`BaseCom` QPE, and NO coherent
      channel for the Gidney `gcMulEncodeGate` path (only the per-basis `gcMulEncodeGate_apply`).

  THIS FILE supplies the missing reusable BRIDGE from a measured circuit's DENSITY output to the
  reversible Shor bound — the "item 1" transport layer:

    • `partialMeasDensity`  — the density-matrix Born measure: probability of the first-register
      outcome `x` read off the diagonal `x`-block of a density matrix ρ.
    • `partialMeasDensity_outer` — THE KEYSTONE: on a PURE density `φ · φᴴ`, this density Born measure
      equals the vector Born measure `prob_partial_meas (basis_vector _ x) φ`.  (Measurement statistics
      of a pure state read off its density = read off its vector — the fact that lets a coherent
      measured channel inherit the reversible statistics.)
    • `factoringSuccessProbDensity` / `successProbDensity` — the factoring / order-finding success
      probability of a MEASURED circuit, defined on the density `c_eval C ρ₀` it outputs.
    • `factoringSuccessProbDensity_of_measured_channel` — for an ACTUAL measured `BaseCom` circuit `C`
      whose density channel produces a pure state `φ`, its density success probability equals the
      vector success probability of `φ`.  Non-vacuous: it quantifies over a real `BaseCom`, and its
      conclusion is about the MEASURED circuit's output, not a reversible family.
    • `shor_factoring_succeeds_density` — THE TRANSPORT HEADLINE: if a measured circuit's output
      density equals the reversible QPE's pure final density `Shor_final_state · (…)ᴴ` (the coherent
      channel-equality certificate), then the measured circuit's OWN density factoring-success
      probability attains `≥ κ/(log₂N)⁴` and a factor exists.

  ── HONEST BOUNDARY (type B → not yet type A) ──
  The channel-equality hypothesis `c_eval C ρ₀ = Shor_final_state · (…)ᴴ` is the un-discharged
  COHERENT-CHANNEL fact: it says the WHOLE measured QPE circuit produces the reversible pure final
  state.  This file does NOT discharge it — that requires (a) a density/`BaseCom` QPE built from the
  measured oracle, and (b) a coherent channel for the concrete measured multiplier (e.g. the Gidney
  `gcMulEncodeGate`; ~60–120 lemmas, cf. `MeasuredCoherentCircuit` for the Cuccaro case).  So this is
  the reusable TRANSPORT LAYER with the coherence certificate as an explicit hypothesis, exactly the
  generic transport lemma an eventual type-A theorem instantiates — NOT a discharged type-A claim.

  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by `#verify_clean`).
-/
import FormalRV.NumberTheory.ShorFactoringEndToEnd
import FormalRV.Shor.OrderFinding.ProbabilityTransfer
import FormalRV.Core.DensitySem
import FormalRV.Verifier

namespace FormalRV.Shor.MeasuredQPE

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.SQIRPort
open FormalRV.BQAlgo
open FormalRV.NumberTheory.ShorFactoring
open Matrix

/-- The pure density `|φ⟩⟨φ| = φ · φᴴ` of a state vector `φ`.  A named helper so theorem statements
    can use `Shor_final_state …` (a `QState`, i.e. a `Matrix _ (Fin 1)`) without the `QState`-vs-`Matrix`
    `HMul` elaboration ambiguity. -/
noncomputable def pureDensity {fd : Nat} (φ : Matrix (Fin fd) (Fin 1) ℂ) :
    Matrix (Fin fd) (Fin fd) ℂ := φ * φᴴ

/-! ## §1. The density-matrix Born measure and its agreement with the vector Born measure. -/

/-- **The density-matrix partial-measurement Born probability.**  Probability of observing the
    first-register outcome `x` (`x < m_dim`) from a joint density `ρ` on `full_dim = m_dim · k`
    qubits' worth of amplitudes: the sum over the unmeasured register of the diagonal entries of the
    `x`-block, `∑_y ρ_{(x·k+y),(x·k+y)}`.  The density analogue of `prob_partial_meas`. -/
noncomputable def partialMeasDensity {full_dim : Nat} (m_dim x : Nat)
    (ρ : Matrix (Fin full_dim) (Fin full_dim) ℂ) : ℝ :=
  if h : m_dim ∣ full_dim ∧ x < m_dim then
    ∑ y : Fin (full_dim / m_dim),
      (ρ ⟨x * (full_dim / m_dim) + y.val, by
            obtain ⟨hdvd, hx⟩ := h
            have hy := y.isLt
            have hk : m_dim * (full_dim / m_dim) = full_dim := Nat.mul_div_cancel' hdvd
            calc x * (full_dim / m_dim) + y.val
                < x * (full_dim / m_dim) + (full_dim / m_dim) := by omega
              _ = (x + 1) * (full_dim / m_dim) := by ring
              _ ≤ m_dim * (full_dim / m_dim) := by gcongr; omega
              _ = full_dim := hk⟩
          ⟨x * (full_dim / m_dim) + y.val, by
            obtain ⟨hdvd, hx⟩ := h
            have hy := y.isLt
            have hk : m_dim * (full_dim / m_dim) = full_dim := Nat.mul_div_cancel' hdvd
            calc x * (full_dim / m_dim) + y.val
                < x * (full_dim / m_dim) + (full_dim / m_dim) := by omega
              _ = (x + 1) * (full_dim / m_dim) := by ring
              _ ≤ m_dim * (full_dim / m_dim) := by gcongr; omega
              _ = full_dim := hk⟩).re
  else 0

/-- **★ KEYSTONE — the density Born measure agrees with the vector Born measure on a PURE state. ★**
    For a pure density `φ · φᴴ` and outcome `x < m_dim` (with `m_dim ∣ full_dim`), the density
    partial-measurement probability equals `prob_partial_meas (basis_vector m_dim x) φ`.  This is
    what lets a coherent measured channel (which outputs `U ρ Uᴴ = |ψ⟩⟨ψ|` on a pure input) inherit
    the reversible circuit's exact measurement statistics. -/
theorem partialMeasDensity_outer {full_dim : Nat} (m_dim x : Nat)
    (hdvd : m_dim ∣ full_dim) (hx : x < m_dim)
    (φ : Matrix (Fin full_dim) (Fin 1) ℂ) :
    partialMeasDensity m_dim x (pureDensity φ)
      = prob_partial_meas (SQIRPort.basis_vector m_dim x) φ := by
  unfold partialMeasDensity prob_partial_meas pureDensity
  rw [dif_pos ⟨hdvd, hx⟩, dif_pos hdvd]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  -- collapse the RHS inner sum to its single surviving (x' = x) amplitude, then
  -- reduce the LHS diagonal of the pure density to the same `normSq`.
  rw [Finset.sum_eq_single_of_mem (⟨x, hx⟩ : Fin m_dim) (Finset.mem_univ _)
        (fun b _ hb => by
          rw [show SQIRPort.basis_vector m_dim x b 0 = 0 from by
                rw [SQIRPort.basis_vector, FormalRV.Framework.basis_vector_apply,
                    if_neg (fun hc => hb (Fin.ext hc))], map_zero, zero_mul]),
      show SQIRPort.basis_vector m_dim x (⟨x, hx⟩ : Fin m_dim) 0 = 1 from by
        rw [SQIRPort.basis_vector, FormalRV.Framework.basis_vector_apply, if_pos rfl],
      map_one, one_mul, Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply,
      ← starRingEnd_apply, Complex.mul_conj, Complex.ofReal_re]
  -- the two amplitudes are `φ` at the SAME index (`Fin.cast` of the same value), defeq up to
  -- proof irrelevance on the `< full_dim` witness — `congr` closes it.
  congr 2

/-- **`prob_partial_meas` is invariant under a dimension `QState.cast`.**  `prob_partial_meas` only
    ever reads the joint state at column `0`, so reindexing the joint register along a dimension
    equality `A = B` (as `Shor_final_state` does, casting the natural QPE dimension `2^(m+(n+anc))` to
    `2^m·2^n·2^anc`) leaves the outcome distribution unchanged. -/
theorem prob_partial_meas_cast {m_dim A B : Nat} (h : A = B)
    (ψ : QState m_dim) (φ : QState A) :
    prob_partial_meas ψ (QState.cast h φ) = prob_partial_meas ψ φ := by
  subst h; rfl

/-! ## §2. The density success-probability of a measured circuit. -/

/-- **The factoring-success probability of a MEASURED circuit**, read off the density `ρ` it outputs:
    the density analogue of `factoringSuccessProb`, using `partialMeasDensity`. -/
noncomputable def factoringSuccessProbDensity {full_dim : Nat} (a N m : Nat)
    (ρ : Matrix (Fin full_dim) (Fin full_dim) ℂ) : ℝ :=
  ∑ x ∈ Finset.range (2 ^ m),
    factorIndicator a N (OF_post a N x m) * partialMeasDensity (2 ^ m) x ρ

/-- **The order-finding success probability of a MEASURED circuit**, read off the density it outputs:
    the density analogue of `probability_of_success`. -/
noncomputable def successProbDensity {full_dim : Nat} (a r N m : Nat)
    (ρ : Matrix (Fin full_dim) (Fin full_dim) ℂ) : ℝ :=
  ∑ x ∈ Finset.range (2 ^ m),
    r_found x m r a N * partialMeasDensity (2 ^ m) x ρ

/-- On the reversible QPE's pure final density `Shor_final_state · (…)ᴴ`, the density factoring-success
    probability equals the standard (vector) `factoringSuccessProb`.  (The density and vector Born
    measures agree on a pure state — `partialMeasDensity_outer`.) -/
theorem factoringSuccessProbDensity_shor (a N m n anc : Nat)
    (f : Nat → SQIRPort.BaseUCom (n + anc)) :
    factoringSuccessProbDensity a N m (pureDensity (Shor_final_state m n anc f))
      = factoringSuccessProb a N m n anc f := by
  unfold factoringSuccessProbDensity factoringSuccessProb
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [partialMeasDensity_outer (2 ^ m) x ⟨2 ^ n * 2 ^ anc, by ring⟩ (Finset.mem_range.mp hx)
        (Shor_final_state m n anc f)]

/-- On the reversible QPE's pure final density, the density order-finding success probability equals
    the standard (vector) `probability_of_success`. -/
theorem successProbDensity_shor (a r N m n anc : Nat)
    (f : Nat → SQIRPort.BaseUCom (n + anc)) :
    successProbDensity a r N m (pureDensity (Shor_final_state m n anc f))
      = probability_of_success a r N m n anc f := by
  unfold successProbDensity probability_of_success
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [partialMeasDensity_outer (2 ^ m) x ⟨2 ^ n * 2 ^ anc, by ring⟩ (Finset.mem_range.mp hx)
        (Shor_final_state m n anc f)]

/-! ## §3. The transport: a MEASURED `BaseCom` circuit's density success probability. -/

/-- **A measured `BaseCom` circuit's density factoring-success probability = the vector one of the
    pure state it produces.**  For an ACTUAL measured circuit `C : BaseCom d` on any input density
    `ρ₀`, if its channel output `c_eval C ρ₀` is the pure density `φ · φᴴ`, then its density factoring
    success probability equals `∑ₓ factorIndicator · prob_partial_meas (basis_vector _ x) φ`.  The
    conclusion is genuinely ABOUT the measured circuit `C` (via `c_eval C ρ₀`), not a reversible
    family.  Non-vacuous: `C`, `ρ₀`, `φ` are all universally quantified real objects. -/
theorem factoringSuccessProbDensity_of_measured_channel
    {d : Nat} (a N m : Nat) (hmd : m ≤ d)
    (C : BaseCom d) (ρ₀ : DensityMat d) (φ : Matrix (Fin (2 ^ d)) (Fin 1) ℂ)
    (h_channel : c_eval C ρ₀ = pureDensity φ) :
    factoringSuccessProbDensity a N m (c_eval C ρ₀)
      = ∑ x ∈ Finset.range (2 ^ m),
          factorIndicator a N (OF_post a N x m)
            * prob_partial_meas (SQIRPort.basis_vector (2 ^ m) x) φ := by
  rw [h_channel]
  unfold factoringSuccessProbDensity
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [partialMeasDensity_outer (2 ^ m) x (pow_dvd_pow 2 hmd) (Finset.mem_range.mp hx) φ]

/-- **★ TRANSPORT HEADLINE — a measured circuit that realizes the reversible QPE state factors N. ★**
    If a measured circuit's output density `ρ_meas` equals the reversible QPE's pure final density
    `Shor_final_state m n anc f · (…)ᴴ` (the COHERENT channel-equality certificate — the fact a future
    type-A theorem must discharge via a density-QPE + coherent oracle channel), then the MEASURED
    circuit's OWN density factoring-success probability `factoringSuccessProbDensity a N m ρ_meas`
    attains `≥ κ/(log₂N)⁴` and a nontrivial factor of `N` exists.  The reversible bound is transported
    to the measured density success probability via `factoringSuccessProbDensity_shor` +
    `shor_factoring_succeeds_good_base`.  `h_modmul` is on the REVERSIBLE family `f` (discharged by a
    verified `VerifiedModMulFamily.mmi` at the call site — NOT a free measured-circuit assumption). -/
theorem shor_factoring_succeeds_density
    {a r N m n anc : Nat} {f : Nat → SQIRPort.BaseUCom (n + anc)}
    (ρ_meas : Matrix (Fin (2 ^ m * 2 ^ n * 2 ^ anc)) (Fin (2 ^ m * 2 ^ n * 2 ^ anc)) ℂ)
    (h_meas : ρ_meas = pureDensity (Shor_final_state m n anc f))
    (h_setting : BasicSettingRelaxed a r N m n)
    (h_modmul : ModMulImpl a N n anc f)
    (h_wt : ∀ i, i < m → uc_well_typed (f i))
    (hN : 1 < N) (hr_even : Even r)
    (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)]) :
    factoringSuccessProbDensity a N m ρ_meas ≥ κ / (Nat.log2 N : ℝ) ^ 4
    ∧ ∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N := by
  rw [h_meas, factoringSuccessProbDensity_shor a N m n anc f]
  exact shor_factoring_succeeds_good_base h_setting h_modmul h_wt hN hr_even hgood

/-- **★ CIRCUIT-SHAPED TRANSPORT — an actual measured `BaseCom` circuit `C` that realizes the Shor
    QPE state factors N. ★**  For a measured circuit `C : BaseCom (m + (n + anc))` (the QPE
    register dimension) with input density `ρ₀`, if its density output `c_eval C ρ₀` equals
    the pure density of the reversible QPE final state `uc_eval (QPE_var_lsb m (n+anc) f) (Shor_initial_state …)`,
    then the measured circuit's OWN density factoring-success probability
    `factoringSuccessProbDensity a N m (c_eval C ρ₀)` — read off `C`'s output — attains `≥ κ/(log₂N)⁴`
    and a nontrivial factor exists.  Unlike `shor_factoring_succeeds_density`, the conclusion ranges
    over `c_eval C ρ₀` for a REAL `BaseCom` circuit `C`, not an arbitrary density.

    HONEST on `h_output`: this is an OUTPUT-STATE equality on the ONE input `ρ₀` — it is NOT a full
    superoperator/channel equality on all inputs.  Output equality on the Shor initial density is
    exactly what Shor success needs, but the hypothesis does not assert `c_eval C = c_eval C'` as
    channels.  Reuses `shor_factoring_succeeds_good_base` (no duplicated number theory); the
    `2^(m+(n+anc))` ↔ `2^m·2^n·2^anc` dimension bridge is `prob_partial_meas_cast`.  `h_modmul` is on
    the REVERSIBLE family `f` (discharged by `VerifiedModMulFamily.mmi` at the call site).  This is
    the reusable transport a full type-A theorem instantiates once `h_output` is discharged for a
    concrete named measured QPE circuit. -/
theorem shor_factoring_succeeds_measured_channel
    {a r N m n anc : Nat} {f : Nat → SQIRPort.BaseUCom (n + anc)}
    (C : BaseCom (m + (n + anc))) (ρ₀ : DensityMat (m + (n + anc)))
    (h_output : c_eval C ρ₀
        = pureDensity (SQIRPort.uc_eval (QPE_var_lsb m (n + anc) f) (Shor_initial_state m n anc)))
    (h_setting : BasicSettingRelaxed a r N m n)
    (h_modmul : ModMulImpl a N n anc f)
    (h_wt : ∀ i, i < m → uc_well_typed (f i))
    (hN : 1 < N) (hr_even : Even r)
    (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)]) :
    factoringSuccessProbDensity a N m (c_eval C ρ₀) ≥ κ / (Nat.log2 N : ℝ) ^ 4
    ∧ ∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N := by
  have hbridge : factoringSuccessProbDensity a N m (c_eval C ρ₀) = factoringSuccessProb a N m n anc f := by
    rw [h_output]
    unfold factoringSuccessProbDensity factoringSuccessProb
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [partialMeasDensity_outer (2 ^ m) x (pow_dvd_pow 2 (Nat.le_add_right m (n + anc)))
          (Finset.mem_range.mp hx)
          (SQIRPort.uc_eval (QPE_var_lsb m (n + anc) f) (Shor_initial_state m n anc))]
    congr 1
    exact (prob_partial_meas_cast (by rw [pow_add, pow_add, mul_assoc])
            (SQIRPort.basis_vector (2 ^ m) x)
            (SQIRPort.uc_eval (QPE_var_lsb m (n + anc) f) (Shor_initial_state m n anc))).symm
  rw [hbridge]
  exact shor_factoring_succeeds_good_base h_setting h_modmul h_wt hN hr_even hgood

/-! ## §4. Reversible-side transport congruences (the factoring analogues of the existing
       `probability_of_success` transfers in `OrderFinding/ProbabilityTransfer.lean`). -/

/-- `factoringSuccessProb` depends on the oracle family only through `Shor_final_state`, so equal
    final states ⇒ equal factoring-success probabilities. -/
theorem factoringSuccessProb_congr (a N m n anc : Nat)
    (f₁ f₂ : Nat → SQIRPort.BaseUCom (n + anc))
    (h : Shor_final_state m n anc f₁ = Shor_final_state m n anc f₂) :
    factoringSuccessProb a N m n anc f₁ = factoringSuccessProb a N m n anc f₂ := by
  simp only [factoringSuccessProb, h]

/-- If two oracle families produce the same `QPE_var_lsb` action on the Shor input state, their
    factoring-success probabilities agree (semantic correctness + Born rule ⇒ same factoring stats). -/
theorem factoringSuccessProb_congr_via_uc_eval (a N m n anc : Nat)
    (f₁ f₂ : Nat → SQIRPort.BaseUCom (n + anc))
    (h : FormalRV.SQIRPort.uc_eval (QPE_var_lsb m (n + anc) f₁) (Shor_initial_state m n anc)
       = FormalRV.SQIRPort.uc_eval (QPE_var_lsb m (n + anc) f₂) (Shor_initial_state m n anc)) :
    factoringSuccessProb a N m n anc f₁ = factoringSuccessProb a N m n anc f₂ := by
  apply factoringSuccessProb_congr
  unfold Shor_final_state
  rw [h]

end FormalRV.Shor.MeasuredQPE

-- ✅ KEYSTONE: the density Born measure agrees with the vector Born measure on a pure state:
#verify_clean FormalRV.Shor.MeasuredQPE.partialMeasDensity_outer
-- ✅ a MEASURED BaseCom circuit's density factoring probability = the vector one of the pure state it outputs
--    (conclusion about the measured circuit c_eval C ρ₀, non-vacuous):
#verify_clean FormalRV.Shor.MeasuredQPE.factoringSuccessProbDensity_of_measured_channel
-- ✅ TRANSPORT: a measured circuit realizing the reversible QPE pure final state has density
--    factoring-success ≥ κ/(log₂N)⁴ ∧ a factor exists (coherent channel-equality is the explicit hypothesis):
#verify_clean FormalRV.Shor.MeasuredQPE.shor_factoring_succeeds_density
-- ✅ CIRCUIT-SHAPED TRANSPORT: the conclusion ranges over `c_eval C ρ₀` for a REAL `BaseCom` circuit C
--    (`factoringSuccessProbDensity a N m (c_eval C ρ₀) ≥ κ/(log₂N)⁴ ∧ a factor exists`), given the coherent
--    channel-equality of THAT circuit with the reversible QPE state:
#verify_clean FormalRV.Shor.MeasuredQPE.prob_partial_meas_cast
#verify_clean FormalRV.Shor.MeasuredQPE.shor_factoring_succeeds_measured_channel
-- ✅ reversible-side factoring transport congruences:
#verify_clean FormalRV.Shor.MeasuredQPE.factoringSuccessProb_congr
#verify_clean FormalRV.Shor.MeasuredQPE.factoringSuccessProb_congr_via_uc_eval
