import FormalRV.Descent.Passes.Observable.ObsBasic

/-!
# Logical noise by spacetime location

A fault-tolerant run is the ideal schedule with a noise channel at each *location*: one logical
carrier (a code block) for one QEC round, one logical measurement, one consumed magic state. The
run's steps are `V t = N t ∘ U t`, where `U t` is the ideal step and `N t` the noise at location
`t` (the identity where there is none). The ideal run `U_{n-1} ∘ ⋯ ∘ U_0` is the compiled program.

* `chain_close` (the hybrid argument): if every ideal and real step is a channel and step `t` is
  within `δ t`, the whole run is within `Σ δ t`, on every observable. The steps' being channels
  (trace non-increasing, with a dual observable) is what makes the errors add; no independence
  and no stochastic form of the noise is assumed, so coherent noise is covered.
* `located_close`: the same for noise inserted after ideal steps, `‖N t − id‖ ≤ δ t`.
* `stochastic_within`: a location that fails with probability `ε` (`N = (1-ε)·id + ε·Ψ`) is within
  `2ε`.
* `event_close_half`: for trace-preserving runs, an event's probability moves by at most half the
  bound; with stochastic locations, at most `Σ ε`.

Every idle carrier is charged once per round, as one location, and nowhere else. Charging each
program instruction the error of the whole machine (`LogicalNoise.NoisyAs`) is also sound, but it
counts each idle carrier once per instruction.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes.LocationNoise

open FormalRV.Framework FormalRV.Descent.Passes
open Matrix
open scoped ComplexOrder BigOperators

variable {dim : Nat}

/-- `chainN U n = U (n-1) ∘ ⋯ ∘ U 0` -/
def chainN (U : ℕ → Square dim → Square dim) : ℕ → Square dim → Square dim
  | 0 => id
  | n + 1 => U n ∘ chainN U n

theorem chainN_chan {U : ℕ → Square dim → Square dim} (hU : ∀ t, Chan (U t)) :
    ∀ n, Chan (chainN U n)
  | 0 => chan_id
  | n + 1 => (hU n).comp (chainN_chan hU n)

/-- One step within `δ`, on every observable, from every positive state. -/
def Within (δ : ℝ) (V U : Square dim → Square dim) : Prop :=
  ∀ σ : Square dim, σ.PosSemidef → ∀ O : Square dim, Obs O →
    ‖(O * (V σ - U σ)).trace‖ ≤ δ * σ.trace.re

/-- ★★ **The hybrid argument.** A run of channels, step `t` within `δ t` of its ideal channel, is
within `Σ_{t<n} δ t` of the ideal run. -/
theorem chain_close {U V : ℕ → Square dim → Square dim} {δ : ℕ → ℝ}
    (hU : ∀ t, Chan (U t)) (hV : ∀ t, Chan (V t)) (hδ : ∀ t, 0 ≤ δ t)
    (hstep : ∀ t, Within (δ t) (V t) (U t)) :
    ∀ n, Within (∑ t ∈ Finset.range n, δ t) (chainN V n) (chainN U n) := by
  intro n
  induction n with
  | zero =>
    intro σ _ O _
    simp [chainN]
  | succ n ih =>
    intro σ hσ O hO
    set a := chainN V n σ
    set b := chainN U n σ
    have hb : b.PosSemidef := (chainN_chan hU n).psd σ hσ
    have tb : b.trace.re ≤ σ.trace.re := (chainN_chan hU n).trace_le σ hσ
    obtain ⟨O', hO', eO⟩ := (hV n).dual O hO
    have split : (O * (chainN V (n + 1) σ - chainN U (n + 1) σ)).trace =
        (O' * (a - b)).trace + (O * (V n b - U n b)).trace := by
      simp only [chainN, Function.comp, Matrix.mul_sub, Matrix.trace_sub]
      rw [eO a, eO b]
      ring
    have h1 := ih σ hσ O' hO'
    have h2 := hstep n b hb O hO
    have hd := hδ n
    rw [split, Finset.sum_range_succ]
    calc ‖(O' * (a - b)).trace + (O * (V n b - U n b)).trace‖
        ≤ ‖(O' * (a - b)).trace‖ + ‖(O * (V n b - U n b)).trace‖ := norm_add_le _ _
      _ ≤ (∑ t ∈ Finset.range n, δ t) * σ.trace.re + δ n * b.trace.re := add_le_add h1 h2
      _ ≤ (∑ t ∈ Finset.range n, δ t) * σ.trace.re + δ n * σ.trace.re := by gcongr
      _ = _ := by ring

/-- ★ **Located noise.** The real step is the ideal step followed by a noise channel within `δ t`
of the identity. -/
theorem located_close {U N : ℕ → Square dim → Square dim} {δ : ℕ → ℝ}
    (hU : ∀ t, Chan (U t)) (hN : ∀ t, Chan (N t)) (hδ : ∀ t, 0 ≤ δ t)
    (hloc : ∀ t, Within (δ t) (N t) id) :
    ∀ n, Within (∑ t ∈ Finset.range n, δ t) (chainN (fun t ↦ N t ∘ U t) n) (chainN U n) := by
  refine chain_close hU (fun t ↦ (hN t).comp (hU t)) hδ (fun t σ hσ O hO ↦ ?_)
  have hτ := (hU t).psd σ hσ
  have tτ := (hU t).trace_le σ hσ
  calc ‖(O * ((N t ∘ U t) σ - U t σ)).trace‖ = ‖(O * (N t (U t σ) - id (U t σ))).trace‖ := rfl
    _ ≤ δ t * (U t σ).trace.re := hloc t _ hτ O hO
    _ ≤ δ t * σ.trace.re := by gcongr; exact hδ t

/-- ★ **A stochastic location.** Noise that leaves the state alone with probability `1 - ε` and
applies some channel `Ψ` with probability `ε` is within `2ε` of the identity. -/
theorem stochastic_within {N Ψ : Square dim → Square dim} {ε : ℝ} (hε : 0 ≤ ε) (hΨ : Chan Ψ)
    (hN : ∀ σ, N σ = ((1 - ε : ℝ) : ℂ) • σ + (ε : ℂ) • Ψ σ) : Within (2 * ε) N id := by
  intro σ hσ O hO
  have d : N σ - id σ = (ε : ℂ) • (Ψ σ - σ) := by
    rw [hN]
    ext i j
    simp only [id, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have e : (O * (N σ - id σ)).trace = (ε : ℂ) * ((O * Ψ σ).trace - (O * σ).trace) := by
    rw [d, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub, Matrix.trace_sub, smul_eq_mul]
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε]
  have a := obs_trace_le hO (hΨ.psd σ hσ)
  have b := obs_trace_le hO hσ
  have c := hΨ.trace_le σ hσ
  calc ε * ‖(O * Ψ σ).trace - (O * σ).trace‖
      ≤ ε * (‖(O * Ψ σ).trace‖ + ‖(O * σ).trace‖) := by gcongr; exact norm_sub_le _ _
    _ ≤ ε * ((Ψ σ).trace.re + σ.trace.re) := by gcongr
    _ ≤ 2 * ε * σ.trace.re := by nlinarith

/-- `2P − 1` is an observable when `0 ≤ P ≤ 1`. -/
theorem obs_two_sub {P : Square dim} (h0 : P.PosSemidef) (h1 : (1 - P).PosSemidef) :
    Obs ((2 : ℂ) • P - 1) := by
  have two : (0 : ℂ) ≤ 2 := by norm_num
  constructor
  · have e : (1 : Square dim) - ((2 : ℂ) • P - 1) = (2 : ℂ) • (1 - P) := by
      simp only [smul_sub, two_smul]; abel
    rw [e]
    exact h1.smul two
  · have e : (1 : Square dim) + ((2 : ℂ) • P - 1) = (2 : ℂ) • P := by abel
    rw [e]
    exact h0.smul two

/-- ★ **The event bound.** When the real and ideal runs preserve the trace, an event's
probability moves by at most half the run's bound. -/
theorem event_close_half {V U : Square dim → Square dim} {δ : ℝ} (h : Within δ V U)
    {ρ P : Square dim} (hρ : ρ.PosSemidef) (h0 : P.PosSemidef) (h1 : (1 - P).PosSemidef)
    (htr : (V ρ).trace = (U ρ).trace) :
    ‖(P * V ρ).trace - (P * U ρ).trace‖ ≤ δ / 2 * ρ.trace.re := by
  have hO := h ρ hρ _ (obs_two_sub h0 h1)
  have e : (((2 : ℂ) • P - 1) * (V ρ - U ρ)).trace =
      2 * ((P * V ρ).trace - (P * U ρ).trace) := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, htr, smul_eq_mul]
    ring
  rw [e, norm_mul] at hO
  have : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [this] at hO
  linarith

/-- A location that fails with probability `ε ≤ 1` is a channel: the mixture of the identity and a
channel. -/
theorem chan_mix {Ψ N : Square dim → Square dim} {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hΨ : Chan Ψ)
    (hN : ∀ σ, N σ = ((1 - ε : ℝ) : ℂ) • σ + (ε : ℂ) • Ψ σ) : Chan N := by
  have ca : (0 : ℂ) ≤ ((1 - ε : ℝ) : ℂ) := by exact_mod_cast (sub_nonneg.mpr h1)
  have cb : (0 : ℂ) ≤ (ε : ℂ) := by exact_mod_cast h0
  refine ⟨fun σ hσ ↦ ?_, fun σ hσ ↦ ?_, fun M hM ↦ ?_⟩
  · rw [hN]
    exact (hσ.smul ca).add ((hΨ.psd σ hσ).smul cb)
  · rw [hN, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have t1 := hΨ.trace_le σ hσ
    nlinarith
  · obtain ⟨M', hM', e⟩ := hΨ.dual M hM
    obtain ⟨a1, a2⟩ := hM
    obtain ⟨b1, b2⟩ := hM'
    refine ⟨((1 - ε : ℝ) : ℂ) • M + (ε : ℂ) • M', ⟨?_, ?_⟩, fun X ↦ ?_⟩
    · have e1 : (1 : Square dim) - (((1 - ε : ℝ) : ℂ) • M + (ε : ℂ) • M') =
          ((1 - ε : ℝ) : ℂ) • (1 - M) + (ε : ℂ) • (1 - M') := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast
        ring
      rw [e1]
      exact (a1.smul ca).add (b1.smul cb)
    · have e2 : (1 : Square dim) + (((1 - ε : ℝ) : ℂ) • M + (ε : ℂ) • M') =
          ((1 - ε : ℝ) : ℂ) • (1 + M) + (ε : ℂ) • (1 + M') := by
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast
        ring
      rw [e2]
      exact (a2.smul ca).add (b2.smul cb)
    · rw [hN, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_smul, e X, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul]

/-- ★★★ **Success under stochastic located noise.** After each ideal step `t` the real run inserts a
location that fails with probability `ε t` (it applies some channel `Ψ t`) and otherwise leaves the
state alone. When both runs preserve the trace, an event's probability moves by at most
`Σ_{t<n} ε t`: the location bound `L` of `docs/design/LOGICAL_NOISE_LOCATIONS.md`. -/
theorem success_close {U Ψ N : ℕ → Square dim → Square dim} {ε : ℕ → ℝ}
    (hU : ∀ t, Chan (U t)) (hΨ : ∀ t, Chan (Ψ t)) (hε0 : ∀ t, 0 ≤ ε t) (hε1 : ∀ t, ε t ≤ 1)
    (hN : ∀ t σ, N t σ = ((1 - ε t : ℝ) : ℂ) • σ + (ε t : ℂ) • Ψ t σ) (n : ℕ)
    {ρ P : Square dim} (hρ : ρ.PosSemidef) (h0 : P.PosSemidef) (h1 : (1 - P).PosSemidef)
    (htr : (chainN (fun t ↦ N t ∘ U t) n ρ).trace = (chainN U n ρ).trace) :
    ‖(P * chainN (fun t ↦ N t ∘ U t) n ρ).trace - (P * chainN U n ρ).trace‖ ≤
      (∑ t ∈ Finset.range n, ε t) * ρ.trace.re := by
  have hW := located_close hU (fun t ↦ chan_mix (hε0 t) (hε1 t) (hΨ t) (hN t))
    (fun t ↦ by have := hε0 t; linarith)
    (fun t ↦ stochastic_within (hε0 t) (hΨ t) (hN t)) n
  have h := event_close_half hW hρ h0 h1 htr
  have e : (∑ t ∈ Finset.range n, 2 * ε t) / 2 = ∑ t ∈ Finset.range n, ε t := by
    rw [← Finset.mul_sum]; ring
  rw [e] at h
  exact h

end FormalRV.Descent.Passes.LocationNoise

#verify_clean FormalRV.Descent.Passes.LocationNoise.chain_close
#verify_clean FormalRV.Descent.Passes.LocationNoise.located_close
#verify_clean FormalRV.Descent.Passes.LocationNoise.stochastic_within
#verify_clean FormalRV.Descent.Passes.LocationNoise.event_close_half
#verify_clean FormalRV.Descent.Passes.LocationNoise.chan_mix
#verify_clean FormalRV.Descent.Passes.LocationNoise.success_close
