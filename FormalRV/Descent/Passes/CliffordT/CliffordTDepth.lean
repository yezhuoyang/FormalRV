import FormalRV.Descent.Passes.CliffordT.CliffordTSpec

/-!
# The Clifford+T policy's error, depth by depth

`ctEps_le` bounds every request by `2·10⁻⁹`.  That is far from what the policy spends on most
requests of a deep readout: a request of depth `e ≤ 3` is exact, a word of depth `4 ≤ e ≤ 32` is
certified at its own `eps` (at most `9.93·10⁻¹⁰`, and as small as `8·10⁻¹¹`), and a deeper
rotation is dropped at a cost `≤ 2x·(x + 1)`, `x = π/2^e` (`truncEps_le_sharp`), within a factor
`1 + 10⁻⁹` of the exact `2·sin x`.  `ctDepthEps e` is that per-depth bound, the larger of the two
signs' certificates where there is a word; `ctEps_le_depth` proves every request of depth `e`
costs at most `ctDepthEps e`.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes.CliffordT

open FormalRV.Descent.Passes.CliffordTCerts
open FormalRV.Descent.Passes.ExactQuat
open FormalRV.QParamPPM
open FormalRV.Descent.Passes

/-- The certified error of the depth-`e` word of one sign; `0` where the table has none. -/
def certEps (e : ℕ) (neg : Bool) : ℚ := ((cert e neg).map WordCert.eps).getD 0

/-- **The certified error of a request of depth `e`.** -/
noncomputable def ctDepthEps (e : ℕ) : ℝ :=
  if e ≤ 3 then 0
  else if e ≤ 32 then ((max (certEps e false) (certEps e true) : ℚ) : ℝ)
  else 2 * (Real.pi / 2 ^ e) * (Real.pi / 2 ^ e + 1)

theorem certEps_nonneg (e : ℕ) (neg : Bool) : 0 ≤ certEps e neg := by
  unfold certEps
  cases h : cert e neg with
  | none => simp
  | some w =>
    obtain ⟨-, -, hc⟩ := certsOK e neg w h
    have := check_eps_nonneg hc
    simp only [Option.map_some, Option.getD_some]
    exact_mod_cast this

theorem ctDepthEps_nonneg (e : ℕ) : 0 ≤ ctDepthEps e := by
  unfold ctDepthEps
  split_ifs
  · exact le_rfl
  · have := certEps_nonneg e false
    have h : (0 : ℚ) ≤ max (certEps e false) (certEps e true) := le_max_of_le_left this
    exact_mod_cast h
  · positivity

/-- A word of the table has depth `4 ≤ e ≤ 32`. -/
theorem cert_range {e : ℕ} {neg : Bool} {w : WordCert} (h : cert e neg = some w) : e ≤ 32 := by
  by_contra hne
  have : cert e neg = none := by
    unfold cert
    split <;> first | omega | rfl
  rw [this] at h
  exact absurd h (by simp)

/-- **Every request of depth `e` costs at most `ctDepthEps e`.** -/
theorem ctEps_le_depth (ae : FormalRV.Shor.Program.GateLang.ArrEnv) (q : Synthesis.Request)
    (e : ℕ) (he : q.exp = .lit e) : ctEps ae q ≤ ctDepthEps e := by
  have h0 := ctDepthEps_nonneg e
  unfold ctEps
  cases hm : mode q with
  | phase => exact h0
  | exact => exact h0
  | word w f rest =>
    obtain ⟨e', he', hc, -⟩ := mode_word hm
    rw [he] at he'
    obtain rfl : e = e' := by simpa using! he'
    have h3 : ¬ e ≤ 3 := by
      unfold mode at hm
      rw [he] at hm
      intro h3
      simp only [h3, ite_true] at hm
      split at hm <;> simp at hm
    have h32 := cert_range hc
    simp only
    unfold ctDepthEps
    rw [ite_eq_right h3, ite_eq_left h32]
    have hw : certEps e q.neg = w.eps := by simp [certEps, hc]
    have hle : w.eps ≤ max (certEps e false) (certEps e true) := by
      cases hq : q.neg
      · rw [hq] at hw; rw [← hw]; exact le_max_left _ _
      · rw [hq] at hw; rw [← hw]; exact le_max_right _ _
    exact_mod_cast hle
  | drop =>
    obtain ⟨h3, hc⟩ := mode_drop hm e he
    have h32 : 32 < e := by
      by_contra hn
      exact cert_some e q.neg (by omega) (by omega) hc
    simp only
    unfold ctDepthEps
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have ht := truncEps_le_sharp ae q
    rw [he] at ht
    simpa only [FormalRV.Symbolic.NExpr.eval] using! ht

#verify_clean ctEps_le_depth

end FormalRV.Descent.Passes.CliffordT
