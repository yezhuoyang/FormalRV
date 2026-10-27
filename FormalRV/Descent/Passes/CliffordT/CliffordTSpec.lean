import FormalRV.Descent.Passes.CliffordT.CliffordTPolicy
import FormalRV.Descent.Passes.CliffordT.CliffordTChecks1
import FormalRV.Descent.Passes.CliffordT.CliffordTChecks2
import FormalRV.Descent.Passes.CliffordT.CliffordTChecks3

/-!
# The word table is checked

`certsOK`: every certificate of `CliffordTCerts.cert` passes `WordCert.check`, from the kernel
checks of `CliffordTChecks1–3`.  With it, `ct_cert_checked` certifies the Clifford+T policy with
no hypothesis.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Descent.Passes.CliffordT

open FormalRV.Descent.Passes.CliffordTCerts
open FormalRV.Descent.Passes.ExactQuat
open FormalRV.QParamPPM
open FormalRV.Descent.Passes

theorem certsOK : CertsOK := by
  intro e neg w h
  unfold cert at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w4p_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w4n_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w5p_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w5n_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w6p_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w6n_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w7p_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w7n_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w8p_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w8n_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w9p_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w9n_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w10p_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w10n_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w11p_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w11n_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w12p_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w12n_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w13p_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w13n_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w14p_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w14n_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w15p_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w15n_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w16p_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w16n_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w17p_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w17n_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w18p_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w18n_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w19p_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w19n_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w20p_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w20n_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w21p_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w21n_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w22p_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w22n_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w23p_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w23n_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w24p_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w24n_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w25p_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w25n_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w26p_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w26n_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w27p_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w27n_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w28p_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w28n_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w29p_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w29n_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w30p_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w30n_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w31p_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w31n_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w32p_check⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, w32n_check⟩
  · exact absurd h (by simp)

/-- Every word of the table costs at most `10⁻⁹`. -/
theorem cert_eps (e : ℕ) (neg : Bool) (w : WordCert) (h : cert e neg = some w) :
    w.eps ≤ 1 / 10 ^ 9 := by
  unfold cert at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · simp only [Option.some.injEq] at h; subst h; decide +kernel
  · exact absurd h (by simp)

/-- The table covers every depth from `4` to `32`. -/
theorem cert_some (e : ℕ) (neg : Bool) (h4 : 4 ≤ e) (h32 : e ≤ 32) : cert e neg ≠ none := by
  interval_cases e <;> cases neg <;> simp [cert]

theorem mode_drop {q : Synthesis.Request} (h : mode q = .drop) (e : ℕ) (he : q.exp = .lit e) :
    3 < e ∧ cert e q.neg = none := by
  unfold mode at h
  split at h
  · simp at h
  · rw [he] at h
    simp only at h
    split_ifs at h with h3
    split at h
    · simp at h
    · rename_i hc
      exact ⟨by omega, hc⟩

/-- ★★★ **Every request with a literal depth costs at most `2·10⁻⁹`.** -/
theorem ctEps_le (ae : FormalRV.Shor.Program.GateLang.ArrEnv) (q : Synthesis.Request)
    (hq : ∃ e, q.exp = .lit e) : ctEps ae q ≤ 2 / 10 ^ 9 := by
  obtain ⟨e, he⟩ := hq
  unfold ctEps
  cases hm : mode q with
  | phase => norm_num
  | exact => norm_num
  | word w f rest =>
    obtain ⟨e', he', hc, -⟩ := mode_word hm
    have := cert_eps e' q.neg w hc
    have h' : ((w.eps : ℚ) : ℝ) ≤ ((1 / 10 ^ 9 : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at h'
    simp only
    linarith
  | drop =>
    obtain ⟨h3, hc⟩ := mode_drop hm e he
    have h32 : 32 < e := by
      by_contra hn
      exact cert_some e q.neg (by omega) (by omega) hc
    simp only
    have ht := truncEps_le ae q
    rw [he] at ht
    simp only [FormalRV.Symbolic.NExpr.eval] at ht
    have hpi := Real.pi_le_four
    have hpow : (2 : ℝ) ^ 33 ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) (by omega)
    have hpos : (0 : ℝ) < 2 ^ 33 := by positivity
    calc truncEps ae q ≤ 4 * (Real.pi / 2 ^ e) := ht
      _ ≤ 4 * (4 / 2 ^ 33) := by
          gcongr
      _ ≤ 2 / 10 ^ 9 := by norm_num

/-- ★★★★ **The Clifford+T policy is certified**, with no hypothesis. -/
theorem ct_cert_checked (genv : FormalRV.QParamPPM.PPMGadgetEnv)
    (ae : FormalRV.Shor.Program.GateLang.ArrEnv) (dim D Bmax Rmax : Nat) :
    FormalRV.Descent.Passes.SynthCert genv ae dim D Bmax Rmax (ctPolicy ae) (ctEps ae) :=
  ct_cert genv ae D Bmax Rmax certsOK

#verify_clean certsOK
#verify_clean ctEps_le
#verify_clean ct_cert_checked

end FormalRV.Descent.Passes.CliffordT
