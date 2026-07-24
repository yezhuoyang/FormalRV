/-
  FormalRV.CFS.EHNoWrapInterval — the no-wrap interval / injectivity lemmas for the EH integer target
  `e = x − y·d` (`x < 2^(ℓ+m)`, `y < 2^ℓ`).

  These are the reusable arithmetic core of the no-wrap reduction: under `EHNoWrap` (window `≤ r`), two
  domain points with congruent integer targets mod `r` have EQUAL integer targets — i.e. the integers
  `e = x − y·d` do not collide modulo `r`, so the group fibres (indexed by `e mod r`) biject with the EH
  integer-`e` fibres.  Generic (no `EHWeldSetting`); reuse `Int.ModEq` API only.  No `sorry`/axioms/native.
-/
import FormalRV.Shor.CFS.ArithPrelude
import FormalRV.Verifier.ProofGate

namespace FormalRV.CFS.EHNoWrapInterval

/-- **Window-injectivity (generic Int).**  If `e1 ≡ e2 [ZMOD r]` and `|e1 − e2| < r`, then `e1 = e2`
    (the only multiple of `r` of magnitude `< r` is `0`). -/
theorem int_eq_of_modEq_of_window (r e1 e2 : ℤ)
    (hmod : e1 ≡ e2 [ZMOD r]) (hlt : |e1 - e2| < r) : e1 = e2 := by
  by_contra hne
  have hsub : e1 - e2 ≠ 0 := sub_ne_zero.mpr hne
  have hd : r ∣ (e1 - e2) := dvd_sub_comm.mp hmod.dvd
  have hpos : 0 < |e1 - e2| := abs_pos.mpr hsub
  have hdabs : r ∣ |e1 - e2| := (dvd_abs r (e1 - e2)).mpr hd
  exact absurd (Int.le_of_dvd hpos hdabs) (not_le.mpr hlt)

/-- **EH integer-target window.**  For `x < 2^(ℓ+m)`, `y < 2^ℓ`, `0 < d`, the integer `e = x − y·d`
    lies in the open window `(-(2^ℓ·d), 2^(ℓ+m))`. -/
theorem ehTarget_window (ℓ m d x y : ℕ) (hx : x < 2 ^ (ℓ + m)) (hy : y < 2 ^ ℓ) (hd : 0 < d) :
    -((2 : ℤ) ^ ℓ * d) < (x : ℤ) - (y : ℤ) * (d : ℤ)
      ∧ (x : ℤ) - (y : ℤ) * (d : ℤ) < (2 : ℤ) ^ (ℓ + m) := by
  have hxZ : (x : ℤ) < (2 : ℤ) ^ (ℓ + m) := by exact_mod_cast hx
  have hyZ : (y : ℤ) < (2 : ℤ) ^ ℓ := by exact_mod_cast hy
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  have hx0 : (0 : ℤ) ≤ (x : ℤ) := Int.natCast_nonneg x
  refine ⟨?_, ?_⟩
  · have : (y : ℤ) * (d : ℤ) < (2 : ℤ) ^ ℓ * (d : ℤ) := mul_lt_mul_of_pos_right hyZ hdZ
    linarith
  · have : (0 : ℤ) ≤ (y : ℤ) * (d : ℤ) := by positivity
    linarith

/-- **No-wrap target injectivity.**  Under `EHNoWrap` (`2^(ℓ+m) + 2^ℓ·d ≤ r`), two EH domain points
    with `ehTarget`-congruent integer targets mod `r` have EQUAL integer targets. -/
theorem noWrap_ehTarget_inj (ℓ m d r x₁ y₁ x₂ y₂ : ℕ)
    (hnw : 2 ^ (ℓ + m) + 2 ^ ℓ * d ≤ r)
    (hx₁ : x₁ < 2 ^ (ℓ + m)) (hy₁ : y₁ < 2 ^ ℓ) (hx₂ : x₂ < 2 ^ (ℓ + m)) (hy₂ : y₂ < 2 ^ ℓ)
    (hd : 0 < d)
    (hmod : ((x₁ : ℤ) - (y₁ : ℤ) * (d : ℤ)) ≡ ((x₂ : ℤ) - (y₂ : ℤ) * (d : ℤ)) [ZMOD (r : ℤ)]) :
    (x₁ : ℤ) - (y₁ : ℤ) * (d : ℤ) = (x₂ : ℤ) - (y₂ : ℤ) * (d : ℤ) := by
  obtain ⟨hlo₁, hhi₁⟩ := ehTarget_window ℓ m d x₁ y₁ hx₁ hy₁ hd
  obtain ⟨hlo₂, hhi₂⟩ := ehTarget_window ℓ m d x₂ y₂ hx₂ hy₂ hd
  have hrZ : ((2 : ℤ) ^ (ℓ + m) + 2 ^ ℓ * (d : ℤ)) ≤ (r : ℤ) := by exact_mod_cast hnw
  refine int_eq_of_modEq_of_window (r : ℤ) _ _ hmod ?_
  rw [abs_lt]
  constructor <;> linarith

#verify_clean FormalRV.CFS.EHNoWrapInterval.int_eq_of_modEq_of_window
#verify_clean FormalRV.CFS.EHNoWrapInterval.ehTarget_window
#verify_clean FormalRV.CFS.EHNoWrapInterval.noWrap_ehTarget_inj

end FormalRV.CFS.EHNoWrapInterval
