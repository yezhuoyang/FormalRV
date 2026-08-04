/-
  FormalRV.CFS.GroupResidue — generic cyclic-group residue arithmetic for the direct modulo-`r` EH
  group-fibre analysis.  NO dependency on `EHWeldSetting` / `EkeraHastadFaithfulOracleWeld`; pure
  `Nat.ModEq` facts about a period `r` (`g^r ≡ 1 [MOD N]`).

  Contents:
    • `groupTarget_eq_gpow` — the EH group target is a pure power of `g` (eliminate `y_inv`).
    • `gpow_mod_eq_of_exp_mod` — `g^·` mod `N` depends only on the exponent mod the period `r`.
    • `gpow_mod_eq_iff_exp_mod_of_minimal` — when `r` is the TRUE order (minimality), distinct residues
      `< r` give distinct group elements: the subgroup residue ↔ group element injection.

  Reuse only: `Nat.ModEq` API (`pow`, `mul_left`, `mul_right`, `div_add_mod`).  No `sorry`/axioms/native.
-/
import FormalRV.Shor.CFS.ArithPrelude
import FormalRV.Verifier.ProofGate

namespace FormalRV.CFS.GroupResidue

/-- **The EH group target is a pure power of `g` (exact).**  Given `g^d · y_inv ≡ 1 [MOD N]`,
    `g^r ≡ 1 [MOD N]`, `0 < r`:  `(g^x · y_inv^y) % N = g^(x + d·y·(r-1)) % N`.
    Eliminates `y_inv` via inverse-uniqueness mod `N` (`y_inv^y ≡ g^(d·y·(r-1))`). -/
theorem groupTarget_eq_gpow (g y_inv N d r x y : ℕ)
    (h_inv : g ^ d * y_inv ≡ 1 [MOD N]) (h_period : g ^ r ≡ 1 [MOD N]) (hr : 0 < r) :
    (g ^ x * y_inv ^ y) % N = g ^ (x + d * y * (r - 1)) % N := by
  have hyy : y_inv ^ y * g ^ (d * y) ≡ 1 [MOD N] := by
    have e1 : y_inv ^ y * g ^ (d * y) = (y_inv * g ^ d) ^ y := by
      rw [mul_pow y_inv (g ^ d) y, Nat.pow_mul g d y]
    rw [e1]
    calc (y_inv * g ^ d) ^ y
        ≡ 1 ^ y [MOD N] := Nat.ModEq.pow y (by rw [mul_comm]; exact h_inv)
      _ = 1 := one_pow y
  have hexp : d * y * (r - 1) + d * y = r * (d * y) := by
    have h1 : r - 1 + 1 = r := by omega
    calc d * y * (r - 1) + d * y
        = d * y * (r - 1 + 1) := by ring
      _ = d * y * r := by rw [h1]
      _ = r * (d * y) := by ring
  have hgg : g ^ (d * y * (r - 1)) * g ^ (d * y) ≡ 1 [MOD N] := by
    calc g ^ (d * y * (r - 1)) * g ^ (d * y)
        = g ^ (d * y * (r - 1) + d * y) := (pow_add g _ _).symm
      _ = (g ^ r) ^ (d * y) := by rw [hexp, Nat.pow_mul]
      _ ≡ 1 ^ (d * y) [MOD N] := Nat.ModEq.pow (d * y) h_period
      _ = 1 := one_pow _
  have hyinv : y_inv ^ y ≡ g ^ (d * y * (r - 1)) [MOD N] := by
    calc y_inv ^ y
        = y_inv ^ y * 1 := (mul_one _).symm
      _ ≡ y_inv ^ y * (g ^ (d * y * (r - 1)) * g ^ (d * y)) [MOD N] :=
          Nat.ModEq.mul_left _ hgg.symm
      _ = (y_inv ^ y * g ^ (d * y)) * g ^ (d * y * (r - 1)) := by ring
      _ ≡ 1 * g ^ (d * y * (r - 1)) [MOD N] := Nat.ModEq.mul_right _ hyy
      _ = g ^ (d * y * (r - 1)) := one_mul _
  have hfinal : g ^ x * y_inv ^ y ≡ g ^ (x + d * y * (r - 1)) [MOD N] := by
    calc g ^ x * y_inv ^ y
        ≡ g ^ x * g ^ (d * y * (r - 1)) [MOD N] := Nat.ModEq.mul_left _ hyinv
      _ = g ^ (x + d * y * (r - 1)) := by rw [pow_add]
  exact hfinal

/-- **`g^·` mod `N` is `r`-periodic in the exponent.**  `g^E ≡ g^(E % r) [MOD N]`. -/
theorem gpow_modEq_gpow_mod (g r N : ℕ) (h_period : g ^ r ≡ 1 [MOD N]) (E : ℕ) :
    g ^ E ≡ g ^ (E % r) [MOD N] := by
  conv_lhs => rw [← Nat.div_add_mod E r]
  rw [pow_add, Nat.pow_mul]
  calc (g ^ r) ^ (E / r) * g ^ (E % r)
      ≡ 1 ^ (E / r) * g ^ (E % r) [MOD N] := Nat.ModEq.mul_right _ (Nat.ModEq.pow _ h_period)
    _ = g ^ (E % r) := by rw [one_pow, one_mul]

/-- **Layer 2.1 — exponent mod `r` controls `g^·` mod `N`.**  If `E1 % r = E2 % r` then
    `g^E1 % N = g^E2 % N`. -/
theorem gpow_mod_eq_of_exp_mod (g r N : ℕ) (h_period : g ^ r ≡ 1 [MOD N])
    (E1 E2 : ℕ) (h : E1 % r = E2 % r) :
    g ^ E1 % N = g ^ E2 % N := by
  have h1 : g ^ E1 ≡ g ^ (E1 % r) [MOD N] := gpow_modEq_gpow_mod g r N h_period E1
  have h2 : g ^ E2 ≡ g ^ (E2 % r) [MOD N] := gpow_modEq_gpow_mod g r N h_period E2
  calc g ^ E1 % N = g ^ (E1 % r) % N := h1
    _ = g ^ (E2 % r) % N := by rw [h]
    _ = g ^ E2 % N := h2.symm

/-- **Layer 2.2 — residue ↔ group element injection (true order).**  If `r` is the minimal positive
    period of `g` mod `N`, then distinct residues `< r` give distinct group elements:
    `g^e1 % N = g^e2 % N → e1 = e2` for `e1, e2 < r`.  (`g^· % N` is injective on `[0, r)`.) -/
theorem gpow_mod_eq_injective_on_residues_of_minimal
    (g r N : ℕ) (h_period : g ^ r ≡ 1 [MOD N]) (_hr : 0 < r)
    (h_min : ∀ s, 0 < s → s < r → ¬ (g ^ s ≡ 1 [MOD N]))
    (e1 e2 : ℕ) (h1 : e1 < r) (h2 : e2 < r) (heq : g ^ e1 % N = g ^ e2 % N) :
    e1 = e2 := by
  -- One-directional core: `a ≤ b < r` and equal group elements ⇒ `a = b`.
  have aux : ∀ a b, b < r → a ≤ b → g ^ a % N = g ^ b % N → a = b := by
    intro a b hb hab haeq
    by_contra hne
    have hlt : a < b := lt_of_le_of_ne hab hne
    have haeqM : g ^ a ≡ g ^ b [MOD N] := haeq
    have hunit : g ^ a * g ^ (r - a) ≡ 1 [MOD N] := by
      rw [← pow_add, show a + (r - a) = r by omega]; exact h_period
    have key : g ^ (b - a) * (g ^ a * g ^ (r - a)) = g ^ b * g ^ (r - a) := by
      rw [← mul_assoc, ← pow_add, show (b - a) + a = b by omega]
    have hcancel : g ^ (b - a) ≡ 1 [MOD N] := by
      calc g ^ (b - a)
          = g ^ (b - a) * 1 := (mul_one _).symm
        _ ≡ g ^ (b - a) * (g ^ a * g ^ (r - a)) [MOD N] := Nat.ModEq.mul_left _ hunit.symm
        _ = g ^ b * g ^ (r - a) := key
        _ ≡ g ^ a * g ^ (r - a) [MOD N] := Nat.ModEq.mul_right _ haeqM.symm
        _ ≡ 1 [MOD N] := hunit
    exact h_min (b - a) (by omega) (by omega) hcancel
  rcases le_total e1 e2 with hle | hle
  · exact aux e1 e2 h2 hle heq
  · exact (aux e2 e1 h1 hle heq.symm).symm

/-- Backwards-compatible alias for the previous (misleading) name. -/
alias gpow_mod_eq_iff_exp_mod_of_minimal := gpow_mod_eq_injective_on_residues_of_minimal

/-- **Layer 3 core (generic) — exponent residue ↔ group element.**  Under minimality, for `ρ < r`:
    `g^E % N = g^ρ % N ↔ E % r = ρ`.  The reusable bridge that turns a group-fibre membership condition
    into a residue-class condition.  (`←` is `gpow_mod_eq_of_exp_mod`; `→` reduces both exponents mod `r`
    and applies the residue injection.) -/
theorem gpow_mod_eq_iff_residue (g r N : ℕ) (h_period : g ^ r ≡ 1 [MOD N]) (hr : 0 < r)
    (h_min : ∀ s, 0 < s → s < r → ¬ (g ^ s ≡ 1 [MOD N]))
    (E ρ : ℕ) (hρ : ρ < r) :
    g ^ E % N = g ^ ρ % N ↔ E % r = ρ := by
  constructor
  · intro h
    have hred : g ^ (E % r) % N = g ^ (ρ % r) % N :=
      calc g ^ (E % r) % N = g ^ E % N := (gpow_modEq_gpow_mod g r N h_period E).symm
        _ = g ^ ρ % N := h
        _ = g ^ (ρ % r) % N := gpow_modEq_gpow_mod g r N h_period ρ
    have hinj := gpow_mod_eq_injective_on_residues_of_minimal g r N h_period hr h_min
      (E % r) (ρ % r) (Nat.mod_lt _ hr) (Nat.mod_lt _ hr) hred
    rwa [Nat.mod_eq_of_lt hρ] at hinj
  · intro h
    exact gpow_mod_eq_of_exp_mod g r N h_period E ρ (by rw [h, Nat.mod_eq_of_lt hρ])

#verify_clean FormalRV.CFS.GroupResidue.groupTarget_eq_gpow
#verify_clean FormalRV.CFS.GroupResidue.gpow_mod_eq_of_exp_mod
#verify_clean FormalRV.CFS.GroupResidue.gpow_mod_eq_injective_on_residues_of_minimal
#verify_clean FormalRV.CFS.GroupResidue.gpow_mod_eq_iff_residue

end FormalRV.CFS.GroupResidue

#verify_clean FormalRV.CFS.GroupResidue.gpow_modEq_gpow_mod
