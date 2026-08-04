/-
  FormalRV.Shor.CFS.EHIdealEkeraLemma2Card — cont-86: toward the Ekerå-2023 Lemma-2 CARDINALITY bound
  `IdealBalancedCardBound ℓ m τ Δ tE` (`ekeraBalancedFactor Δ tE τ · 2^{ℓ+m} ≤ |idealBalancedJPlus ℓ m tE τ|`),
  the ONLY remaining ideal-side obligation after cont-85.

  This file lands the ELEMENTARY, self-contained geometry-of-numbers pieces (no `sorry`/`admit`/`axiom`/
  `native_decide`):
    • `not_isTBalancedTauJ_iff` — a `j` is NOT t-balanced iff `L^τ(j)` has a nonzero vector of Euclidean norm²
      `< (2^{m-tE})²` (pure negation of the `∀`-over-lattice `isTBalancedTauJ`).
    • `shortVector_a_ne_zero` — such a short vector must have `a ≠ 0` (the `a=0` vectors `(b·2^{m+ℓ},0)` are all
      long, `≥ 2^{m+ℓ} ≥ 2^{m-tE}`).
    • `shortVector_a_abs_lt` — and `|a| < 2^{(m-tE)-τ}` (from the second coordinate `a·2^τ`).

  ⚠ The full bound additionally needs: the gcd-sensitive per-`a` residue count
  (`#{j<2^{ℓ+m} : ∃b, |a·j+b·2^{m+ℓ}| < 2^{m-tE}} ≤ 2·2^{m-tE}`, the CRUX — named but not proved here), a union
  bound over `a`, and the assembly under the side condition `m ≤ ℓ+Δ` (paper `ℓ=m-Δ`).  Those are the next round.
-/
import FormalRV.Shor.CFS.EHIdealEkera2023
import FormalRV.Shor.CFS.EHIdealEkeraLemma1Tail
import FormalRV.Verifier.ProofGate
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.RingTheory.Int.Basic

namespace FormalRV.CFS

open scoped BigOperators Classical
open Finset

/-! ## §1. Bad-`j` characterization: not t-balanced ⟺ a short nonzero lattice vector. -/

/-- **Bad-`j` = a short nonzero lattice vector.**  `j` is NOT t-balanced iff `L^τ(j)` has a nonzero vector with
    Euclidean norm² `< (2^{m-tE})²` (the negation of the `∀`-over-lattice `isTBalancedTauJ`). -/
theorem not_isTBalancedTauJ_iff (ℓ m tE τ j : ℕ) :
    ¬ isTBalancedTauJ ℓ m tE τ j ↔
      ∃ v : ℤ × ℤ, inLatticeTauJ ℓ m τ j v ∧ v ≠ (0, 0)
        ∧ v.1 ^ 2 + v.2 ^ 2 < ((2 : ℤ) ^ (m - tE)) ^ 2 := by
  unfold isTBalancedTauJ
  push_neg
  rfl

/-! ## §2. `a`-range: a short lattice vector forces `a ≠ 0` and `|a| < 2^{(m-tE)-τ}`. -/

/-- **A short lattice vector has `a ≠ 0`.**  An `a = 0` lattice vector is `(b·2^{m+ℓ}, 0)`, whose norm² is
    `b²·2^{2(m+ℓ)} ≥ 2^{2(m+ℓ)} ≥ (2^{m-tE})²` when nonzero — never short. -/
theorem shortVector_a_ne_zero (ℓ m tE τ j : ℕ) (a b : ℤ)
    (hv : ((a * (j : ℤ) + b * 2 ^ (m + ℓ), a * 2 ^ τ) : ℤ × ℤ) ≠ (0, 0))
    (hshort : (a * (j : ℤ) + b * 2 ^ (m + ℓ)) ^ 2 + (a * 2 ^ τ) ^ 2 < ((2 : ℤ) ^ (m - tE)) ^ 2) :
    a ≠ 0 := by
  rintro rfl
  simp only [zero_mul, zero_add] at hv hshort
  have hb : b ≠ 0 := fun hb0 => hv (by rw [hb0]; simp)
  have h1 : (1 : ℤ) ≤ b ^ 2 := by rcases lt_or_gt_of_ne hb with h | h <;> nlinarith
  have hpow : (2 : ℤ) ^ (m - tE) ≤ (2 : ℤ) ^ (m + ℓ) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hsq : ((2 : ℤ) ^ (m - tE)) ^ 2 ≤ ((2 : ℤ) ^ (m + ℓ)) ^ 2 := by
    nlinarith [mul_self_le_mul_self (by positivity : (0:ℤ) ≤ (2:ℤ)^(m-tE)) hpow]
  have hbig : ((2 : ℤ) ^ (m + ℓ)) ^ 2 ≤ (b * (2 : ℤ) ^ (m + ℓ)) ^ 2 := by
    rw [mul_pow]
    nlinarith [h1, sq_nonneg ((2 : ℤ) ^ (m + ℓ)),
      mul_nonneg (by linarith [h1] : (0:ℤ) ≤ b ^ 2 - 1) (sq_nonneg ((2 : ℤ) ^ (m + ℓ)))]
  nlinarith [hshort, hbig, hsq]

/-- **A short lattice vector has `|a| < 2^{(m-tE)-τ}`.**  From the second coordinate `a·2^τ`:
    `(a·2^τ)² ≤ norm² < (2^{m-tE})²` gives `|a|·2^τ < 2^{m-tE}`, hence `|a| < 2^{(m-tE)-τ}` (Nat subtraction;
    `= 1` and `a=0` when `τ ≥ m-tE`). -/
theorem shortVector_a_abs_lt (ℓ m tE τ j : ℕ) (a b : ℤ)
    (hshort : (a * (j : ℤ) + b * 2 ^ (m + ℓ)) ^ 2 + (a * 2 ^ τ) ^ 2 < ((2 : ℤ) ^ (m - tE)) ^ 2) :
    |a| < (2 : ℤ) ^ ((m - tE) - τ) := by
  have h1 : (a * 2 ^ τ) ^ 2 < ((2 : ℤ) ^ (m - tE)) ^ 2 := by
    nlinarith [sq_nonneg (a * (j : ℤ) + b * 2 ^ (m + ℓ)), hshort]
  have h2 : |a| * 2 ^ τ < (2 : ℤ) ^ (m - tE) := by
    have habs : |a * 2 ^ τ| < (2 : ℤ) ^ (m - tE) := by
      by_contra hcon
      push_neg at hcon
      have hge : ((2 : ℤ) ^ (m - tE)) ^ 2 ≤ (a * 2 ^ τ) ^ 2 := by
        rw [← sq_abs (a * 2 ^ τ)]; exact pow_le_pow_left₀ (by positivity) hcon 2
      omega
    rwa [abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ (2:ℤ)^τ)] at habs
  by_cases hle : τ ≤ m - tE
  · have hsplit : (2 : ℤ) ^ (m - tE) = (2 : ℤ) ^ ((m - tE) - τ) * 2 ^ τ := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit] at h2
    exact lt_of_mul_lt_mul_right h2 (by positivity)
  · push_neg at hle
    have h0 : (m - tE) - τ = 0 := by omega
    rw [h0, pow_zero]
    by_contra hcon
    push_neg at hcon
    have hge : (2 : ℤ) ^ τ ≤ |a| * 2 ^ τ := by nlinarith [pow_pos (show (0:ℤ) < 2 by norm_num) τ, hcon]
    have hlt : (2 : ℤ) ^ (m - tE) < 2 ^ τ := pow_lt_pow_right₀ (by norm_num) hle
    omega

/-! ## §3. Step 2 reduction: a bad `j` lands in the per-`a` residue set for some bounded nonzero `a`. -/

/-- **★ Bad-`j` ⟹ bounded nonzero `a` + small first-coordinate residue.**  Combining the three lemmas above: a
    NOT-t-balanced `j` yields `a ≠ 0` with `|a| < 2^{(m-tE)-τ}` and some `b` with `|a·j + b·2^{m+ℓ}| < 2^{m-tE}`.
    So the bad set `⊆ ⋃_{a≠0, |a|<2^{(m-tE)-τ}} { j : ∃b, |a·j+b·2^{m+ℓ}| < 2^{m-tE} }`, the union whose per-`a`
    cardinality is the (gcd-sensitive) counting crux. -/
theorem bad_j_imp_exists_a (ℓ m tE τ j : ℕ) (hbad : ¬ isTBalancedTauJ ℓ m tE τ j) :
    ∃ a : ℤ, a ≠ 0 ∧ |a| < (2 : ℤ) ^ ((m - tE) - τ)
      ∧ ∃ b : ℤ, |a * (j : ℤ) + b * 2 ^ (m + ℓ)| < (2 : ℤ) ^ (m - tE) := by
  rw [not_isTBalancedTauJ_iff] at hbad
  obtain ⟨v, ⟨a, b, hv1, hv2⟩, hvne, hshort⟩ := hbad
  have hshort' : (a * (j : ℤ) + b * 2 ^ (m + ℓ)) ^ 2 + (a * 2 ^ τ) ^ 2 < ((2 : ℤ) ^ (m - tE)) ^ 2 := by
    rw [← hv1, ← hv2]; exact hshort
  have hvne' : ((a * (j : ℤ) + b * 2 ^ (m + ℓ), a * 2 ^ τ) : ℤ × ℤ) ≠ (0, 0) := by
    intro h
    exact hvne (Prod.ext_iff.mpr ⟨hv1.trans (congrArg Prod.fst h), hv2.trans (congrArg Prod.snd h)⟩)
  refine ⟨a, shortVector_a_ne_zero ℓ m tE τ j a b hvne' hshort',
    shortVector_a_abs_lt ℓ m tE τ j a b hshort', b, ?_⟩
  have h1 : (a * (j : ℤ) + b * 2 ^ (m + ℓ)) ^ 2 < ((2 : ℤ) ^ (m - tE)) ^ 2 := by
    nlinarith [sq_nonneg (a * 2 ^ τ), hshort']
  by_contra hcon
  push_neg at hcon
  have hge : ((2 : ℤ) ^ (m - tE)) ^ 2 ≤ (a * (j : ℤ) + b * 2 ^ (m + ℓ)) ^ 2 := by
    rw [← sq_abs (a * (j : ℤ) + b * 2 ^ (m + ℓ))]; exact pow_le_pow_left₀ (by positivity) hcon 2
  omega

/-! ## §4. The TIGHT gcd-sensitive per-`a` count, the union bound, and the assembly → `IdealBalancedCardBound`.

    ✅ TIGHT COUNT: the per-`a` count IS `≤ 2·2^{m-tE}` (`= 2B - g`), because `B = 2^{m-tE}` and `g = gcd(a, 2^{m+ℓ})`
    are BOTH powers of two with `g ∣ B` (for in-range `a`, `g ≤ |a| < 2^{(m-tE)-τ} ≤ B`): the centered window `(-B,B)`
    contains EXACTLY `2·(B/g) - 1` multiples of `g` (symmetric, incl. `0`), each with `g` preimages `j`, so
    `#perA = g·(2·(B/g) - 1) = 2B - g ≤ 2B` — NO `+g` boundary blowup, so the PAPER constant `m ≤ ℓ+Δ` is recovered
    (not the weaker `m+1 ≤ ℓ+Δ`). -/

/-- #{j∈[0,n): a·j ≡ y (mod n)} = gcd if gcd∣y else 0 (classical linear-congruence solution count). -/
theorem congr_fibre_count (n : ℕ) (hn : 0 < n) (a y : ℤ) :
    ((Finset.range n).filter (fun (j : ℕ) => a * (j : ℤ) ≡ y [ZMOD (n : ℤ)])).card
      = if ((Int.gcd a (n : ℤ) : ℤ) ∣ y) then (Int.gcd a (n : ℤ)) else 0 := by
  have bridge :
      ((Finset.range n).filter (fun (j : ℕ) => a * (j : ℤ) ≡ y [ZMOD (n : ℤ)])).card
        = ((Finset.Ico (0:ℤ) (n:ℤ)).filter (fun x => a * x ≡ y [ZMOD (n : ℤ)])).card := by
    apply Finset.card_bij' (fun (j : ℕ) _ => (j : ℤ)) (fun (x : ℤ) _ => x.toNat)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hj ⊢
      exact ⟨⟨by positivity, by exact_mod_cast hj.1⟩, hj.2⟩
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hx ⊢
      obtain ⟨⟨h0, hlt⟩, hmod⟩ := hx
      refine ⟨by omega, ?_⟩
      rwa [Int.toNat_of_nonneg h0]
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      simp
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_Ico] at hx
      exact Int.toNat_of_nonneg hx.1.1
  rw [bridge]
  split_ifs with hgy
  · set g : ℕ := Int.gcd a (n:ℤ) with hg_def
    have hgpos : 0 < g := by
      rw [hg_def, Int.gcd_pos_iff]; right; exact_mod_cast hn.ne'
    set a' : ℤ := a / (g:ℤ) with ha'_def
    set n' : ℤ := (n:ℤ) / (g:ℤ) with hn'_def
    set y' : ℤ := y / (g:ℤ) with hy'_def
    have hcop : Int.gcd a' n' = 1 := by
      rw [ha'_def, hn'_def, hg_def]; exact Int.gcd_div_gcd_div_gcd hgpos
    have haa : a = (g:ℤ) * a' := by
      rw [ha'_def, Int.mul_ediv_cancel']; exact Int.gcd_dvd_left a (n:ℤ)
    have hnn : (n:ℤ) = (g:ℤ) * n' := by
      rw [hn'_def, Int.mul_ediv_cancel']; exact Int.gcd_dvd_right a (n:ℤ)
    have hyy : y = (g:ℤ) * y' := by
      rw [hy'_def, Int.mul_ediv_cancel']; exact hgy
    have hgz : (g:ℤ) ≠ 0 := by exact_mod_cast hgpos.ne'
    have hn'pos : 0 < n' := by
      have hnpos : (0:ℤ) < (n:ℤ) := by exact_mod_cast hn
      have hgposz : (0:ℤ) < (g:ℤ) := by exact_mod_cast hgpos
      have hmul : (0:ℤ) < (g:ℤ) * n' := by rw [← hnn]; exact hnpos
      exact (mul_pos_iff_of_pos_left hgposz).mp hmul
    have hcop' : IsCoprime a' n' := Int.isCoprime_iff_gcd_eq_one.mpr hcop
    obtain ⟨u, v0, huv⟩ := hcop'
    have hinv : u * a' ≡ 1 [ZMOD n'] := by
      have hd : n' ∣ (1 - u * a') := ⟨v0, by linarith [huv]⟩
      exact Int.modEq_iff_dvd.mpr hd
    set v : ℤ := u * y' with hv_def
    have hequiv : ∀ x : ℤ, (a * x ≡ y [ZMOD (n:ℤ)]) ↔ (x ≡ v [ZMOD n']) := by
      intro x
      have step1 : (a * x ≡ y [ZMOD (n:ℤ)]) ↔ (a' * x ≡ y' [ZMOD n']) := by
        rw [haa, hnn, hyy, mul_assoc]; exact Int.ModEq.mul_left_cancel_iff' hgz
      rw [step1]
      constructor
      · intro h
        have h2 : u * (a' * x) ≡ u * y' [ZMOD n'] := h.mul_left u
        have h3 : (u * a') * x ≡ x [ZMOD n'] := by
          calc (u * a') * x ≡ 1 * x [ZMOD n'] := hinv.mul_right x
            _ = x := by ring
        have : x ≡ u * y' [ZMOD n'] := by
          rw [mul_assoc] at h3; exact h3.symm.trans h2
        simpa [hv_def] using this
      · intro h
        have h2 : a' * x ≡ a' * v [ZMOD n'] := h.mul_left a'
        have h3 : a' * v = (u * a') * y' := by rw [hv_def]; ring
        have h4 : (u * a') * y' ≡ 1 * y' [ZMOD n'] := hinv.mul_right y'
        have : a' * v ≡ y' [ZMOD n'] := by rw [h3]; simpa using h4
        exact h2.trans this
    have hfilter :
        ((Finset.Ico (0:ℤ) (n:ℤ)).filter (fun x => a * x ≡ y [ZMOD (n : ℤ)]))
          = ((Finset.Ico (0:ℤ) (n:ℤ)).filter (fun x => x ≡ v [ZMOD n'])) := by
      apply Finset.filter_congr; intro x _; simp only [hequiv x]
    rw [hfilter]
    have hcard := Int.Ico_filter_modEq_card (0:ℤ) (n:ℤ) hn'pos v
    have hnq : ((n:ℤ):ℚ) = (g:ℚ) * (n':ℚ) := by exact_mod_cast hnn
    have key : (⌈((↑(n:ℤ):ℚ) - (v:ℚ)) / (n':ℚ)⌉ - ⌈((↑(0:ℤ):ℚ) - (v:ℚ)) / (n':ℚ)⌉) = (g:ℤ) := by
      have hn'q : ((n':ℚ)) ≠ 0 := by
        have : (0:ℤ) < n' := hn'pos
        exact_mod_cast this.ne'
      have hrw : ((↑(n:ℤ):ℚ) - (v:ℚ)) / (n':ℚ)
               = (((↑(0:ℤ):ℚ) - (v:ℚ)) / (n':ℚ)) + (g:ℚ) := by
        rw [hnq]; field_simp; ring
      rw [hrw, Int.ceil_add_natCast]; ring
    have hgoal : (↑(#({x ∈ Finset.Ico (0:ℤ) (n:ℤ) | x ≡ v [ZMOD n']})) : ℤ) = (g:ℤ) := by
      rw [hcard, key]; exact max_eq_left (by exact_mod_cast hgpos.le)
    exact_mod_cast hgoal
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hmod
    apply hgy
    have hdvd : (n:ℤ) ∣ (y - a * x) := Int.modEq_iff_dvd.mp hmod
    have hga : (Int.gcd a (n:ℤ) : ℤ) ∣ a := Int.gcd_dvd_left a (n:ℤ)
    have hgn : (Int.gcd a (n:ℤ) : ℤ) ∣ (n:ℤ) := Int.gcd_dvd_right a (n:ℤ)
    have hgax : (Int.gcd a (n:ℤ) : ℤ) ∣ a * x := Dvd.dvd.mul_right hga x
    have hgd : (Int.gcd a (n:ℤ) : ℤ) ∣ (y - a * x) := hgn.trans hdvd
    have hsum : (Int.gcd a (n:ℤ) : ℤ) ∣ ((y - a * x) + a * x) := Dvd.dvd.add hgd hgax
    simpa using hsum

/-- Multiples of `g` in the open interval `(-B, B)` = `2·(B/g) - 1`. -/
theorem window_multiples_count (g B : ℕ) (hg : 0 < g) (hgB : g ∣ B) :
    ((Finset.Ioo (-(B : ℤ)) (B : ℤ)).filter (fun r => (g : ℤ) ∣ r)).card = 2 * (B / g) - 1 := by
  set M : ℕ := B / g with hM
  have hBg : (B : ℤ) = (M : ℤ) * (g : ℤ) := by
    have : B = M * g := (Nat.div_mul_cancel hgB).symm
    rw [this]; push_cast; ring
  have hcard :
      ((Finset.Ioo (-(B : ℤ)) (B : ℤ)).filter (fun r => (g : ℤ) ∣ r)).card
        = (Finset.Ioo (-(M : ℤ)) (M : ℤ)).card := by
    refine Finset.card_nbij' (fun r => r / g) (fun k => k * g) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_Ioo] at hr ⊢
      obtain ⟨⟨hlo, hhi⟩, hdvd⟩ := hr
      have hg' : (0:ℤ) < (g:ℤ) := by exact_mod_cast hg
      have hrq : r / (g:ℤ) * (g:ℤ) = r := Int.ediv_mul_cancel hdvd
      refine ⟨?_, ?_⟩
      · have : -(M:ℤ) * (g:ℤ) < r / (g:ℤ) * (g:ℤ) := by rw [hrq]; rw [hBg] at hlo; linarith [hlo]
        exact lt_of_mul_lt_mul_right (by linarith [this]) (le_of_lt hg')
      · have : r / (g:ℤ) * (g:ℤ) < (M:ℤ) * (g:ℤ) := by rw [hrq]; rw [hBg] at hhi; linarith [hhi]
        exact lt_of_mul_lt_mul_right this (le_of_lt hg')
    · intro k hk
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_Ioo] at hk ⊢
      obtain ⟨hlo, hhi⟩ := hk
      have hg' : (0:ℤ) < (g:ℤ) := by exact_mod_cast hg
      refine ⟨⟨?_, ?_⟩, dvd_mul_left (g:ℤ) k⟩
      · rw [hBg]; have := mul_lt_mul_of_pos_right hlo hg'; linarith [this]
      · rw [hBg]; exact mul_lt_mul_of_pos_right hhi hg'
    · intro r hr
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_Ioo] at hr
      exact Int.ediv_mul_cancel hr.2
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_Ioo] at hk
      exact Int.mul_ediv_cancel _ (by exact_mod_cast hg.ne')
  rw [hcard, Int.card_Ioo]
  have h1 : ((M : ℤ) - (-(M : ℤ)) - 1) = (2 * M - 1 : ℤ) := by ring
  rw [h1]
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · rw [hM0]; simp
  · have : (2 * (M:ℤ) - 1) = ((2 * M - 1 : ℕ) : ℤ) := by
      have h2 : 1 ≤ 2 * M := by omega
      push_cast [Nat.cast_sub h2]; ring
    rw [this, Int.toNat_natCast]

/-- The per-`a` residue set (matches `bad_j_imp_exists_a`'s witness set). -/
noncomputable def perAset (m ℓ tE : ℕ) (a : ℤ) : Finset ℕ :=
  (Finset.range (2 ^ (m + ℓ))).filter (fun (j : ℕ) => ∃ b : ℤ, |a * (j : ℤ) + b * 2 ^ (m + ℓ)| < 2 ^ (m - tE))

/-- Bridge: `∃b, |x + b·n| < B ⟺ ∃ y ∈ (-B,B), x ≡ y (mod n)`. -/
theorem exists_b_iff_modEq (n : ℕ) (x : ℤ) (B : ℤ) :
    (∃ b : ℤ, |x + b * (n : ℤ)| < B) ↔ ∃ y : ℤ, y ∈ Finset.Ioo (-B) B ∧ x ≡ y [ZMOD (n : ℤ)] := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨x + b * n, ?_, ?_⟩
    · rw [Finset.mem_Ioo]; exact ⟨(abs_lt.mp hb).1, (abs_lt.mp hb).2⟩
    · exact Int.modEq_iff_dvd.mpr ⟨b, by ring⟩
  · rintro ⟨y, hy, hxy⟩
    rw [Finset.mem_Ioo] at hy
    obtain ⟨b, hb⟩ := Int.modEq_iff_dvd.mp hxy
    refine ⟨b, ?_⟩
    have : x + b * (n : ℤ) = y := by linarith [hb]
    rw [this]; exact abs_lt.mpr ⟨hy.1, hy.2⟩

/-- **★ TIGHT per-a count** `#perA(a) ≤ 2·2^{m-tE}` (`= 2B-g`), under `g ∣ B` (from the a-range). -/
theorem perA_residue_count_le (m ℓ tE : ℕ) (hℓ : 1 ≤ ℓ) (a : ℤ)
    (hgB : Int.gcd a ((2 : ℤ) ^ (m + ℓ)) ∣ 2 ^ (m - tE)) :
    (perAset m ℓ tE a).card ≤ 2 * 2 ^ (m - tE) := by
  set n : ℕ := 2 ^ (m + ℓ) with hn_def
  set B : ℕ := 2 ^ (m - tE) with hB_def
  have hn_pos : 0 < n := by positivity
  have hncast : ((n : ℤ)) = (2 : ℤ) ^ (m + ℓ) := by rw [hn_def]; push_cast; ring
  set g : ℕ := Int.gcd a ((2 : ℤ) ^ (m + ℓ)) with hg_def
  have hgn : Int.gcd a (n : ℤ) = g := by rw [hg_def, hncast]
  have hg_pos : 0 < g := Int.gcd_pos_iff.mpr (Or.inr (pow_ne_zero _ (by norm_num)))
  have hgB' : g ∣ B := hgB
  have key : perAset m ℓ tE a
      = (Finset.Ioo (-(B : ℤ)) (B : ℤ)).biUnion
          (fun y => (Finset.range n).filter (fun (j : ℕ) => a * (j : ℤ) ≡ y [ZMOD (n : ℤ)])) := by
    ext j
    simp only [perAset, Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion]
    constructor
    · rintro ⟨hjn, hb⟩
      have hb' : ∃ b : ℤ, |a * (j : ℤ) + b * (n : ℤ)| < (B : ℤ) := by
        rcases hb with ⟨b, hbb⟩; exact ⟨b, by rw [hncast]; exact_mod_cast hbb⟩
      obtain ⟨y, hy, hxy⟩ := (exists_b_iff_modEq n (a * j) B).mp hb'
      exact ⟨y, hy, hjn, hxy⟩
    · rintro ⟨y, hy, hjn, hxy⟩
      refine ⟨hjn, ?_⟩
      obtain ⟨b, hbb⟩ := (exists_b_iff_modEq n (a * j) B).mpr ⟨y, hy, hxy⟩
      exact ⟨b, by rw [hncast] at hbb; exact_mod_cast hbb⟩
  have hdisj : ∀ y ∈ Finset.Ioo (-(B : ℤ)) B, ∀ y' ∈ Finset.Ioo (-(B : ℤ)) B, y ≠ y' →
      Disjoint ((Finset.range n).filter (fun (j : ℕ) => a * (j : ℤ) ≡ y [ZMOD (n : ℤ)]))
               ((Finset.range n).filter (fun (j : ℕ) => a * (j : ℤ) ≡ y' [ZMOD (n : ℤ)])) := by
    intro y hy y' hy' hne
    rw [Finset.disjoint_left]
    intro j hj hj'
    rw [Finset.mem_filter] at hj hj'
    apply hne
    rw [Finset.mem_Ioo] at hy hy'
    have hcong : y ≡ y' [ZMOD (n : ℤ)] := (hj.2.symm).trans hj'.2
    obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hcong
    have h2B : (2 : ℤ) * B ≤ n := by
      have hnat : 2 * B ≤ n := by
        rw [hB_def, hn_def, ← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast hnat
    have hcabs : (n : ℤ) ≤ |y' - y| := by
      rw [hc, abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ (n:ℤ))]
      have h0 : (0:ℤ) < |c| := abs_pos.mpr (by rintro rfl; simp at hc; omega)
      exact le_mul_of_one_le_right (by positivity) (by omega)
    have hlt : |y' - y| < 2 * B := by rw [abs_lt]; constructor <;> linarith
    omega
  rw [key, Finset.card_biUnion hdisj]
  have hsum : ∑ y ∈ Finset.Ioo (-(B : ℤ)) B,
        ((Finset.range n).filter (fun (j : ℕ) => a * (j : ℤ) ≡ y [ZMOD (n : ℤ)])).card
      = ∑ y ∈ Finset.Ioo (-(B : ℤ)) B, (if ((g : ℤ) ∣ y) then g else 0) := by
    apply Finset.sum_congr rfl
    intro y _
    rw [congr_fibre_count n hn_pos a y, hgn]
  rw [hsum, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul]
  have hwin : (Finset.filter (fun y => (g : ℤ) ∣ y) (Finset.Ioo (-(B : ℤ)) B)).card = 2 * (B / g) - 1 :=
    window_multiples_count g B hg_pos hgB'
  rw [hwin]
  have hBgm : B / g * g = B := Nat.div_mul_cancel hgB'
  have hfin : (2 * (B / g) - 1) * g = 2 * B - g := by
    rw [Nat.sub_mul, one_mul, mul_assoc, hBgm]
  rw [hfin]; omega

/-- For in-range nonzero `a`, `gcd(a, 2^{m+ℓ}) ∣ 2^{m-tE}` (both powers of two, `g ≤ |a| < 2^{(m-tE)-τ} ≤ B`). -/
theorem gcd_dvd_of_in_range (m ℓ tE τ : ℕ) (a : ℤ) (ha : a ≠ 0)
    (haA : |a| < (2 : ℤ) ^ ((m - tE) - τ)) :
    Int.gcd a ((2 : ℤ) ^ (m + ℓ)) ∣ 2 ^ (m - tE) := by
  set g : ℕ := Int.gcd a ((2 : ℤ) ^ (m + ℓ)) with hg
  have hgdvd : g ∣ 2 ^ (m + ℓ) := by
    have h := Int.gcd_dvd_right (a := a) (b := (2 : ℤ) ^ (m + ℓ))
    rw [← hg] at h
    have : (g : ℤ) ∣ ((2 ^ (m + ℓ) : ℕ) : ℤ) := by push_cast; exact h
    exact_mod_cast this
  obtain ⟨κ, hκle, hκ⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hgdvd
  rw [hκ]
  apply pow_dvd_pow 2
  have hgle : (g : ℤ) ≤ |a| := by
    rw [hg, Int.abs_eq_natAbs]
    have : Int.gcd a ((2 : ℤ) ^ (m + ℓ)) ≤ a.natAbs := Nat.gcd_le_left _ (Int.natAbs_pos.mpr ha)
    exact_mod_cast this
  have h2κ : (2 : ℤ) ^ κ < (2 : ℤ) ^ (m - tE) := by
    calc (2 : ℤ) ^ κ = (g : ℤ) := by rw [hκ]; push_cast; ring
      _ ≤ |a| := hgle
      _ < (2 : ℤ) ^ ((m - tE) - τ) := haA
      _ ≤ (2 : ℤ) ^ (m - tE) := by apply pow_le_pow_right₀ (by norm_num); omega
  have : κ < m - tE := by
    by_contra h
    rw [not_lt] at h
    exact absurd h2κ (not_lt.mpr (pow_le_pow_right₀ (by norm_num) h))
  omega

/-- The bad (not-t-balanced) first-register set. -/
noncomputable def badFinset (ℓ m tE τ : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ (ℓ + m))).filter (fun (j : ℕ) => ¬ isTBalancedTauJ ℓ m tE τ j)

/-- **Union bound**: `#bad ≤ 4·2^{(m-tE)-τ}·2^{m-tE}` (= `2^{2m-2(tE-1)-τ}` when `tE+τ≤m`). -/
theorem bad_card_le (m ℓ tE τ : ℕ) (hℓ : 1 ≤ ℓ) :
    (badFinset ℓ m tE τ).card ≤ 4 * 2 ^ ((m - tE) - τ) * 2 ^ (m - tE) := by
  set A : ℕ := 2 ^ ((m - tE) - τ) with hA
  set B : ℕ := 2 ^ (m - tE) with hB
  set aRange : Finset ℤ := (Finset.Ioo (-(A : ℤ)) (A : ℤ)).erase 0 with haR
  have hAcast : ((A : ℤ)) = (2 : ℤ) ^ ((m - tE) - τ) := by rw [hA]; push_cast; ring
  have hsub : badFinset ℓ m tE τ ⊆ aRange.biUnion (fun a => perAset m ℓ tE a) := by
    intro j hj
    rw [badFinset, Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨hjr, hbad⟩ := hj
    obtain ⟨a, ha0, haA, b, hab⟩ := bad_j_imp_exists_a ℓ m tE τ j hbad
    rw [Finset.mem_biUnion]
    refine ⟨a, ?_, ?_⟩
    · rw [haR, Finset.mem_erase, Finset.mem_Ioo]
      rw [← hAcast] at haA
      exact ⟨ha0, (abs_lt.mp haA).1, (abs_lt.mp haA).2⟩
    · rw [perAset, Finset.mem_filter, Finset.mem_range]
      exact ⟨by rw [Nat.add_comm m ℓ]; exact hjr, b, hab⟩
  have hAge1 : 1 ≤ A := Nat.one_le_two_pow
  calc (badFinset ℓ m tE τ).card
      ≤ (aRange.biUnion (fun a => perAset m ℓ tE a)).card := Finset.card_le_card hsub
    _ ≤ ∑ a ∈ aRange, (perAset m ℓ tE a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ aRange, 2 * B := by
        apply Finset.sum_le_sum
        intro a ha
        rw [haR, Finset.mem_erase, Finset.mem_Ioo] at ha
        apply perA_residue_count_le m ℓ tE hℓ a
        apply gcd_dvd_of_in_range m ℓ tE τ a ha.1
        rw [← hAcast, abs_lt]; exact ⟨ha.2.1, ha.2.2⟩
    _ = aRange.card * (2 * B) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (2 * A) * (2 * B) := by
        apply Nat.mul_le_mul_right
        have h1 : aRange.card ≤ (Finset.Ioo (-(A : ℤ)) (A : ℤ)).card :=
          Finset.card_le_card (Finset.erase_subset _ _)
        have h2 : (Finset.Ioo (-(A : ℤ)) (A : ℤ)).card ≤ 2 * A := by
          rw [Int.card_Ioo]; apply Int.toNat_le.mpr; push_cast; linarith
        omega
    _ = 4 * A * B := by ring

/-- **★★ `IdealBalancedCardBound` at the PAPER constant `m ≤ ℓ+Δ`** (tight count, no factor-2 loss). -/
theorem IdealBalancedCardBound_closed (ℓ m τ Δ tE : ℕ)
    (hℓ : 1 ≤ ℓ) (hτtE : tE + τ ≤ m) (hmld : m ≤ ℓ + Δ) :
    IdealBalancedCardBound ℓ m τ Δ tE := by
  unfold IdealBalancedCardBound
  have hcardsum : (idealBalancedJPlus ℓ m tE τ).card + (badFinset ℓ m tE τ).card = 2 ^ (ℓ + m) := by
    unfold idealBalancedJPlus badFinset
    rw [Finset.filter_card_add_filter_neg_card_eq_card, Finset.card_range]
  have hbalR : ((idealBalancedJPlus ℓ m tE τ).card : ℝ)
      = (2 : ℝ) ^ (ℓ + m) - ((badFinset ℓ m tE τ).card : ℝ) := by
    have h : ((idealBalancedJPlus ℓ m tE τ).card : ℝ) + ((badFinset ℓ m tE τ).card : ℝ)
        = (2 : ℝ) ^ (ℓ + m) := by rw [← Nat.cast_add, hcardsum]; push_cast; ring
    linarith
  rw [hbalR]
  unfold ekeraBalancedFactor
  set E : ℤ := (Δ : ℤ) - 2 * ((tE : ℤ) - 1) - (τ : ℤ) with hE
  have hbadle : ((badFinset ℓ m tE τ).card : ℝ) ≤ (2 : ℝ) ^ (ℓ + m) := by
    have : (badFinset ℓ m tE τ).card ≤ 2 ^ (ℓ + m) := by
      unfold badFinset
      calc _ ≤ (Finset.range (2 ^ (ℓ + m))).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 ^ (ℓ + m) := Finset.card_range _
    calc ((badFinset ℓ m tE τ).card : ℝ) ≤ ((2 ^ (ℓ + m) : ℕ) : ℝ) := by exact_mod_cast this
      _ = (2 : ℝ) ^ (ℓ + m) := by push_cast; ring
  by_cases htriv : (1 - (2 : ℝ) ^ E) ≤ 0
  · rw [max_eq_left htriv, zero_mul]
    linarith
  · rw [not_le] at htriv
    rw [max_eq_right (le_of_lt htriv)]
    have hbadbound : ((badFinset ℓ m tE τ).card : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℤ) + m + E) := by
      have h1 := bad_card_le m ℓ tE τ hℓ
      have hKcast : ((4 * 2 ^ ((m - tE) - τ) * 2 ^ (m - tE) : ℕ) : ℝ)
          = (2 : ℝ) ^ (2 + ((m - tE) - τ) + (m - tE)) := by
        push_cast
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]
      have hle : ((2 + ((m - tE) - τ) + (m - tE) : ℕ) : ℤ) ≤ (ℓ : ℤ) + m + E := by
        rw [hE]; omega
      calc ((badFinset ℓ m tE τ).card : ℝ)
          ≤ ((4 * 2 ^ ((m - tE) - τ) * 2 ^ (m - tE) : ℕ) : ℝ) := by exact_mod_cast h1
        _ = (2 : ℝ) ^ (2 + ((m - tE) - τ) + (m - tE)) := hKcast
        _ = (2 : ℝ) ^ ((2 + ((m - tE) - τ) + (m - tE) : ℕ) : ℤ) := by rw [zpow_natCast]
        _ ≤ (2 : ℝ) ^ ((ℓ : ℤ) + m + E) := by apply zpow_le_zpow_right₀ (by norm_num) hle
    have hmul : (2 : ℝ) ^ E * (2 : ℝ) ^ (ℓ + m) = (2 : ℝ) ^ ((ℓ : ℤ) + m + E) := by
      rw [show ((2 : ℝ) ^ (ℓ + m)) = (2 : ℝ) ^ ((ℓ + m : ℕ) : ℤ) by rw [zpow_natCast],
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; push_cast; ring
    nlinarith [hbadbound, hmul]

/-- **★ Ideal Lemma 2 CLOSED** at paper constants (no carried cardinality hypothesis). -/
theorem IdealLemma2BalancedPlus_closed (ℓ m d τ Δ tE : ℕ)
    (hℓ : 1 ≤ ℓ) (hτtE : tE + τ ≤ m) (hmld : m ≤ ℓ + Δ) :
    IdealLemma2BalancedPlus ℓ m d τ Δ tE (idealBalancedJPlus ℓ m tE τ) :=
  IdealLemma2BalancedPlus_of_card ℓ m d τ Δ tE
    (IdealBalancedCardBound_closed ℓ m τ Δ tE hℓ hτtE hmld)

#verify_clean not_isTBalancedTauJ_iff
#verify_clean shortVector_a_ne_zero
#verify_clean shortVector_a_abs_lt
#verify_clean bad_j_imp_exists_a
#verify_clean perA_residue_count_le
#verify_clean bad_card_le
#verify_clean IdealBalancedCardBound_closed
#verify_clean IdealLemma2BalancedPlus_closed

end FormalRV.CFS

#verify_clean FormalRV.CFS.congr_fibre_count
#verify_clean FormalRV.CFS.window_multiples_count
#verify_clean FormalRV.CFS.exists_b_iff_modEq
#verify_clean FormalRV.CFS.gcd_dvd_of_in_range
