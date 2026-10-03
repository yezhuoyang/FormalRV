import FormalRV.Shor.Witness.RSA2048Residue.Multipliers
import Mathlib.FieldTheory.Finite.Basic
import FormalRV.Verifier.ProofGate

/-! # RSA-2048 residue system: the discrete-log tables

For every prime `p_i` and multiplier, a discrete log base `g_i` exists (`g_i` has order `p_i - 1`,
so its powers cover every unit mod `p_i`, and no multiplier is `0 mod p_i`).  `dgT` and `dhT` pick
one by `Classical.choose`, indexed `i * 1152 + k` and `i * 128 + k`; `dgT_law` and `dhT_law` are
the `requires` table laws. -/

namespace FormalRV.Shor.Witness.RSA2048Residue

/-- Discrete logs mod a prime with a primitive root. -/
theorem exists_log {p g x : ℕ} (hp : p.Prime) (hg : orderOf (g : ZMod p) = p - 1)
    (hx : x % p ≠ 0) : ∃ e < p - 1, g ^ e % p = x % p := by
  haveI := Fact.mk hp
  have hp2 := hp.two_le
  have hg0 : (g : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, orderOf_eq_zero_iff'.mpr] at hg
    · omega
    · intro n hn; rw [zero_pow (by omega)]; exact zero_ne_one
  have hx0 : (x : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun h => hx (Nat.mod_eq_zero_of_dvd h)
  set ug := Units.mk0 (g : ZMod p) hg0
  set ux := Units.mk0 (x : ZMod p) hx0
  have hord : orderOf ug = p - 1 := by
    rw [← orderOf_units]; simpa [ug] using hg
  have hinj : Set.InjOn (fun e : ℕ => ug ^ e) (Finset.range (p - 1) : Set ℕ) := by
    intro a ha b hb hab
    exact pow_injOn_Iio_orderOf (x := ug) (by rw [hord]; simpa using ha)
      (by rw [hord]; simpa using hb) hab
  have hcard : ((Finset.range (p - 1)).image (fun e : ℕ => ug ^ e)).card =
      Fintype.card (ZMod p)ˣ := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, ZMod.card_units]
  have huniv := Finset.eq_univ_of_card _ hcard
  obtain ⟨e, he, hpow⟩ := Finset.mem_image.mp (huniv ▸ Finset.mem_univ ux)
  refine ⟨e, Finset.mem_range.mp he, ?_⟩
  have h1 : ((g ^ e : ℕ) : ZMod p) = (x : ZMod p) := by
    have := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hpow
    simpa [ug, ux] using this
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1

theorem dg_exists (n : ℕ) : ∃ e, n / 1152 < 21640 →
    e < primes.getD (n / 1152) 0 - 1 ∧ gens.getD (n / 1152) 0 ^ e % primes.getD (n / 1152) 0 =
      (5 ^ (2 ^ (n % 1152)) % RSA2048.N) % primes.getD (n / 1152) 0 := by
  by_cases h : n / 1152 < 21640
  · obtain ⟨hp, hg⟩ := prime_and_order _ h
    have hx := xs_mod_ne_zero _ h _ (Nat.mod_lt n (by norm_num))
    rw [xs_eq] at hx
    obtain ⟨e, he, hpow⟩ := exists_log hp hg hx
    exact ⟨e, fun _ => ⟨he, hpow⟩⟩
  · exact ⟨0, fun h' => absurd h' h⟩

theorem dh_exists (n : ℕ) : ∃ e, n / 128 < 21640 →
    e < primes.getD (n / 128) 0 - 1 ∧ gens.getD (n / 128) 0 ^ e % primes.getD (n / 128) 0 =
      (baseH ^ (2 ^ (n % 128)) % RSA2048.N) % primes.getD (n / 128) 0 := by
  by_cases h : n / 128 < 21640
  · obtain ⟨hp, hg⟩ := prime_and_order _ h
    have hx := ys_mod_ne_zero _ h _ (Nat.mod_lt n (by norm_num))
    rw [ys_eq] at hx
    obtain ⟨e, he, hpow⟩ := exists_log hp hg hx
    exact ⟨e, fun _ => ⟨he, hpow⟩⟩
  · exact ⟨0, fun h' => absurd h' h⟩

/-- The `g` discrete-log table, entry `i * 1152 + k` for prime `i`, multiplier `k`. -/
noncomputable def dgT (n : ℕ) : ℕ := Classical.choose (dg_exists n)

/-- The `h` discrete-log table, entry `i * 128 + k` for prime `i`, multiplier `k`. -/
noncomputable def dhT (n : ℕ) : ℕ := Classical.choose (dh_exists n)

/-- The `g` table law. -/
theorem dgT_law : ∀ i < 21640, ∀ k < 1152,
    dgT (i * 1152 + k) < primes.getD i 0 - 1 ∧
      gens.getD i 0 ^ dgT (i * 1152 + k) % primes.getD i 0 =
        (5 ^ (2 ^ k) % RSA2048.N) % primes.getD i 0 := by
  intro i hi k hk
  have hdiv : (i * 1152 + k) / 1152 = i := by omega
  have hmod : (i * 1152 + k) % 1152 = k := by omega
  have hspec : dgT (i * 1152 + k) < primes.getD ((i * 1152 + k) / 1152) 0 - 1 ∧
      gens.getD ((i * 1152 + k) / 1152) 0 ^ dgT (i * 1152 + k) %
          primes.getD ((i * 1152 + k) / 1152) 0 =
        (5 ^ (2 ^ ((i * 1152 + k) % 1152)) % RSA2048.N) %
          primes.getD ((i * 1152 + k) / 1152) 0 :=
    Classical.choose_spec (dg_exists (i * 1152 + k)) (by rw [hdiv]; exact hi)
  generalize dgT (i * 1152 + k) = e at hspec ⊢
  rw [hdiv, hmod] at hspec
  exact hspec

/-- The `h` table law. -/
theorem dhT_law : ∀ i < 21640, ∀ k < 128,
    dhT (i * 128 + k) < primes.getD i 0 - 1 ∧
      gens.getD i 0 ^ dhT (i * 128 + k) % primes.getD i 0 =
        (baseH ^ (2 ^ k) % RSA2048.N) % primes.getD i 0 := by
  intro i hi k hk
  have hdiv : (i * 128 + k) / 128 = i := by omega
  have hmod : (i * 128 + k) % 128 = k := by omega
  have hspec : dhT (i * 128 + k) < primes.getD ((i * 128 + k) / 128) 0 - 1 ∧
      gens.getD ((i * 128 + k) / 128) 0 ^ dhT (i * 128 + k) %
          primes.getD ((i * 128 + k) / 128) 0 =
        (baseH ^ (2 ^ ((i * 128 + k) % 128)) % RSA2048.N) %
          primes.getD ((i * 128 + k) / 128) 0 :=
    Classical.choose_spec (dh_exists (i * 128 + k)) (by rw [hdiv]; exact hi)
  generalize dhT (i * 128 + k) = e at hspec ⊢
  rw [hdiv, hmod] at hspec
  exact hspec

#verify_clean exists_log
#verify_clean dgT_law
#verify_clean dhT_law

end FormalRV.Shor.Witness.RSA2048Residue
