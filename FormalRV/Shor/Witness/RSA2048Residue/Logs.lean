import FormalRV.Shor.Witness.RSA2048Residue.Multipliers
import Mathlib.FieldTheory.Finite.Basic
import FormalRV.Verifier.ProofGate

/-! # RSA-2048 residue system: the window discrete-log table

For every prime `p_i` and window product, a discrete log base `g_i` exists (`g_i` has order
`p_i - 1`, so its powers cover every unit mod `p_i`, and no window product is `0 mod p_i`).  `dwT`
picks one by `Classical.choose`, indexed `(i * 214 + j) * 64 + a`; `dwT_law` is the `requires`
table law. -/

namespace FormalRV.Shor.Witness.RSA2048Residue

open FormalRV.Shor.Witness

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

theorem dw_exists (n : ℕ) : ∃ e, n / 64 / 214 < 21696 →
    e < primes.getD (n / 64 / 214) 0 - 1 ∧
      gens.getD (n / 64 / 214) 0 ^ e % primes.getD (n / 64 / 214) 0 =
        winProd 5 baseH RSA2048.N 6 1152 1280 (n / 64 % 214) (n % 64) %
          primes.getD (n / 64 / 214) 0 := by
  by_cases h : n / 64 / 214 < 21696
  · obtain ⟨hp, hg⟩ := prime_and_order _ h
    obtain ⟨e, he, hpow⟩ := exists_log hp hg
      (winProd_mod_ne_zero _ h (n / 64 % 214) (Nat.mod_lt _ (by norm_num)) (n % 64)
        (Nat.mod_lt _ (by norm_num)))
    exact ⟨e, fun _ => ⟨he, hpow⟩⟩
  · exact ⟨0, fun h' => absurd h' h⟩

/-- The window discrete-log table, entry `(i * 214 + j) * 64 + a` for prime `i`, window `j`,
address `a` (the program's `DLW[(i*W1 + j)*2^w1 + a]`). -/
noncomputable def dwT (n : ℕ) : ℕ := Classical.choose (dw_exists n)

/-- The window table law: every entry is below `p_i - 1` and is a logarithm of the window
product to the base `g_i` modulo `p_i`. -/
theorem dwT_law : ∀ i < 21696, ∀ j < 214, ∀ a < 64,
    dwT ((i * 214 + j) * 64 + a) < primes.getD i 0 - 1 ∧
      gens.getD i 0 ^ dwT ((i * 214 + j) * 64 + a) % primes.getD i 0 =
        winProd 5 baseH RSA2048.N 6 1152 1280 j a % primes.getD i 0 := by
  intro i hi j hj a ha
  have hdiv : ((i * 214 + j) * 64 + a) / 64 / 214 = i := by omega
  have hwin : ((i * 214 + j) * 64 + a) / 64 % 214 = j := by omega
  have hmod : ((i * 214 + j) * 64 + a) % 64 = a := by omega
  have hspec : dwT ((i * 214 + j) * 64 + a) <
        primes.getD (((i * 214 + j) * 64 + a) / 64 / 214) 0 - 1 ∧
      gens.getD (((i * 214 + j) * 64 + a) / 64 / 214) 0 ^ dwT ((i * 214 + j) * 64 + a) %
          primes.getD (((i * 214 + j) * 64 + a) / 64 / 214) 0 =
        winProd 5 baseH RSA2048.N 6 1152 1280 (((i * 214 + j) * 64 + a) / 64 % 214)
          (((i * 214 + j) * 64 + a) % 64) % primes.getD (((i * 214 + j) * 64 + a) / 64 / 214) 0 :=
    Classical.choose_spec (dw_exists ((i * 214 + j) * 64 + a)) (by rw [hdiv]; exact hi)
  generalize dwT ((i * 214 + j) * 64 + a) = e at hspec ⊢
  rw [hdiv, hwin, hmod] at hspec
  exact hspec

#verify_clean exists_log
#verify_clean dwT_law

end FormalRV.Shor.Witness.RSA2048Residue
