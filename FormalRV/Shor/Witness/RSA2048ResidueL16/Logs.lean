import FormalRV.Shor.Witness.RSA2048ResidueL16.Multipliers
import FormalRV.Shor.Witness.ResidueSystem
import FormalRV.Verifier.ProofGate

/-! # RSA-2048 residue system `RSA2048ResidueL16`: the window discrete-log table

For every prime and window product a discrete log base the prime's primitive root exists
(`exists_log`); `dwT` picks one by `Classical.choose`, indexed `(i * 506 + j) * 64 + a`, and
`dwT_law` is the `requires` table law. -/

namespace FormalRV.Shor.Witness.RSA2048ResidueL16

open FormalRV.Shor.Witness
open FormalRV.Shor.Witness.RSA2048Residue (baseH)

theorem dw_exists (n : ℕ) : ∃ e, n / 64 / 506 < 50064 →
    e < primes.getD (n / 64 / 506) 0 - 1 ∧
      gens.getD (n / 64 / 506) 0 ^ e % primes.getD (n / 64 / 506) 0 =
        winProd 5 baseH RSA2048.N 6 2028 3033 (n / 64 % 506) (n % 64) %
          primes.getD (n / 64 / 506) 0 := by
  by_cases h : n / 64 / 506 < 50064
  · obtain ⟨hp, hg⟩ := prime_and_order _ h
    obtain ⟨e, he, hpow⟩ := exists_log hp hg
      (winProd_mod_ne_zero _ h (n / 64 % 506) (Nat.mod_lt _ (by norm_num)) (n % 64)
        (Nat.mod_lt _ (by norm_num)))
    exact ⟨e, fun _ => ⟨he, hpow⟩⟩
  · exact ⟨0, fun h' => absurd h' h⟩

/-- The window discrete-log table, entry `(i * 506 + j) * 64 + a` for prime `i`, window `j`,
address `a` (the program's `DLW[(i*W1 + j)*2^w1 + a]`). -/
noncomputable def dwT (n : ℕ) : ℕ := Classical.choose (dw_exists n)

/-- The window table law. -/
theorem dwT_law : ∀ i < 50064, ∀ j < 506, ∀ a < 64,
    dwT ((i * 506 + j) * 64 + a) < primes.getD i 0 - 1 ∧
      gens.getD i 0 ^ dwT ((i * 506 + j) * 64 + a) % primes.getD i 0 =
        winProd 5 baseH RSA2048.N 6 2028 3033 j a % primes.getD i 0 := by
  intro i hi j hj a ha
  have hdiv : ((i * 506 + j) * 64 + a) / 64 / 506 = i := by omega
  have hwin : ((i * 506 + j) * 64 + a) / 64 % 506 = j := by omega
  have hmod : ((i * 506 + j) * 64 + a) % 64 = a := by omega
  have hspec : dwT ((i * 506 + j) * 64 + a) <
        primes.getD (((i * 506 + j) * 64 + a) / 64 / 506) 0 - 1 ∧
      gens.getD (((i * 506 + j) * 64 + a) / 64 / 506) 0 ^ dwT ((i * 506 + j) * 64 + a) %
          primes.getD (((i * 506 + j) * 64 + a) / 64 / 506) 0 =
        winProd 5 baseH RSA2048.N 6 2028 3033 (((i * 506 + j) * 64 + a) / 64 % 506)
            (((i * 506 + j) * 64 + a) % 64) %
          primes.getD (((i * 506 + j) * 64 + a) / 64 / 506) 0 :=
    Classical.choose_spec (dw_exists ((i * 506 + j) * 64 + a)) (by rw [hdiv]; exact hi)
  generalize dwT ((i * 506 + j) * 64 + a) = e at hspec ⊢
  rw [hdiv, hwin, hmod] at hspec
  exact hspec

#verify_clean dwT_law

end FormalRV.Shor.Witness.RSA2048ResidueL16
