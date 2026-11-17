import FormalRV.Shor.Witness.RSA2048ResidueAB.Primes
import FormalRV.Shor.Witness.RSA2048BaseH
import FormalRV.Shor.Witness.WindowProducts
import FormalRV.Verifier.ProofGate

/-! # RSA-2048 residue system `RSA2048ResidueAB`: the window products and the prime condition

The exponentiation is `g^x * h^y mod N` with `g = 5`, `x` of `mx = 1152` bits, `y` of `my = 128` bits
and `h = RSA2048Residue.baseH = g^(-d) mod N`. Loop 1 reads the exponent word in `W1 = 214` windows
of `w1 = 6` bits; no window straddles `mx` (`6 ∣ 1152`), so row `j` is the powers of one base
`winBase j`, computed by square-and-multiply (`pmAux`). The windowed prime condition is one kernel
gcd per row: `Nat.Coprime (∏ primes) (winRow j)`. -/

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace FormalRV.Shor.Witness.RSA2048ResidueAB

open FormalRV.Shor.Witness
open FormalRV.Shor.Witness.RSA2048Residue (baseH)

/-- The base of window row `j`: `5^(2^(6j)) mod N` below `mx` (`j < 192`), and
`h^(2^(6j - 1152)) mod N` from there on. -/
def winBase (j : ℕ) : ℕ :=
  if j < 192 then pmAux (j * 6 + 1) (5 % RSA2048.N) (2 ^ (j * 6)) RSA2048.N 1 % RSA2048.N
  else pmAux (j * 6 - 1152 + 1) (baseH % RSA2048.N) (2 ^ (j * 6 - 1152)) RSA2048.N 1 % RSA2048.N

theorem winBase_eq (j : ℕ) :
    winBase j = if j < 192 then 5 ^ (2 ^ (j * 6)) % RSA2048.N
      else baseH ^ (2 ^ (j * 6 - 1152)) % RSA2048.N := by
  unfold winBase
  split_ifs
  · exact pmAux_eq _ _ _ _ (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
  · exact pmAux_eq _ _ _ _ (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))

/-- The product of the 64 values of window row `j`. -/
def winRow (j : ℕ) : ℕ :=
  ((List.range 64).map fun a => winBase j ^ (a % 2 ^ min 6 (1280 - j * 6)) % RSA2048.N).prod

private theorem window_g00 : ∀ j < 23, 0 ≤ j → Nat.Coprime primes.prod (winRow j) := by
  simp only [primes, certs_def, List.map_append, List.prod_append]
  decide +kernel

private theorem window_g01 : ∀ j < 46, 23 ≤ j → Nat.Coprime primes.prod (winRow j) := by
  simp only [primes, certs_def, List.map_append, List.prod_append]
  decide +kernel

private theorem window_g02 : ∀ j < 69, 46 ≤ j → Nat.Coprime primes.prod (winRow j) := by
  simp only [primes, certs_def, List.map_append, List.prod_append]
  decide +kernel

private theorem window_g03 : ∀ j < 92, 69 ≤ j → Nat.Coprime primes.prod (winRow j) := by
  simp only [primes, certs_def, List.map_append, List.prod_append]
  decide +kernel

private theorem window_g04 : ∀ j < 115, 92 ≤ j → Nat.Coprime primes.prod (winRow j) := by
  simp only [primes, certs_def, List.map_append, List.prod_append]
  decide +kernel

private theorem window_g05 : ∀ j < 138, 115 ≤ j → Nat.Coprime primes.prod (winRow j) := by
  simp only [primes, certs_def, List.map_append, List.prod_append]
  decide +kernel

private theorem window_g06 : ∀ j < 161, 138 ≤ j → Nat.Coprime primes.prod (winRow j) := by
  simp only [primes, certs_def, List.map_append, List.prod_append]
  decide +kernel

private theorem window_g07 : ∀ j < 184, 161 ≤ j → Nat.Coprime primes.prod (winRow j) := by
  simp only [primes, certs_def, List.map_append, List.prod_append]
  decide +kernel

private theorem window_g08 : ∀ j < 207, 184 ≤ j → Nat.Coprime primes.prod (winRow j) := by
  simp only [primes, certs_def, List.map_append, List.prod_append]
  decide +kernel

private theorem window_g09 : ∀ j < 214, 207 ≤ j → Nat.Coprime primes.prod (winRow j) := by
  simp only [primes, certs_def, List.map_append, List.prod_append]
  decide +kernel

/-- The windowed prime condition, one kernel gcd per window row (rows in groups of 23). -/
theorem window_condition : ∀ j < 214, Nat.Coprime primes.prod (winRow j) := by
  intro j hj
  by_cases h00 : j < 23
  · exact window_g00 j h00 (by omega)
  by_cases h01 : j < 46
  · exact window_g01 j h01 (by omega)
  by_cases h02 : j < 69
  · exact window_g02 j h02 (by omega)
  by_cases h03 : j < 92
  · exact window_g03 j h03 (by omega)
  by_cases h04 : j < 115
  · exact window_g04 j h04 (by omega)
  by_cases h05 : j < 138
  · exact window_g05 j h05 (by omega)
  by_cases h06 : j < 161
  · exact window_g06 j h06 (by omega)
  by_cases h07 : j < 184
  · exact window_g07 j h07 (by omega)
  by_cases h08 : j < 207
  · exact window_g08 j h08 (by omega)
  exact window_g09 j hj (by omega)

/-- A window product is the corresponding power of its row's base. -/
theorem winProd_eq_winBase_pow (j a : ℕ) :
    winProd 5 baseH RSA2048.N 6 1152 1280 j a =
      winBase j ^ (a % 2 ^ min 6 (1280 - j * 6)) % RSA2048.N := by
  have hN : 1 < RSA2048.N := lt_of_lt_of_le (by norm_num) RSA2048.size_clauses.2.2.1
  rw [winBase_eq]
  split_ifs with hj
  · rw [winProd_of_le (N := RSA2048.N) (w := 6) (mx := 1152) (j := j) 5 baseH 1280 a hN
        (show (j + 1) * 6 ≤ 1152 by omega), show min 6 (1280 - j * 6) = 6 by omega]
  · rw [winProd_of_ge (N := RSA2048.N) (w := 6) (mx := 1152) (j := j) 5 baseH 1280 a hN
      (show 1152 ≤ j * 6 by omega)]

/-- No residue-system prime divides a window product. -/
theorem winProd_mod_ne_zero : ∀ i < 22658, ∀ j < 214, ∀ a < 64,
    winProd 5 baseH RSA2048.N 6 1152 1280 j a % primes.getD i 0 ≠ 0 := by
  intro i hi j hj a ha h0
  have hrow : winProd 5 baseH RSA2048.N 6 1152 1280 j a ∣ winRow j := by
    rw [winProd_eq_winBase_pow]
    unfold winRow
    exact List.dvd_prod (List.mem_map.mpr ⟨a, List.mem_range.mpr ha, rfl⟩)
  have h := Nat.dvd_gcd (primes_dvd_prod i hi) ((Nat.dvd_of_mod_eq_zero h0).trans hrow)
  rw [window_condition j hj] at h
  exact (prime_and_order i hi).1.one_lt.ne' (Nat.dvd_one.mp h)

#verify_clean winBase_eq
#verify_clean window_condition
#verify_clean winProd_eq_winBase_pow
#verify_clean winProd_mod_ne_zero

end FormalRV.Shor.Witness.RSA2048ResidueAB
