import FormalRV.Shor.Witness.RSA2048ResidueAB.Primes
import FormalRV.Shor.Witness.RSA2048BaseH
import FormalRV.Shor.Witness.WindowProducts
import FormalRV.Shor.Witness.ResidueSystem
import FormalRV.Verifier.ProofGate

/-! # RSA-2048 residue system `RSA2048ResidueAB`: the window products and the prime condition

The exponentiation is `g^x * h^y mod N` with `g = 5`, `x` of `mx = 1152` bits, `y` of `my = 128`
bits and `h = RSA2048Residue.baseH = g^(-d) mod N`. Loop 1 reads the exponent word in `W1 = 214`
windows of `w1 = 6` bits; no window straddles `mx` (`6 ∣ 1152`), so row `j` is the powers of one
base `winBase j`, computed by square-and-multiply (`pmAux`). The windowed prime condition
`Nat.Coprime (∏ primes) (winRow j)` is checked by one kernel gcd for each chunk of primes and group of
rows: the chunk's product against the rows' product reduced by it (`coprime_prod_of_gcd_mod`). -/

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

/-- The product of each chunk's primes. -/
private def chunkProds : List ℕ := [
  (Chunk000.certs.map (·.1)).prod,
  (Chunk001.certs.map (·.1)).prod,
  (Chunk002.certs.map (·.1)).prod,
  (Chunk003.certs.map (·.1)).prod,
  (Chunk004.certs.map (·.1)).prod,
  (Chunk005.certs.map (·.1)).prod,
  (Chunk006.certs.map (·.1)).prod,
  (Chunk007.certs.map (·.1)).prod,
  (Chunk008.certs.map (·.1)).prod,
  (Chunk009.certs.map (·.1)).prod,
  (Chunk010.certs.map (·.1)).prod,
  (Chunk011.certs.map (·.1)).prod,
  (Chunk012.certs.map (·.1)).prod,
  (Chunk013.certs.map (·.1)).prod,
  (Chunk014.certs.map (·.1)).prod,
  (Chunk015.certs.map (·.1)).prod,
  (Chunk016.certs.map (·.1)).prod,
  (Chunk017.certs.map (·.1)).prod,
  (Chunk018.certs.map (·.1)).prod,
  (Chunk019.certs.map (·.1)).prod,
  (Chunk020.certs.map (·.1)).prod,
  (Chunk021.certs.map (·.1)).prod,
  (Chunk022.certs.map (·.1)).prod,
  (Chunk023.certs.map (·.1)).prod,
  (Chunk024.certs.map (·.1)).prod,
  (Chunk025.certs.map (·.1)).prod,
  (Chunk026.certs.map (·.1)).prod,
  (Chunk027.certs.map (·.1)).prod,
  (Chunk028.certs.map (·.1)).prod,
  (Chunk029.certs.map (·.1)).prod,
  (Chunk030.certs.map (·.1)).prod,
  (Chunk031.certs.map (·.1)).prod,
  (Chunk032.certs.map (·.1)).prod,
  (Chunk033.certs.map (·.1)).prod,
  (Chunk034.certs.map (·.1)).prod,
  (Chunk035.certs.map (·.1)).prod,
  (Chunk036.certs.map (·.1)).prod,
  (Chunk037.certs.map (·.1)).prod,
  (Chunk038.certs.map (·.1)).prod,
  (Chunk039.certs.map (·.1)).prod,
  (Chunk040.certs.map (·.1)).prod,
  (Chunk041.certs.map (·.1)).prod,
  (Chunk042.certs.map (·.1)).prod,
  (Chunk043.certs.map (·.1)).prod,
  (Chunk044.certs.map (·.1)).prod,
  (Chunk045.certs.map (·.1)).prod]

private theorem window_g00 : chunkProds.all
    (fun c => Nat.gcd c (((List.range' 0 23).map winRow).prod % c) == 1) = true := by
  decide +kernel

private theorem window_g01 : chunkProds.all
    (fun c => Nat.gcd c (((List.range' 23 23).map winRow).prod % c) == 1) = true := by
  decide +kernel

private theorem window_g02 : chunkProds.all
    (fun c => Nat.gcd c (((List.range' 46 23).map winRow).prod % c) == 1) = true := by
  decide +kernel

private theorem window_g03 : chunkProds.all
    (fun c => Nat.gcd c (((List.range' 69 23).map winRow).prod % c) == 1) = true := by
  decide +kernel

private theorem window_g04 : chunkProds.all
    (fun c => Nat.gcd c (((List.range' 92 23).map winRow).prod % c) == 1) = true := by
  decide +kernel

private theorem window_g05 : chunkProds.all
    (fun c => Nat.gcd c (((List.range' 115 23).map winRow).prod % c) == 1) = true := by
  decide +kernel

private theorem window_g06 : chunkProds.all
    (fun c => Nat.gcd c (((List.range' 138 23).map winRow).prod % c) == 1) = true := by
  decide +kernel

private theorem window_g07 : chunkProds.all
    (fun c => Nat.gcd c (((List.range' 161 23).map winRow).prod % c) == 1) = true := by
  decide +kernel

private theorem window_g08 : chunkProds.all
    (fun c => Nat.gcd c (((List.range' 184 23).map winRow).prod % c) == 1) = true := by
  decide +kernel

private theorem window_g09 : chunkProds.all
    (fun c => Nat.gcd c (((List.range' 207 7).map winRow).prod % c) == 1) = true := by
  decide +kernel

/-- The windowed prime condition, checked in groups of 23 rows. -/
theorem window_condition : ∀ j < 214, Nat.Coprime primes.prod (winRow j) := by
  have hprod : primes.prod = chunkProds.prod := by
    simp only [primes, certs_def, chunkProds, List.map_append, List.prod_append, List.prod_cons,
      List.prod_nil, Nat.mul_one, Nat.mul_assoc]
  have hrow {lo n j : ℕ} (h : chunkProds.all
    (fun c => Nat.gcd c (((List.range' lo n).map winRow).prod % c) == 1) = true)
      (hj : lo ≤ j ∧ j < lo + n) : Nat.Coprime chunkProds.prod (winRow j) :=
    coprime_prod_of_gcd_mod h (List.mem_map_of_mem (List.mem_range'_1.mpr hj))
  intro j hj
  rw [hprod]
  by_cases h00 : j < 23
  · exact hrow window_g00 (by omega)
  by_cases h01 : j < 46
  · exact hrow window_g01 (by omega)
  by_cases h02 : j < 69
  · exact hrow window_g02 (by omega)
  by_cases h03 : j < 92
  · exact hrow window_g03 (by omega)
  by_cases h04 : j < 115
  · exact hrow window_g04 (by omega)
  by_cases h05 : j < 138
  · exact hrow window_g05 (by omega)
  by_cases h06 : j < 161
  · exact hrow window_g06 (by omega)
  by_cases h07 : j < 184
  · exact hrow window_g07 (by omega)
  by_cases h08 : j < 207
  · exact hrow window_g08 (by omega)
  exact hrow window_g09 (by omega)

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
