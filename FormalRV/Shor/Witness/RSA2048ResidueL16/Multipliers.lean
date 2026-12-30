import FormalRV.Shor.Witness.RSA2048ResidueL16.Primes
import FormalRV.Shor.Witness.RSA2048BaseH
import FormalRV.Shor.Witness.WindowProducts
import FormalRV.Shor.Witness.ResidueSystem
import FormalRV.Verifier.ProofGate

/-! # RSA-2048 residue system `RSA2048ResidueL16`: the window products and the prime condition

The exponentiation is `g^x * h^y mod N` with `g = 5`, `x` of `mx = 2028` bits, `y` of `my = 1005`
bits and `h = RSA2048Residue.baseH = g^(-d) mod N`. Loop 1 reads the exponent word in `W1 = 506`
windows of `w1 = 6` bits; no window straddles `mx` (`6 ∣ 2028`), so row `j` is the powers of one
base `winBase j`, computed by square-and-multiply (`pmAux`). The windowed prime condition
`Nat.Coprime (∏ primes) (winRow j)` is checked by one kernel gcd for each chunk of primes and group of
rows: the chunk's product against the rows' product reduced by it (`coprime_prod_of_gcd_mod`). -/

namespace FormalRV.Shor.Witness.RSA2048ResidueL16

open FormalRV.Shor.Witness
open FormalRV.Shor.Witness.RSA2048Residue (baseH)

/-- The base of window row `j`: `5^(2^(6j)) mod N` below `mx` (`j < 338`), and
`h^(2^(6j - 2028)) mod N` from there on. -/
def winBase (j : ℕ) : ℕ :=
  if j < 338 then pmAux (j * 6 + 1) (5 % RSA2048.N) (2 ^ (j * 6)) RSA2048.N 1 % RSA2048.N
  else pmAux (j * 6 - 2028 + 1) (baseH % RSA2048.N) (2 ^ (j * 6 - 2028)) RSA2048.N 1 % RSA2048.N

theorem winBase_eq (j : ℕ) :
    winBase j = if j < 338 then 5 ^ (2 ^ (j * 6)) % RSA2048.N
      else baseH ^ (2 ^ (j * 6 - 2028)) % RSA2048.N := by
  unfold winBase
  split_ifs
  · exact pmAux_eq _ _ _ _ (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
  · exact pmAux_eq _ _ _ _ (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))

/-- The product of the 64 values of window row `j`. -/
def winRow (j : ℕ) : ℕ :=
  ((List.range 64).map fun a => winBase j ^ (a % 2 ^ min 6 (3033 - j * 6)) % RSA2048.N).prod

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
  (Chunk045.certs.map (·.1)).prod,
  (Chunk046.certs.map (·.1)).prod,
  (Chunk047.certs.map (·.1)).prod,
  (Chunk048.certs.map (·.1)).prod,
  (Chunk049.certs.map (·.1)).prod,
  (Chunk050.certs.map (·.1)).prod,
  (Chunk051.certs.map (·.1)).prod,
  (Chunk052.certs.map (·.1)).prod,
  (Chunk053.certs.map (·.1)).prod,
  (Chunk054.certs.map (·.1)).prod,
  (Chunk055.certs.map (·.1)).prod,
  (Chunk056.certs.map (·.1)).prod,
  (Chunk057.certs.map (·.1)).prod,
  (Chunk058.certs.map (·.1)).prod,
  (Chunk059.certs.map (·.1)).prod,
  (Chunk060.certs.map (·.1)).prod,
  (Chunk061.certs.map (·.1)).prod,
  (Chunk062.certs.map (·.1)).prod,
  (Chunk063.certs.map (·.1)).prod,
  (Chunk064.certs.map (·.1)).prod,
  (Chunk065.certs.map (·.1)).prod,
  (Chunk066.certs.map (·.1)).prod,
  (Chunk067.certs.map (·.1)).prod,
  (Chunk068.certs.map (·.1)).prod,
  (Chunk069.certs.map (·.1)).prod,
  (Chunk070.certs.map (·.1)).prod,
  (Chunk071.certs.map (·.1)).prod,
  (Chunk072.certs.map (·.1)).prod,
  (Chunk073.certs.map (·.1)).prod,
  (Chunk074.certs.map (·.1)).prod,
  (Chunk075.certs.map (·.1)).prod,
  (Chunk076.certs.map (·.1)).prod,
  (Chunk077.certs.map (·.1)).prod,
  (Chunk078.certs.map (·.1)).prod,
  (Chunk079.certs.map (·.1)).prod,
  (Chunk080.certs.map (·.1)).prod,
  (Chunk081.certs.map (·.1)).prod,
  (Chunk082.certs.map (·.1)).prod,
  (Chunk083.certs.map (·.1)).prod,
  (Chunk084.certs.map (·.1)).prod,
  (Chunk085.certs.map (·.1)).prod,
  (Chunk086.certs.map (·.1)).prod,
  (Chunk087.certs.map (·.1)).prod,
  (Chunk088.certs.map (·.1)).prod,
  (Chunk089.certs.map (·.1)).prod,
  (Chunk090.certs.map (·.1)).prod,
  (Chunk091.certs.map (·.1)).prod,
  (Chunk092.certs.map (·.1)).prod,
  (Chunk093.certs.map (·.1)).prod,
  (Chunk094.certs.map (·.1)).prod,
  (Chunk095.certs.map (·.1)).prod,
  (Chunk096.certs.map (·.1)).prod,
  (Chunk097.certs.map (·.1)).prod,
  (Chunk098.certs.map (·.1)).prod,
  (Chunk099.certs.map (·.1)).prod,
  (Chunk100.certs.map (·.1)).prod]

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
    (fun c => Nat.gcd c (((List.range' 207 23).map winRow).prod % c) == 1) = true := by
  decide +kernel

private theorem window_g10 : chunkProds.all
    (fun c => Nat.gcd c (((List.range' 230 23).map winRow).prod % c) == 1) = true := by
  decide +kernel

private theorem window_g11 : chunkProds.all
    (fun c => Nat.gcd c (((List.range' 253 23).map winRow).prod % c) == 1) = true := by
  decide +kernel

private theorem window_g12 : chunkProds.all
    (fun c => Nat.gcd c (((List.range' 276 23).map winRow).prod % c) == 1) = true := by
  decide +kernel

private theorem window_g13 : chunkProds.all
    (fun c => Nat.gcd c (((List.range' 299 23).map winRow).prod % c) == 1) = true := by
  decide +kernel

private theorem window_g14 : chunkProds.all
    (fun c => Nat.gcd c (((List.range' 322 23).map winRow).prod % c) == 1) = true := by
  decide +kernel

private theorem window_g15 : chunkProds.all
    (fun c => Nat.gcd c (((List.range' 345 23).map winRow).prod % c) == 1) = true := by
  decide +kernel

private theorem window_g16 : chunkProds.all
    (fun c => Nat.gcd c (((List.range' 368 23).map winRow).prod % c) == 1) = true := by
  decide +kernel

private theorem window_g17 : chunkProds.all
    (fun c => Nat.gcd c (((List.range' 391 23).map winRow).prod % c) == 1) = true := by
  decide +kernel

private theorem window_g18 : chunkProds.all
    (fun c => Nat.gcd c (((List.range' 414 23).map winRow).prod % c) == 1) = true := by
  decide +kernel

private theorem window_g19 : chunkProds.all
    (fun c => Nat.gcd c (((List.range' 437 23).map winRow).prod % c) == 1) = true := by
  decide +kernel

private theorem window_g20 : chunkProds.all
    (fun c => Nat.gcd c (((List.range' 460 23).map winRow).prod % c) == 1) = true := by
  decide +kernel

private theorem window_g21 : chunkProds.all
    (fun c => Nat.gcd c (((List.range' 483 23).map winRow).prod % c) == 1) = true := by
  decide +kernel

/-- The windowed prime condition, checked in groups of 23 rows. -/
theorem window_condition : ∀ j < 506, Nat.Coprime primes.prod (winRow j) := by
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
  by_cases h09 : j < 230
  · exact hrow window_g09 (by omega)
  by_cases h10 : j < 253
  · exact hrow window_g10 (by omega)
  by_cases h11 : j < 276
  · exact hrow window_g11 (by omega)
  by_cases h12 : j < 299
  · exact hrow window_g12 (by omega)
  by_cases h13 : j < 322
  · exact hrow window_g13 (by omega)
  by_cases h14 : j < 345
  · exact hrow window_g14 (by omega)
  by_cases h15 : j < 368
  · exact hrow window_g15 (by omega)
  by_cases h16 : j < 391
  · exact hrow window_g16 (by omega)
  by_cases h17 : j < 414
  · exact hrow window_g17 (by omega)
  by_cases h18 : j < 437
  · exact hrow window_g18 (by omega)
  by_cases h19 : j < 460
  · exact hrow window_g19 (by omega)
  by_cases h20 : j < 483
  · exact hrow window_g20 (by omega)
  exact hrow window_g21 (by omega)

/-- A window product is the corresponding power of its row's base. -/
theorem winProd_eq_winBase_pow (j a : ℕ) :
    winProd 5 baseH RSA2048.N 6 2028 3033 j a =
      winBase j ^ (a % 2 ^ min 6 (3033 - j * 6)) % RSA2048.N := by
  have hN : 1 < RSA2048.N := lt_of_lt_of_le (by norm_num) RSA2048.size_clauses.2.2.1
  rw [winBase_eq]
  split_ifs with hj
  · rw [winProd_of_le (N := RSA2048.N) (w := 6) (mx := 2028) (j := j) 5 baseH 3033 a hN
        (show (j + 1) * 6 ≤ 2028 by omega), show min 6 (3033 - j * 6) = 6 by omega]
  · rw [winProd_of_ge (N := RSA2048.N) (w := 6) (mx := 2028) (j := j) 5 baseH 3033 a hN
      (show 2028 ≤ j * 6 by omega)]

/-- No residue-system prime divides a window product. -/
theorem winProd_mod_ne_zero : ∀ i < 50064, ∀ j < 506, ∀ a < 64,
    winProd 5 baseH RSA2048.N 6 2028 3033 j a % primes.getD i 0 ≠ 0 := by
  intro i hi j hj a ha h0
  have hrow : winProd 5 baseH RSA2048.N 6 2028 3033 j a ∣ winRow j := by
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

end FormalRV.Shor.Witness.RSA2048ResidueL16
