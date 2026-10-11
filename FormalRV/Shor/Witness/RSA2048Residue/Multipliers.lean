import FormalRV.Shor.Witness.RSA2048Residue.Primes
import FormalRV.Shor.Witness.WindowProducts
import FormalRV.Verifier.ProofGate

/-! # RSA-2048 residue system: the window products and the prime condition

The exponentiation is `g^x * h^y mod N` with `g = 5`, `x` of `mx = 1152` bits, `y` of `my = 128`
bits, and `h = g^(-d) mod N` for `d = ehD` (the Ekera A.2 offset log): the instance relation is
`g^d * h mod N = 1` (`baseH_rel`).  Loop 1 reads the exponent word in `W1 = 214` windows of
`w1 = 6` bits; window `j` at address `a` multiplies by the window product
`winProd 5 baseH N 6 1152 1280 j a` (`WindowProducts`).  No window straddles `mx` (`6 ∣ 1152`), so
row `j` is the powers of one base `winBase j`, computed by iterated squaring `sq`.

The paper's prime condition for windowed tables (no residue-system prime divides a window
product) is one kernel gcd per window row: `Nat.Coprime (∏ primes) (winRow j)`, `winRow j` the
product of the row's 64 values. -/

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace FormalRV.Shor.Witness.RSA2048Residue

open FormalRV.Shor.Witness

/-- Iterated squaring: `sq b M k = b^(2^k) mod M`. -/
def sq (b M : ℕ) : ℕ → ℕ
  | 0 => b % M
  | k + 1 => sq b M k ^ 2 % M

theorem sq_eq (b M k : ℕ) : sq b M k = b ^ (2 ^ k) % M := by
  induction k with
  | zero => simp [sq]
  | succ k ih => rw [sq, ih, ← Nat.pow_mod, ← pow_mul, pow_succ]

/-- `h = 5^(-d) mod N`, the second base of the Ekera-Hastad exponentiation. -/
def baseH : ℕ := 830745351395564156209681635657445720660609335721279888783167226508529014634472686819921399197689498791069922293929226660201447886063883187197810972307334892106891405486659546023722931519212823063631096609907316731060506517125699333126202242246823099601433169564086370895879803217377092378913360808975033550551567083441474742136016343642336653397797601436831529455385571587949106487898161700365049027710591999411620447711426179732882835732957765355417277404908126514660325593005326397222069748721774271883131579972033371298744306549680823577899426499113467278538136077726355640375370838393630477531180501248955582546

/-- The instance relation `g^d * h ≡ 1 (mod N)`: the `requires` conjunct
`powMod(baseG, ehLogD, modN) * baseH % modN = 1`. -/
theorem baseH_rel : RSA2048.g ^ RSA2048.ehD % RSA2048.N * baseH % RSA2048.N = 1 := by
  have hd : RSA2048.ehD < 2 ^ RSA2048.ehM := RSA2048.size_clauses.1
  have h1 : pmAux RSA2048.ehM (RSA2048.g % RSA2048.N) RSA2048.ehD RSA2048.N 1 % RSA2048.N * baseH %
      RSA2048.N = 1 := by decide +kernel
  rwa [pmAux_eq _ _ _ _ hd] at h1

/-- The base of window row `j`: `5^(2^(6j)) mod N` below `mx = 1152` (`j < 192`), and
`h^(2^(6j - 1152)) mod N` from there on. -/
def winBase (j : ℕ) : ℕ :=
  if j < 192 then sq 5 RSA2048.N (j * 6) else sq baseH RSA2048.N (j * 6 - 1152)

/-- The product of the 64 values of window row `j` (the last row, `j = 213`, holds two exponent
bits: `m = 1280 = 213 * 6 + 2`). -/
def winRow (j : ℕ) : ℕ :=
  ((List.range 64).map fun a => winBase j ^ (a % 2 ^ min 6 (1280 - j * 6)) % RSA2048.N).prod

/-- The windowed prime condition, one kernel gcd per window row against the eleven chunk products
(`certs` is irreducible, so the product is first split along the chunks). -/
theorem window_condition : ∀ j < 214, Nat.Coprime primes.prod (winRow j) := by
  simp only [primes, certs_def, List.map_append, List.prod_append]
  decide +kernel

/-- A window product is the corresponding power of its row's base. -/
theorem winProd_eq_winBase_pow (j a : ℕ) :
    winProd 5 baseH RSA2048.N 6 1152 1280 j a =
      winBase j ^ (a % 2 ^ min 6 (1280 - j * 6)) % RSA2048.N := by
  have hN : 1 < RSA2048.N := lt_of_lt_of_le (by norm_num) RSA2048.size_clauses.2.2.1
  unfold winBase
  split_ifs with hj
  · rw [winProd_of_le (N := RSA2048.N) (w := 6) (mx := 1152) (j := j) 5 baseH 1280 a hN
        (show (j + 1) * 6 ≤ 1152 by omega), sq_eq,
      show min 6 (1280 - j * 6) = 6 by omega]
  · rw [winProd_of_ge (N := RSA2048.N) (w := 6) (mx := 1152) (j := j) 5 baseH 1280 a hN
      (show 1152 ≤ j * 6 by omega), sq_eq]

/-- No residue-system prime divides a window product. -/
theorem winProd_mod_ne_zero : ∀ i < 21696, ∀ j < 214, ∀ a < 64,
    winProd 5 baseH RSA2048.N 6 1152 1280 j a % primes.getD i 0 ≠ 0 := by
  intro i hi j hj a ha h0
  have hrow : winProd 5 baseH RSA2048.N 6 1152 1280 j a ∣ winRow j := by
    rw [winProd_eq_winBase_pow]
    unfold winRow
    exact List.dvd_prod (List.mem_map.mpr ⟨a, List.mem_range.mpr ha, rfl⟩)
  have h := Nat.dvd_gcd (primes_dvd_prod i hi) ((Nat.dvd_of_mod_eq_zero h0).trans hrow)
  rw [window_condition j hj] at h
  exact (prime_and_order i hi).1.one_lt.ne' (Nat.dvd_one.mp h)

#verify_clean sq_eq
#verify_clean baseH_rel
#verify_clean window_condition
#verify_clean winProd_eq_winBase_pow
#verify_clean winProd_mod_ne_zero

end FormalRV.Shor.Witness.RSA2048Residue
