import FormalRV.Shor.Witness.RSA2048Residue.Primes
import FormalRV.Verifier.ProofGate

/-! # RSA-2048 residue system: the multipliers and the prime condition

The 1280 multipliers are `xs k = 5^(2^k) mod N` (`k < 1152`) and `ys k = h^(2^k) mod N`
(`k < 128`), `h = 5^d mod N` with `d = ehD` (the Ekera A.2 offset log), computed by iterated
squaring `sq`.  The paper's prime condition (no residue-system prime divides a multiplier) is one
kernel gcd: `Nat.Coprime (∏ primes) (∏ multipliers)`. -/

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

/-- `h = 5^d mod N`, the second base of the Ekera-Hastad exponentiation. -/
def baseH : ℕ := 7008167931962952278210309433517698526569066410731901219180281092994951965462152376658659093564101785932444672544086291751275946497023126391005398382861118936982329607000815581231230260859162161166776107303637950827422974219747192994548574781905043630704219920183083586148547718775605176106278195154801505980284353116421183019165592744607678661553754512096445621227663332002263456354496596804398135688598467694720759482167155840373354976905905193260560883409447874775214254744852471645458606825943503924890278719446463853428157771122110648123057529489205625459201382748969928723956500919367703912543322885690879248354

theorem baseH_eq : baseH = RSA2048.g ^ RSA2048.ehD % RSA2048.N := by
  have hd : RSA2048.ehD < 2 ^ RSA2048.ehM := RSA2048.size_clauses.1
  have h1 : baseH = pmAux RSA2048.ehM (RSA2048.g % RSA2048.N) RSA2048.ehD RSA2048.N 1 % RSA2048.N := by
    decide +kernel
  rw [h1, pmAux_eq _ _ _ _ hd]

/-- The `x` multipliers `5^(2^k) mod N`. -/
def xs (k : ℕ) : ℕ := sq 5 RSA2048.N k

/-- The `y` multipliers `h^(2^k) mod N`. -/
def ys (k : ℕ) : ℕ := sq baseH RSA2048.N k

theorem xs_eq (k : ℕ) : xs k = 5 ^ (2 ^ k) % RSA2048.N := sq_eq _ _ _

theorem ys_eq (k : ℕ) : ys k = baseH ^ (2 ^ k) % RSA2048.N := sq_eq _ _ _

/-- The product of all 1280 multipliers. -/
def multProd : ℕ := ((List.range 1152).map xs).prod * ((List.range 128).map ys).prod

/-- The prime condition, as one kernel gcd of the eleven chunk products (`certs` is irreducible, so
the product is first split along the chunks). -/
theorem prime_condition : Nat.Coprime primes.prod multProd := by
  simp only [primes, certs_def, List.map_append, List.prod_append]
  decide +kernel

theorem mod_ne_zero_of_dvd_multProd {c : ℕ} (hc : c ∣ multProd) :
    ∀ i < 21640, c % primes.getD i 0 ≠ 0 := by
  intro i hi h0
  have h := Nat.dvd_gcd (primes_dvd_prod i hi) ((Nat.dvd_of_mod_eq_zero h0).trans hc)
  rw [prime_condition] at h
  exact (prime_and_order i hi).1.one_lt.ne' (Nat.dvd_one.mp h)

/-- No residue-system prime divides an `x` multiplier. -/
theorem xs_mod_ne_zero : ∀ i < 21640, ∀ k < 1152, xs k % primes.getD i 0 ≠ 0 := by
  intro i hi k hk
  refine mod_ne_zero_of_dvd_multProd (Dvd.dvd.mul_right ?_ _) i hi
  exact List.dvd_prod (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)

/-- No residue-system prime divides a `y` multiplier. -/
theorem ys_mod_ne_zero : ∀ i < 21640, ∀ k < 128, ys k % primes.getD i 0 ≠ 0 := by
  intro i hi k hk
  refine mod_ne_zero_of_dvd_multProd (Dvd.dvd.mul_left ?_ _) i hi
  exact List.dvd_prod (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)

#verify_clean sq_eq
#verify_clean baseH_eq
#verify_clean prime_condition
#verify_clean xs_mod_ne_zero
#verify_clean ys_mod_ne_zero

end FormalRV.Shor.Witness.RSA2048Residue
