import FormalRV.Shor.Witness.RSA2048
import FormalRV.Shor.Witness.RSA2048Residue.Chunk00
import FormalRV.Shor.Witness.RSA2048Residue.Chunk01
import FormalRV.Shor.Witness.RSA2048Residue.Chunk02
import FormalRV.Shor.Witness.RSA2048Residue.Chunk03
import FormalRV.Shor.Witness.RSA2048Residue.Chunk04
import FormalRV.Shor.Witness.RSA2048Residue.Chunk05
import FormalRV.Shor.Witness.RSA2048Residue.Chunk06
import FormalRV.Shor.Witness.RSA2048Residue.Chunk07
import FormalRV.Shor.Witness.RSA2048Residue.Chunk08
import FormalRV.Shor.Witness.RSA2048Residue.Chunk09
import FormalRV.Shor.Witness.RSA2048Residue.Chunk10
import FormalRV.Verifier.ProofGate
import Mathlib.Tactic.IrreducibleDef

/-! # RSA-2048 residue system: the 21696 primes and their primitive roots

`certs` concatenates the Lucas-certificate chunks (each checked by `decide +kernel`), `primes`
and `gens` are its first two columns.  Proved here, for every `i < 21696`: `primes[i]` is prime,
`gens[i]` has multiplicative order `primes[i] - 1` mod `primes[i]`, the 21-bit bounds and Fermat.
Proved for the product `L = ∏ primes`: `N ^ 214 ≤ L` (`∏P ≥ N^W1`, one factor of `N` per loop-1
window, `W1 = 214`) and `2 ^ 33 * |L bmod N| < N` (`Δ_N(L) < 2^-f`, `f = 33`), the two conditions
of the paper's Assumption 1. -/

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace FormalRV.Shor.Witness.RSA2048Residue

open FormalRV.Shor.Witness

/-- All Lucas certificates `(p, a, fs, ds)`, in ascending order of `p`.  Irreducible, so the kernel
never unfolds the whole 21696-entry list: proofs rewrite with `certs_def` and evaluate one chunk at
a time. -/
irreducible_def certs : List (ℕ × ℕ × List ℕ × List ℕ) :=
  Chunk00.certs ++ Chunk01.certs ++ Chunk02.certs ++ Chunk03.certs ++ Chunk04.certs ++
    Chunk05.certs ++ Chunk06.certs ++ Chunk07.certs ++ Chunk08.certs ++ Chunk09.certs ++
    Chunk10.certs

/-- The residue-system primes. -/
def primes : List ℕ := certs.map (·.1)

/-- Their (least) primitive roots. -/
def gens : List ℕ := certs.map (·.2.1)

/-! Chunk-level kernel checks.  Each walks at most 2000 entries; the whole-list facts below
follow from them by the append lemmas, so no kernel computation recurses over all 21696. -/

private theorem len00 : Chunk00.certs.length = 2000 := by decide +kernel
private theorem len01 : Chunk01.certs.length = 2000 := by decide +kernel
private theorem len02 : Chunk02.certs.length = 2000 := by decide +kernel
private theorem len03 : Chunk03.certs.length = 2000 := by decide +kernel
private theorem len04 : Chunk04.certs.length = 2000 := by decide +kernel
private theorem len05 : Chunk05.certs.length = 2000 := by decide +kernel
private theorem len06 : Chunk06.certs.length = 2000 := by decide +kernel
private theorem len07 : Chunk07.certs.length = 2000 := by decide +kernel
private theorem len08 : Chunk08.certs.length = 2000 := by decide +kernel
private theorem len09 : Chunk09.certs.length = 2000 := by decide +kernel
private theorem len10 : Chunk10.certs.length = 1696 := by decide +kernel

private theorem bnd00 : (Chunk00.certs.map (·.1)).all
    (fun p => decide (2 ≤ p) && decide (p ≤ 2 ^ 21)) = true := by decide +kernel
private theorem bnd01 : (Chunk01.certs.map (·.1)).all
    (fun p => decide (2 ≤ p) && decide (p ≤ 2 ^ 21)) = true := by decide +kernel
private theorem bnd02 : (Chunk02.certs.map (·.1)).all
    (fun p => decide (2 ≤ p) && decide (p ≤ 2 ^ 21)) = true := by decide +kernel
private theorem bnd03 : (Chunk03.certs.map (·.1)).all
    (fun p => decide (2 ≤ p) && decide (p ≤ 2 ^ 21)) = true := by decide +kernel
private theorem bnd04 : (Chunk04.certs.map (·.1)).all
    (fun p => decide (2 ≤ p) && decide (p ≤ 2 ^ 21)) = true := by decide +kernel
private theorem bnd05 : (Chunk05.certs.map (·.1)).all
    (fun p => decide (2 ≤ p) && decide (p ≤ 2 ^ 21)) = true := by decide +kernel
private theorem bnd06 : (Chunk06.certs.map (·.1)).all
    (fun p => decide (2 ≤ p) && decide (p ≤ 2 ^ 21)) = true := by decide +kernel
private theorem bnd07 : (Chunk07.certs.map (·.1)).all
    (fun p => decide (2 ≤ p) && decide (p ≤ 2 ^ 21)) = true := by decide +kernel
private theorem bnd08 : (Chunk08.certs.map (·.1)).all
    (fun p => decide (2 ≤ p) && decide (p ≤ 2 ^ 21)) = true := by decide +kernel
private theorem bnd09 : (Chunk09.certs.map (·.1)).all
    (fun p => decide (2 ≤ p) && decide (p ≤ 2 ^ 21)) = true := by decide +kernel
private theorem bnd10 : (Chunk10.certs.map (·.1)).all
    (fun p => decide (2 ≤ p) && decide (p ≤ 2 ^ 21)) = true := by decide +kernel

theorem certs_ok : certs.all (fun t => lucas2 22 t.1 t.2.1 t.2.2.1 t.2.2.2) = true := by
  simp only [certs_def, List.all_append, Chunk00.chunk_ok, Chunk01.chunk_ok, Chunk02.chunk_ok, Chunk03.chunk_ok, Chunk04.chunk_ok, Chunk05.chunk_ok, Chunk06.chunk_ok, Chunk07.chunk_ok, Chunk08.chunk_ok, Chunk09.chunk_ok, Chunk10.chunk_ok, Bool.and_self]

theorem certs_length : certs.length = 21696 := by
  simp only [certs_def, List.length_append, len00, len01, len02, len03, len04, len05, len06, len07, len08, len09, len10]

theorem primes_length : primes.length = 21696 := by simp [primes, certs_length]

theorem gens_length : gens.length = 21696 := by simp [gens, certs_length]

theorem primes_getD (i : ℕ) (hi : i < 21696) :
    primes.getD i 0 = (certs[i]'(certs_length ▸ hi)).1 := by
  simp [primes, List.getD_eq_getElem?_getD, certs_length, hi]

theorem gens_getD (i : ℕ) (hi : i < 21696) :
    gens.getD i 0 = (certs[i]'(certs_length ▸ hi)).2.1 := by
  simp [gens, List.getD_eq_getElem?_getD, certs_length, hi]

/-- Every prime is prime and every generator is a primitive root. -/
theorem prime_and_order : ∀ i < 21696, (primes.getD i 0).Prime ∧
    orderOf ((gens.getD i 0 : ℕ) : ZMod (primes.getD i 0)) = primes.getD i 0 - 1 := by
  intro i hi
  rw [primes_getD i hi, gens_getD i hi]
  exact lucas2_spec (List.all_eq_true.mp certs_ok _ (List.getElem_mem _))

theorem primes_bounds_all : primes.all (fun p => decide (2 ≤ p) && decide (p ≤ 2 ^ 21)) = true := by
  simp only [primes, certs_def, List.map_append, List.all_append, bnd00, bnd01, bnd02, bnd03, bnd04, bnd05, bnd06, bnd07, bnd08, bnd09, bnd10, Bool.and_self]

/-- The 21-bit bounds: `2 ≤ p_i`, `p_i - 1 < 2^21`, `p_i ≤ 2^21`. -/
theorem primes_bounds : ∀ i < 21696,
    2 ≤ primes.getD i 0 ∧ primes.getD i 0 - 1 < 2 ^ 21 ∧ primes.getD i 0 ≤ 2 ^ 21 := by
  intro i hi
  have hmem : primes.getD i 0 ∈ primes := by
    have : primes.getD i 0 = primes[i]'(primes_length ▸ hi) := by
      simp [List.getD_eq_getElem?_getD, primes_length, hi]
    rw [this]; exact List.getElem_mem _
  have h := List.all_eq_true.mp primes_bounds_all _ hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_, h.2⟩
  have : (2 : ℕ) ^ 21 = 2097152 := by norm_num
  omega

/-- Fermat: `g_i ^ (p_i - 1) % p_i = 1`. -/
theorem gens_fermat : ∀ i < 21696,
    gens.getD i 0 ^ (primes.getD i 0 - 1) % primes.getD i 0 = 1 := by
  intro i hi
  obtain ⟨hp, hg⟩ := prime_and_order i hi
  have h : ((gens.getD i 0 ^ (primes.getD i 0 - 1) : ℕ) : ZMod (primes.getD i 0)) =
      ((1 : ℕ) : ZMod (primes.getD i 0)) := by
    rw [Nat.cast_pow, Nat.cast_one, ← hg]; exact pow_orderOf_eq_one _
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [h, Nat.mod_eq_of_lt hp.one_lt]

/-- Every prime divides the product. -/
theorem primes_dvd_prod : ∀ i < 21696, primes.getD i 0 ∣ primes.prod := by
  intro i hi
  have : primes.getD i 0 = primes[i]'(primes_length ▸ hi) := by
    simp [List.getD_eq_getElem?_getD, primes_length, hi]
  rw [this]; exact List.dvd_prod (List.getElem_mem _)

/-- The residue-system size: `∏ P ≥ N ^ W1` with `W1 = 214` loop-1 windows (the product of the
window products, each below `N`, does not wrap modulo `∏ P`), as one kernel comparison over the
eleven chunk products. -/
theorem prod_bound : RSA2048.N ^ 214 ≤ primes.prod := by
  simp only [primes, certs_def, List.map_append, List.prod_append]
  decide +kernel

/-- `∏ P mod N`, one kernel computation over the eleven chunk products. -/
theorem prod_mod_N : primes.prod % RSA2048.N =
    17884963516140945745130577849482961502488957715905751415422861555706641142029954710624921294461953017993688100841978220653791081936549362993205184785616922847118931277830254056135994144083881218028744366533100339086416712931561416538287822796934167523303745983685896605356476791347696769814269040280279704421197332730343327114714046512957413640926364202369023669773205062313503331591290227262090580676012317333773779420832510311256521121830265485515720617830912778382586941998734875688229309460588737457125995133213684127998047018269284218255121608635649756256912372704657319641850476488668085597587807320793335873526 := by
  simp only [primes, certs_def, List.map_append, List.prod_append]
  decide +kernel

/-- The modular deviation of the residue-system modulus: `2 ^ 33 * |∏ P bmod N| < N`, with the
balanced residue written as the program's `bmodAbs(u, nMod)` body, so this is the `requires`
conjunct `2^f * bmodAbs(resProd(P), modN) < modN` at `f = 33`. -/
theorem deviation_bound :
    2 ^ 33 * (if primes.prod % RSA2048.N < (RSA2048.N + 1) / 2 then primes.prod % RSA2048.N
      else RSA2048.N - primes.prod % RSA2048.N) < RSA2048.N := by
  rw [prod_mod_N]
  decide +kernel

#verify_clean certs_ok
#verify_clean certs_length
#verify_clean primes_length
#verify_clean gens_length
#verify_clean prime_and_order
#verify_clean primes_bounds
#verify_clean gens_fermat
#verify_clean primes_dvd_prod
#verify_clean prod_bound
#verify_clean prod_mod_N
#verify_clean deviation_bound

end FormalRV.Shor.Witness.RSA2048Residue
