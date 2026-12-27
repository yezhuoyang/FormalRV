import FormalRV.Shor.Witness.Certificates
import FormalRV.Verifier.ProofGate

/-! # Lucas certificates at scale

`lucasOK` (`Certificates`) checks each factor of `p - 1` by trial division by every integer below
its bound `B`, which costs `B` steps per factor.  For many primes whose `p - 1` factors are below
`823 ^ 2`, it is cheaper to divide only by the primes below `823`: `smallP` is that list, and
`smallP_complete` proves it contains every prime below `823`.  `trialOK` then proves primality
below `823 ^ 2` (`trialOK_prime`), and `lucas2` is the Lucas check with it (`lucas2_spec`). -/

set_option autoImplicit false

namespace FormalRV.Shor.Witness

/-- The primes below `823`. -/
def smallP : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821]

/-- `smallP` lists every prime below `823`: each other number below `823` has a divisor in
`[2, 29)` (`29 * 29 > 823`). -/
theorem smallP_complete : ∀ d < 823, d.Prime → d ∈ smallP := by
  intro d hd hp
  have hall : (List.range 823).all (fun d => decide (d < 2) || smallP.contains d ||
      (List.range' 2 27).any (fun e => decide (e < d) && decide (d % e = 0))) = true := by
    decide +kernel
  have h := List.all_eq_true.mp hall d (List.mem_range.mpr hd)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem, List.elem_eq_mem,
    List.any_eq_true, Bool.and_eq_true, List.mem_range'_1] at h
  rcases h with (h | h) | ⟨e, ⟨he2, _⟩, hed, hmod⟩
  · exact absurd hp.two_le (by omega)
  · simpa using! h
  · exact absurd (hp.eq_one_or_self_of_dvd e (Nat.dvd_of_mod_eq_zero hmod)) (by omega)

/-- Trial division by the primes below `823`: a primality check for `n < 823 ^ 2`. -/
def trialOK (n : ℕ) : Bool :=
  decide (2 ≤ n) && decide (n < 823 * 823) &&
    smallP.all (fun d => decide (n < d * d) || decide (n % d ≠ 0))

theorem trialOK_prime {n : ℕ} (h : trialOK n = true) : n.Prime := by
  simp only [trialOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    at h
  obtain ⟨⟨h2, hB⟩, hall⟩ := h
  by_contra hnp
  have hmin := Nat.minFac_prime (show n ≠ 1 by omega)
  have hsq : n.minFac * n.minFac ≤ n := by
    have := Nat.minFac_sq_le_self (show 0 < n by omega) hnp
    simpa [sq] using! this
  have hlt : n.minFac < 823 := by
    by_contra hc
    have : 823 * 823 ≤ n.minFac * n.minFac := Nat.mul_le_mul (by omega) (by omega)
    omega
  rcases hall _ (smallP_complete _ hlt hmin) with h1 | h1
  · exact absurd hsq (by simpa using! h1)
  · exact (by simpa using! h1 : n % n.minFac ≠ 0) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

/-- The Lucas check with the full factor list `fs` (for the product) and its distinct factors
`ds` (for the order test), each factor's primality by `trialOK`. -/
def lucas2 (f p a : ℕ) (fs ds : List ℕ) : Bool :=
  decide (1 < p) && decide (p < 2 ^ f) && decide (p - 1 = fs.prod) && ds.all trialOK &&
    fs.all (fun ℓ => ds.contains ℓ) && decide (pmAux f (a % p) (p - 1) p 1 % p = 1) &&
    ds.all (fun ℓ => decide (pmAux f (a % p) ((p - 1) / ℓ) p 1 % p ≠ 1))

theorem lucas2_spec {f p a : ℕ} {fs ds : List ℕ} (h : lucas2 f p a fs ds = true) :
    p.Prime ∧ orderOf (a : ZMod p) = p - 1 := by
  simp only [lucas2, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.elem_eq_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨hp1, hpf⟩, hprod⟩, hds⟩, hfs⟩, hferm⟩, hdiv⟩ := h
  have hfsprime : ∀ ℓ ∈ fs, ℓ.Prime := fun ℓ hℓ => trialOK_prime (hds ℓ (by simpa using! hfs ℓ hℓ))
  have hcover : ∀ q : ℕ, q.Prime → q ∣ p - 1 → q ∈ ds := by
    intro q hq hdvd
    rw [hprod] at hdvd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    rw [(Nat.prime_dvd_prime_iff_eq hq (hfsprime x hx)).mp hqx]
    simpa using! hfs x hx
  have hlt : p - 1 < 2 ^ f := by omega
  have hferm' : a ^ (p - 1) % p = 1 := by rw [← pmAux_eq f a (p - 1) p hlt]; exact hferm
  have hdiv' : ∀ ℓ ∈ ds, a ^ ((p - 1) / ℓ) % p ≠ 1 := by
    intro ℓ hℓ
    rw [← pmAux_eq f a ((p - 1) / ℓ) p (lt_of_le_of_lt (Nat.div_le_self _ _) hlt)]
    exact hdiv ℓ hℓ
  have ha : ((a : ZMod p) ^ (p - 1)) = 1 := natCast_pow_eq_one hferm'
  have hd : ∀ q : ℕ, q.Prime → q ∣ p - 1 → ((a : ZMod p) ^ ((p - 1) / q)) ≠ 1 :=
    fun q hq hdvd => natCast_pow_ne_one hp1 (hdiv' q (hcover q hq hdvd))
  exact ⟨lucas_primality p (a : ZMod p) ha hd,
    orderOf_eq_of_pow_and_pow_div_prime (by omega) ha hd⟩

#verify_clean smallP_complete
#verify_clean trialOK_prime
#verify_clean lucas2_spec

end FormalRV.Shor.Witness
