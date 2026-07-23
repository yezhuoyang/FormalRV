/-
  Audit . gidney-2025 . R4 -- the EXACT CRT RECONSTRUCTION (decoupled number theory).
  ---------------------------------------------------------------------------------
  This file is the pure-number-theory heart of "why the RealModexp fold factors": it proves the
  paper's exact Chinese-Remainder reconstruction (Gidney 2025, 2505.15917/source/main.tex:246-289,
  eq:defrk / the u_j equation / eq:comp_v) that makes the per-prime residue fold equal the modexp
  result.  It is INDEPENDENT of the circuit: no gates, no EGate, no wires -- just the arithmetic that
  the loop2/loop3/loop4 assembly is REQUIRED to implement.

  Paper (main.tex:264-289):
      r_j     = ( prod_k M_k^{e_k} ) mod p_j                     -- per-prime residue (eq:defrk)
      u_j     = (L / p_j) * MultiplicativeInverse_{p_j}(L / p_j) -- CRT contribution factor
      V       = ( sum_{j<|P|} r_j * u_j ) mod L mod N            -- EXACT CRT dot product (eq:comp_v)
      r_j     = sum_{k<ell} r_{j,k} << k                         -- bit decomposition of r_j
      V       = ( sum_{j<|P|} sum_{k<ell} r_{j,k} [u_j << k] ) mod L mod N   -- eq:comp_v (bitwise)

  REUSE (do NOT re-derive CRT):
    * `FormalRV.CFS.crtBasis`      = the paper's u_j = (L/p_j).(L/p_j)^{-1} mod p_j   (CRTBasis.lean:25)
    * `FormalRV.CFS.crtBasis_delta`= the delta-property  u_j mod p_i = delta_{i,j}    (CRTBasis.lean:37)
    * `FormalRV.CFS.reconstruction_explicit`  = ( sum_j r_j u_j ) mod L = V mod L      (CRTBasis.lean:61)
    * `FormalRV.CFS.residue_modexp_via_crt_explicit` = full chain to g^e mod N         (CRTBasis.lean:69)
    * Mathlib `Nat.testBit_mod_two_pow`, `Nat.div_add_mod`  for the bit decomposition.

  This round REUSES the `sum_j r_j u_j` reconstruction (already in-repo, verify-clean) and adds the
  NEW eq:comp_v BITWISE form `sum_j sum_k r_{j,k} [u_j << k]` that connects the reconstruction to the
  classical table `C_{j,k}` and the loop4 truncated fold -- the missing link from `Vtilde` to `V`.
-/
import FormalRV.Shor.CFS.CRTBasis
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.RealModexpCRT

open scoped BigOperators
open FormalRV.CFS

/-! ## 1. Bit decomposition of a residue: `r = sum_{k<w} r_k << k` (GENERIC, reusable).

    `r_j = sum_{k<ell} r_{j,k} << k` (main.tex, the line after eq:comp_v). We prove the general
    fact for ANY `n < 2^w`. `(n.testBit k).toNat` is the paper's bit `r_{j,k} in {0,1}`, and
    `2^k = 1 << k`. This is the ONLY new number-theory helper; everything else is REUSED. -/

/-- **Bit decomposition** (generic): every `n < 2^w` is its own bit-sum
    `n = sum_{k<w} (testBit n k) * 2^k`. Reusable for any dense LSB-first register readout
    (encodeReg/decodeReg, the loop3 residue word, the loop4 address word). -/
theorem nat_eq_sum_testBit (w : ℕ) : ∀ n : ℕ, n < 2 ^ w →
    n = ∑ k ∈ Finset.range w, (n.testBit k).toNat * 2 ^ k := by
  induction w with
  | zero => intro n hn; simp only [pow_zero, Nat.lt_one_iff] at hn; simp [hn]
  | succ w ih =>
    intro n hn
    rw [Finset.sum_range_succ]
    have hpow : (2:ℕ) ^ (w + 1) = 2 ^ w * 2 := by rw [pow_succ]
    have hdiv : n / 2 ^ w < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [hpow] at hn; omega
    have hbit : (n.testBit w).toNat = n / 2 ^ w := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      interval_cases h : (n / 2 ^ w) <;> simp
    have hlow : n % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
    have ihlow := ih (n % 2 ^ w) hlow
    have hbitlow : ∑ k ∈ Finset.range w, ((n % 2 ^ w).testBit k).toNat * 2 ^ k
                 = ∑ k ∈ Finset.range w, (n.testBit k).toNat * 2 ^ k := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      rw [Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and]
    rw [← hbitlow, ← ihlow, hbit]
    conv_lhs => rw [← Nat.div_add_mod n (2 ^ w)]
    ring

/-! ## 2. The EXACT CRT reconstruction, BITWISE (paper eq:comp_v).

    We lift the in-repo `sum_j r_j u_j` reconstruction to the bit-decomposed
    `sum_j sum_k r_{j,k} [u_j << k]` form the classical table `C_{j,k}` implements. -/

/-- **Per-residue split**: `r_j * u_j = sum_{k<w} r_{j,k} * (u_j * 2^k)` when `r_j < 2^w`.
    This is exactly the paper's `r_j u_j = sum_k r_{j,k} [u_j << k]` (`u_j << k = u_j * 2^k`).
    The bracket `[u_j << k]` (before its own mod L mod N truncation) is `crtBasis p j * 2^k`. -/
theorem residue_mul_eq_bit_sum {w : ℕ} (r u : ℕ) (hr : r < 2 ^ w) :
    r * u = ∑ k ∈ Finset.range w, (r.testBit k).toNat * (u * 2 ^ k) := by
  conv_lhs => rw [nat_eq_sum_testBit w r hr]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- **Exact CRT reconstruction, BITWISE (paper eq:comp_v).**  Let `p : Fin t -> Nat` be a
    pairwise-coprime prime family (`1 < p i`), `L = prod p_i`, and for each `j` let the residue
    `V mod p_j` fit in `ell` bits (`V % p j < 2^ell`, guaranteed since `p_j <= 2^ell`).  Then the
    DOUBLE SUM over primes `j` and residue-bits `k` reconstructs `V` exactly modulo `L`:

        ( sum_{j} sum_{k<ell} (bit k of (V mod p_j)) * (u_j << k) ) mod L  =  V mod L

    where `u_j = crtBasis p j` (the paper's `(L/p_j).(L/p_j)^{-1}`) and `u_j << k = crtBasis p j * 2^k`.
    REUSES `reconstruction_explicit` (the `sum_j r_j u_j` form) via `residue_mul_eq_bit_sum`. -/
theorem crt_reconstruction_bitwise {t : ℕ} (p : Fin t → ℕ) (hp : ∀ i, 1 < p i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (V ℓ : ℕ)
    (hfit : ∀ j, V % p j < 2 ^ ℓ) :
    (∑ j, ∑ k ∈ Finset.range ℓ,
        ((V % p j).testBit k).toNat * (crtBasis p j * 2 ^ k)) % (∏ i, p i)
      = V % (∏ i, p i) := by
  have hsplit : ∀ j : Fin t,
      (∑ k ∈ Finset.range ℓ, ((V % p j).testBit k).toNat * (crtBasis p j * 2 ^ k))
        = (V % p j) * crtBasis p j := by
    intro j
    exact (residue_mul_eq_bit_sum (V % p j) (crtBasis p j) (hfit j)).symm
  rw [Finset.sum_congr rfl (fun j _ => hsplit j)]
  exact reconstruction_explicit p hp hco V

/-- **The full exact RNS chain, BITWISE, to `g^e mod N`.**  Combining the bitwise reconstruction
    with the exact residue-modexp and the size bound `N^m <= L`, the double-sum CRT dot product of
    the modexp residues, reduced mod L then mod N, is `g^e mod N` exactly (paper eq:comp_v end).
    This is the exact (pre-truncation) semantic spec of the RealModexp arithmetic engine. -/
theorem crt_reconstruction_modexp_bitwise (g e N : ℕ) (hN : 2 ≤ N) {m : ℕ} (hm : 1 ≤ m)
    (he : e < 2 ^ m) {t : ℕ} (p : Fin t → ℕ) (hp : ∀ i, 1 < p i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (hL : N ^ m ≤ ∏ i, p i)
    (ℓ : ℕ) (hfit : ∀ j, modexpProd g N m e % p j < 2 ^ ℓ) :
    (∑ j, ∑ k ∈ Finset.range ℓ,
        ((modexpProd g N m e % p j).testBit k).toNat * (crtBasis p j * 2 ^ k))
        % (∏ i, p i) % N
      = g ^ e % N := by
  -- Collapse each inner bit-sum to `r_j * u_j`, reducing the double sum to the `sum_j r_j u_j`
  -- form that the REUSED full chain `residue_modexp_via_crt_explicit` consumes directly.
  have hcollapse : (∑ j, ∑ k ∈ Finset.range ℓ,
        ((modexpProd g N m e % p j).testBit k).toNat * (crtBasis p j * 2 ^ k))
      = ∑ j, (modexpProd g N m e % p j) * crtBasis p j := by
    apply Finset.sum_congr rfl
    intro j _
    exact (residue_mul_eq_bit_sum (modexpProd g N m e % p j) (crtBasis p j) (hfit j)).symm
  rw [hcollapse]
  exact residue_modexp_via_crt_explicit g e N hN hm he p hp hco hL

/-! ## 3. NON-VACUITY witness (concrete, `decide`-checked).

    `numPrimes = 2`, `p = ![3, 5]`, `L = 15`, `V = 7`.  Residues `r_0 = 7 % 3 = 1`, `r_1 = 7 % 5 = 2`.
    CRT coeffs (paper `u_j`, `= crtBasis`): `u_0 = 10` (`10 = 1 mod 3, 0 mod 5`),
    `u_1 = 6` (`6 = 0 mod 3, 1 mod 5`).  Dot product `1*10 + 2*6 = 22 = 7 (mod 15)`.  NON-DEGENERATE:
    both residues nonzero, both primes contribute, no trivial collapse. -/

/-- The concrete prime family `![3, 5]`. -/
def pWit : Fin 2 → ℕ := ![3, 5]

/-- Each entry of `pWit` is a genuine prime `> 1`. -/
theorem pWit_gt_one : ∀ i, 1 < pWit i := by
  intro i; fin_cases i <;> simp [pWit]

/-- `![3, 5]` are pairwise coprime. -/
theorem pWit_coprime : ∀ i j, i ≠ j → Nat.Coprime (pWit i) (pWit j) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [pWit] <;> decide

/-- **NON-VACUITY (constructed basis, general theorem instance).**  The exact CRT reconstruction
    `reconstruction_explicit` applied to the concrete witness `p=![3,5], V=7`: the CRT dot product of
    the residues, reduced mod `L = 15`, is `7 mod 15`.  Both residues (`1`, `2`) are NONZERO. -/
theorem crt_witness_reconstruction :
    (∑ j, (7 % pWit j) * crtBasis pWit j) % (∏ i, pWit i) = 7 % (∏ i, pWit i) :=
  reconstruction_explicit pWit pWit_gt_one pWit_coprime 7

/-- **NON-VACUITY (explicit numerals, `decide`-checked).**  With the paper's `u_0 = 10, u_1 = 6`
    (the smallest positive delta-solutions, i.e. `crtBasis` values), the dot product is literally
    `1*10 + 2*6 = 22`, and `22 % 15 = 7 = 7 % 15`.  Kernel-checked, non-degenerate. -/
theorem crt_witness_numeric :
    ((7 % 3) * 10 + (7 % 5) * 6) % 15 = 7 % 15 := by decide

/-- **NON-VACUITY of the delta-property for the numeric coeffs**: `u_0 = 10, u_1 = 6` really are a
    CRT basis for `![3,5]` (`u_0 = 1 mod 3, 0 mod 5`; `u_1 = 0 mod 3, 1 mod 5`).  Kernel-checked. -/
theorem crt_witness_delta_numeric :
    (10 % 3 = 1 ∧ 10 % 5 = 0) ∧ (6 % 3 = 0 ∧ 6 % 5 = 1) := by decide

/-! ## Verifier gate: all headlines sorry-free and axiom-clean. -/

#verify_clean nat_eq_sum_testBit
#verify_clean residue_mul_eq_bit_sum
#verify_clean crt_reconstruction_bitwise
#verify_clean crt_reconstruction_modexp_bitwise
#verify_clean crt_witness_reconstruction
#verify_clean crt_witness_numeric
#verify_clean crt_witness_delta_numeric

end FormalRV.Audit.Gidney2025.RealModexpCRT
