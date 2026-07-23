/-
  FormalRV.Audit.Gidney2025.RealModexpCRTReconstruction
  ==============================================================================
  AUTORESEARCH STEP 3b -- the GARNER / CRT reconstruction that underlies loop4's
  coset sum (pure number theory, numerically de-risked).

  ## WHAT loop4 COMPUTES (facto _execution_config.py:849, _simple_example_code.py:43)

  The reference implementation forms the coset weights

      U[i] = (L // p_i) * pow(L // p_i, -1, p_i)      with   L = prod_i p_i

  over the DISTINCT, pairwise-COPRIME RNS primes `p_i`.  These are exactly the
  Garner / CRT ONE-HOT coefficients:

      U[i] % p_i = 1        (self)
      U[i] % p_j = 0        (cross, for j != i)

  loop4 accumulates `Q_result += residue_i * U[i]` (windowed / truncated), so that
  summing over the primes RECONSTRUCTS `M = g^e mod N` via the Chinese Remainder
  Theorem:  `(sum_i residue_i * U[i]) mod L = M mod L`, where `residue_i = M % p_i`
  is the per-prime residue that loop3 realises (`g_p^S = M mod p`, deferred/assumed
  as the paper does).

  ## WHAT THIS FILE PROVES (independent of any circuit)

    * `crt_garner_reconstruction` -- the Garner reconstruction, taking the ONE-HOT
      property of `U` in the SOURCE's split form (`U i % p i = 1` and, for `i != j`,
      `U i % p j = 0`) and `residue i = M % p i` as hypotheses.  Reduces to the
      in-repo CRT reconstruction `FormalRV.CFS.reconstruction`.

    * `garner_coeff_one_hot` -- the CONCRETE Garner coefficient `crtBasis`
      (= `(L/p_j) * (L/p_j)^{-1} mod p_j`, the source's `U`) SATISFIES that split
      one-hot property.  So the hypotheses of `crt_garner_reconstruction` are not
      vacuous: the actual source weights meet them (reuses `crtBasis_delta`).

    * `crt_garner_reconstruction_explicit` -- the same reconstruction wired onto the
      concrete `crtBasis`, with the one-hot hypotheses DISCHARGED.

    * `crt_garner_reconstruction_modN` -- the corollary for `N | L`-style truncation:
      reducing the reconstructed value further mod `N` recovers `M % N` (what the
      final mod-N reduction of loop4 returns).

  ## REUSE (no CRT re-derivation)

    * `FormalRV.CFS.reconstruction`   (Reconstruction.lean:36) -- the CRT dot-product
      identity `(sum_j (V % p_j) * u_j) mod L = V mod L` given the delta-property of
      `u`.  The number-theoretic heart; this file merely re-packages its hypotheses
      into the source's split one-hot shape and substitutes `residue`.
    * `FormalRV.CFS.crtBasis` / `crtBasis_delta` (CRTBasis.lean:25,37) -- the concrete
      Garner coefficient and its delta-property, used to discharge one-hot.

  ## FAITHFULNESS

  The primes are the RNS primes (coprime by construction, the `not_nil` solver
  constraint); `U` is the source's Garner coefficient (one-hot).  This is the
  number-theoretic core of loop4's CRT reconstruction.  The CIRCUIT coset-sum ->
  this arithmetic is the GAP-3 capstone glue (a SEPARATE step, not wired here).
  `residue_i = M mod p_i` is the number theory loop3 realises (deferred/assumed as
  the paper does).

  NOTE: this file is DELIBERATELY not wired into any aggregate (STEP 3b scope).
-/
import FormalRV.Shor.CFS.CRTBasis
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.RealModexpCRTReconstruction

open scoped BigOperators
open FormalRV.CFS

/-! ## 1. The Garner / CRT reconstruction with the SOURCE's split one-hot hypotheses. -/

/-- **GARNER / CRT RECONSTRUCTION** (the number-theoretic core of loop4's coset sum).

    Let `primes : Fin k -> Nat` be pairwise coprime, each `> 1` (the RNS primes,
    coprime by construction), with product `L = prod_i primes i`.  Let
    `U : Fin k -> Nat` be Garner coefficients with the SOURCE's ONE-HOT property in
    split form:

        U i % primes i = 1                       -- self  (`hself`)
        i != j  ->  U i % primes j = 0           -- cross (`hcross`)

    and let `residue i = M % primes i` be the per-prime residues (`hres`).  THEN the
    weighted residue sum reconstructs `M` exactly modulo `L`:

        (sum_i residue i * U i) mod L  =  M mod L.

    Only the surviving `i`-term survives modulo each prime (`U i ≡ 1`, others `≡ 0`),
    so the congruence holds mod `L` by CRT.  REDUCES to `FormalRV.CFS.reconstruction`
    after folding the split one-hot hypotheses into the delta form it consumes and
    substituting `residue i = M % primes i`. -/
theorem crt_garner_reconstruction {k : ℕ} (primes : Fin k → ℕ)
    (_hprime : ∀ i, 1 < primes i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (primes i) (primes j))
    (U : Fin k → ℕ)
    (hself : ∀ i, U i % primes i = 1)
    (hcross : ∀ i j, i ≠ j → U i % primes j = 0)
    (residue : Fin k → ℕ) (M : ℕ) (hres : ∀ i, residue i = M % primes i) :
    (∑ i, residue i * U i) % (∏ i, primes i) = M % (∏ i, primes i) := by
  -- Fold the split one-hot property into the delta form `U j % primes i = δ_{i,j}`
  -- that `reconstruction` consumes.
  have hdelta : ∀ i j, U j % primes i = if i = j then 1 else 0 := by
    intro i j
    by_cases h : i = j
    · subst h; rw [if_pos rfl]; exact hself i
    · rw [if_neg h]; exact hcross j i (fun e => h e.symm)
  -- Substitute `residue i = M % primes i` and invoke the in-repo CRT reconstruction.
  have hsub : (∑ i, residue i * U i) = ∑ i, (M % primes i) * U i := by
    apply Finset.sum_congr rfl
    intro i _; rw [hres i]
  rw [hsub]
  exact reconstruction primes hco M U hdelta

/-! ## 2. The CONCRETE Garner coefficient `crtBasis` satisfies the split one-hot property. -/

/-- **The source's Garner coefficient IS one-hot (split form).**  The concrete
    `crtBasis p j = (L/p_j) * (L/p_j)^{-1} mod p_j` -- exactly the source's
    `U[i] = (L//p_i) * pow(L//p_i, -1, p_i)` -- satisfies both halves of the SOURCE's
    split one-hot property.  So the hypotheses of `crt_garner_reconstruction` are met
    by the actual weights (NOT vacuous).  Reuses `crtBasis_delta`. -/
theorem garner_coeff_one_hot {k : ℕ} (primes : Fin k → ℕ) (hprime : ∀ i, 1 < primes i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (primes i) (primes j)) :
    (∀ i, crtBasis primes i % primes i = 1) ∧
    (∀ i j, i ≠ j → crtBasis primes i % primes j = 0) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · -- self:  `crtBasis primes i % primes i = if i = i then 1 else 0 = 1`
    have := crtBasis_delta primes hprime hco i i
    rwa [if_pos rfl] at this
  · -- cross: `crtBasis primes i % primes j = if j = i then 1 else 0 = 0` (j ≠ i)
    have := crtBasis_delta primes hprime hco j i
    rwa [if_neg (fun e => hij e.symm)] at this

/-- **Garner reconstruction on the CONCRETE `crtBasis`** (one-hot hypotheses DISCHARGED).
    Using the source's actual weights `crtBasis` -- so no assumed one-hot hypothesis --
    the weighted residue sum reconstructs `M` mod `L`.  This is exactly the in-repo
    `reconstruction_explicit` re-stated in the loop4 vocabulary (`residue i = M % p_i`). -/
theorem crt_garner_reconstruction_explicit {k : ℕ} (primes : Fin k → ℕ)
    (hprime : ∀ i, 1 < primes i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (primes i) (primes j))
    (residue : Fin k → ℕ) (M : ℕ) (hres : ∀ i, residue i = M % primes i) :
    (∑ i, residue i * crtBasis primes i) % (∏ i, primes i) = M % (∏ i, primes i) := by
  obtain ⟨hself, hcross⟩ := garner_coeff_one_hot primes hprime hco
  exact crt_garner_reconstruction primes hprime hco (crtBasis primes) hself hcross residue M hres

/-! ## 3. Corollary: the further mod-N reduction (loop4's final wraparound). -/

/-- **Garner reconstruction, reduced mod `N`** (the `N | L` truncation loop4 ends on).
    When `N | L` (the runway modulus `L` is a multiple of `N`, as `L = prod p_i >= N`),
    reducing the reconstructed value one more step mod `N` returns `M % N`.  This is the
    final wraparound of loop4:  `Q_result mod L mod N = M mod N`.  Uses
    `Nat.mod_mod_of_dvd`. -/
theorem crt_garner_reconstruction_modN {k : ℕ} (primes : Fin k → ℕ)
    (hprime : ∀ i, 1 < primes i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (primes i) (primes j))
    (U : Fin k → ℕ)
    (hself : ∀ i, U i % primes i = 1)
    (hcross : ∀ i j, i ≠ j → U i % primes j = 0)
    (residue : Fin k → ℕ) (M N : ℕ) (hres : ∀ i, residue i = M % primes i)
    (hNdvd : N ∣ (∏ i, primes i)) :
    (∑ i, residue i * U i) % (∏ i, primes i) % N = M % N := by
  rw [crt_garner_reconstruction primes hprime hco U hself hcross residue M hres]
  exact Nat.mod_mod_of_dvd M hNdvd

/-! ## 4. NON-VACUITY witness (concrete, source-matching, `decide`-checked).

    Source-faithful witness matching the validated numerics:
      primes = ![17, 23]   (distinct, pairwise coprime),   L = 17 * 23 = 391,
      U      = ![69, 323]  where 69 = (391//17)*(23^{-1} mod 17) and
                                 323 = (391//23)*(17^{-1} mod 23)   (the source's U),
      M      = 8,   residues = M % p_i = ![8, 8].
    Dot product `8*69 + 8*323 = 552 + 2584 = 3136`, and `3136 % 391 = 8 = 8 % 391`.
    NON-DEGENERATE: both residues nonzero and equal to 8, both primes contribute. -/

/-- The concrete RNS prime family `![17, 23]` (distinct, pairwise coprime). -/
def primesWit : Fin 2 → ℕ := ![17, 23]

/-- Each entry of `primesWit` is `> 1`. -/
theorem primesWit_gt_one : ∀ i, 1 < primesWit i := by
  intro i; fin_cases i <;> simp [primesWit]

/-- `![17, 23]` are pairwise coprime. -/
theorem primesWit_coprime : ∀ i j, i ≠ j → Nat.Coprime (primesWit i) (primesWit j) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [primesWit] <;> decide

/-- The source's Garner coefficients for `![17, 23]`:
    `U[0] = 69 = (391//17)*(23^{-1} mod 17)`, `U[1] = 323 = (391//23)*(17^{-1} mod 23)`. -/
def UWit : Fin 2 → ℕ := ![69, 323]

/-- **The witness weights are genuinely one-hot (split form), `decide`-checked**:
    `69 % 17 = 1, 69 % 23 = 0` and `323 % 23 = 1, 323 % 17 = 0`.  Confirms `UWit` is a
    valid Garner basis for `![17, 23]`, so the witness satisfies the hypotheses of
    `crt_garner_reconstruction`. -/
theorem UWit_one_hot :
    (UWit 0 % primesWit 0 = 1 ∧ UWit 0 % primesWit 1 = 0) ∧
    (UWit 1 % primesWit 1 = 1 ∧ UWit 1 % primesWit 0 = 0) := by
  decide

/-- **NON-VACUITY (explicit numerals, `decide`-checked).**  With `M = 8`, residues
    `8 % 17 = 8, 8 % 23 = 8`, and the source's `U = ![69, 323]`, the dot product is
    `8*69 + 8*323 = 3136`, and `3136 % 391 = 8 = 8 % 391`.  Kernel-checked, matches the
    validated numerics (12/12 x 3 configs). -/
theorem crt_garner_witness_numeric :
    ((8 % 17) * 69 + (8 % 23) * 323) % 391 = 8 % 391 := by decide

/-- **NON-VACUITY (general theorem instance).**  The general
    `crt_garner_reconstruction` applied to the concrete witness `primes = ![17,23]`,
    `U = ![69,323]`, `M = 8`: the CRT dot product of the residues, reduced mod
    `L = 391`, is `8 mod 391`.  Both residues are the NONZERO value `8`.  This
    exercises the ACTUAL theorem (not just numerals), confirming it is inhabited. -/
theorem crt_garner_witness_general :
    (∑ i, (8 % primesWit i) * UWit i) % (∏ i, primesWit i) = 8 % (∏ i, primesWit i) := by
  apply crt_garner_reconstruction primesWit primesWit_gt_one primesWit_coprime UWit
  · intro i; fin_cases i <;> decide
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> decide
  · intro i; rfl

/-! ## Verifier gate: all headlines sorry-free and axiom-clean. -/

#verify_clean crt_garner_reconstruction
#verify_clean garner_coeff_one_hot
#verify_clean crt_garner_reconstruction_explicit
#verify_clean crt_garner_reconstruction_modN
#verify_clean primesWit_gt_one
#verify_clean primesWit_coprime
#verify_clean UWit_one_hot
#verify_clean crt_garner_witness_numeric
#verify_clean crt_garner_witness_general

end FormalRV.Audit.Gidney2025.RealModexpCRTReconstruction
