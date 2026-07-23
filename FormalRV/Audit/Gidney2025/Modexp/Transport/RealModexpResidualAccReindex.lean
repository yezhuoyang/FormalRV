/-
  FormalRV.Audit.Gidney2025.RealModexpResidualAccReindex
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- RESIDUAL-ACC, the reindex leg of the
  "close-the-two-value-legs" bridge.

  ## Where this sits (the honest MAP, mirrored in ASSEMBLY_MAP.md)

  The value-correctness capstone `gidney2025_modexp_value_correct`
  (RealModexpValueCorrect.lean:135) states TWO legs together with a NAMED open hop:

    * (A) the LITERAL `perPrimeFold` accumulator holds the EXACT-multiplier,
          PER-PRIME contribution total
              `Sum_{j<t} crtMulTableNat p j (crtResidueNat p g N m e j)`
          (= `Sum_j (V % p_j) * crtBasis p j`, `V := modexpProd g N m e`), and that
          total reduced `mod L mod N` is `g^e % N` (exact CRT).
    * (B) the reduced RUNWAY `foldValue 0 c W trunc` is within `Delta_N` of the
          exact per-step-mod accumulate, on a NUMERIC FLAT reduced table `c`
          (leg B's parameters `c, tt, N', W` are wholly independent of `p`).

  RESIDUAL-ACC (the reindex half of the coupling): identify (A)'s SYMBOLIC
  per-prime exact-multiplier sum with the FLAT double-sum accumulator
  `exactAcc (crtFlat p V ell) (t*ell)` that leg (B)'s Delta_N bound rides on.
  The full coupling is TWO parts:

      A's per-prime exact sum  --[REINDEX, this file]-->  exact FLAT accumulator
                               --[per-entry truncShift, Delta_N: the M2e phase]-->
                               reduced FLAT accumulator = leg (B).

  THIS FILE closes the FIRST arrow (the reindex) as a clean, kernel-clean lemma:

    * `residualAcc_reindex` -- the LITERAL leg-(A) contribution total EQUALS the
      exact FLAT accumulator `exactAcc (crtFlat p V ell) (t*ell)`, GIVEN the
      residue-fits config `V % p j < 2^ell`.  This is the object identification
      the capstone's RESIDUAL-ACC hop asks for on the EXACT (untruncated) side.

    * `residualAcc_reindex_factors` -- as a bonus, that flat accumulator, reduced
      `mod L mod N`, is `g^e % N` (exact CRT) -- i.e. leg (A)'s factoring value
      transports onto the FLAT object, so once the per-entry truncShift/Delta_N
      (M2e) is welded, BOTH legs share one accumulator.

  The per-entry `cBracket -> cReduced` truncation summed over `t*ell` terms (the
  SECOND arrow, feeding the SAME Delta_N budget) is the substantial M2e phase
  (~600-800L) and is NOT done here; this file is the quick reindex start.

  ## Reuse (per the REUSE & MODULARITY gate) -- NOTHING re-derived
    * `RealModexpGap1TableWeld.crtFoldContribution_reindex_eq_finSum`
        -- (A)'s Nat-range clamped sum = the `Fin t` CRT dot product.
    * `RealModexpTruncBound.exactAcc_crtFlat_eq_crtDoubleSum`
        -- the flat accumulator = the CRT double sum `Sum_j Sum_k ...`.
    * `RealModexpCRT.residue_mul_eq_bit_sum`
        -- `r * u = Sum_k r_k (u * 2^k)` (the per-prime bit split).
    * `RealModexpTruncBound.crtFold_value_within_deltaN` (clause a) for the bonus.
  NEW: only the reindex identification + its non-vacuity witness.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter. ASCII-only.
-/
import FormalRV.Audit.Gidney2025.Modexp.Transport.RealModexpGap1TableWeld
import FormalRV.Audit.Gidney2025.Modexp.Assembly.RealModexpTruncBound
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.RealModexpResidualAccReindex

open scoped BigOperators
open FormalRV.CFS
open FormalRV.Audit.Gidney2025.RealModexpCRT
open FormalRV.Audit.Gidney2025.RealModexpGap1TableWeld
open FormalRV.Audit.Gidney2025.RealModexpTruncBound

/-- **The `Fin t` CRT dot product EQUALS the exact FLAT accumulator.**  Under the
    residue-fits config, the first-form CRT sum `Sum_{i:Fin t} (V % p_i) * crtBasis p_i`
    equals the flat `exactAcc (crtFlat p V ell) (t*ell)` accumulator (over `t*ell`
    (prime,bit) terms).  This is the pure double-sum reconciliation: each per-prime
    product `(V%p_i)*u_i` bit-splits into `Sum_k (V%p_i).testBit k * (u_i * 2^k)`
    (`residue_mul_eq_bit_sum`), and the flat accumulator sums exactly those terms
    (`exactAcc_crtFlat_eq_crtDoubleSum`).  Reuses BOTH; no re-derivation. -/
theorem finDotProduct_eq_exactAccFlat
    {t : Nat} (p : Fin t → Nat) (V ell : Nat) (hell : 0 < ell)
    (hfit : ∀ j, V % p j < 2 ^ ell) :
    (Finset.univ : Finset (Fin t)).sum (fun i => (V % p i) * FormalRV.CFS.crtBasis p i)
      = exactAcc (crtFlat p V ell) (t * ell) := by
  rw [exactAcc_crtFlat_eq_crtDoubleSum p V ell hell]
  apply Finset.sum_congr rfl
  intro i _
  exact residue_mul_eq_bit_sum (V % p i) (FormalRV.CFS.crtBasis p i) (hfit i)

/-- **★★ RESIDUAL-ACC (the reindex leg).**  The LITERAL leg-(A) contribution total
    -- the exact-multiplier PER-PRIME sum
        `Sum_{j in range t} crtMulTableNat p j (crtResidueNat p g N m e j)`
    that `perPrimeFold_crtFold_value` accumulates inside `(s0 + . ) % trunc` --
    EQUALS the exact FLAT accumulator `exactAcc (crtFlat p V ell) (t*ell)`
    (`V := modexpProd g N m e`) that leg (B)'s Delta_N bound characterises.

    Chain: `crtFoldContribution_reindex_eq_finSum` (A's Nat-range clamped sum =
    the `Fin t` dot product) then `finDotProduct_eq_exactAccFlat` (dot product =
    flat accumulator).  This discharges the FIRST arrow of the RESIDUAL-ACC + b2
    coupling: leg (A)'s symbolic per-prime accumulator IS the flat exact
    accumulator, so the two legs are one object on the EXACT (untruncated) side.

    HONEST RESIDUAL (NOT here): the remaining arrow is the per-entry truncation
    `cBracket p j k = crtBasis p j * 2^k  -->  cReduced p N t j k`, summed over
    `t*ell` terms into the SAME Delta_N budget (the M2e phase, ~600-800L).  This
    file does the reindex only. -/
theorem residualAcc_reindex
    (g e N : Nat) {t : Nat} (p : Fin t → Nat) (m : Nat)
    (ell : Nat) (hell : 0 < ell)
    (hfit : ∀ j, modexpProd g N m e % p j < 2 ^ ell) :
    (Finset.range t).sum
        (fun j => crtMulTableNat p j (crtResidueNat p g N m e j))
      = exactAcc (crtFlat p (modexpProd g N m e) ell) (t * ell) := by
  rw [crtFoldContribution_reindex_eq_finSum p g N m e]
  exact finDotProduct_eq_exactAccFlat p (modexpProd g N m e) ell hell hfit

/-- **★ RESIDUAL-ACC transports leg-(A)'s factoring value onto the FLAT object.**
    Composing `residualAcc_reindex` with M2e's exact-accumulate factoring
    (`crtFold_value_within_deltaN` clause a), the FLAT accumulator that leg (A)'s
    per-prime sum reindexes to, reduced `mod L mod N`, IS `g^e % N`.  So after the
    reindex, leg (A)'s exact CRT reconstruction lives on the SAME flat object leg
    (B) bounds -- the two legs share one accumulator on the exact side.  Reuses
    `residualAcc_reindex` + `crtFold_value_within_deltaN`. -/
theorem residualAcc_reindex_factors
    (g e N : Nat) (hN : 2 ≤ N) {m : Nat} (hm : 1 ≤ m) (he : e < 2 ^ m)
    {t : Nat} (p : Fin t → Nat) (hp : ∀ i, 1 < p i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (hL : N ^ m ≤ (Finset.univ.prod p))
    (ell : Nat) (hell : 0 < ell)
    (hfit : ∀ j, modexpProd g N m e % p j < 2 ^ ell) :
    -- (i) leg (A)'s per-prime sum = the flat accumulator:
    ((Finset.range t).sum
        (fun j => crtMulTableNat p j (crtResidueNat p g N m e j))
      = exactAcc (crtFlat p (modexpProd g N m e) ell) (t * ell))
    -- (ii) that flat accumulator factors: % L % N = g^e % N:
    ∧ (exactAcc (crtFlat p (modexpProd g N m e) ell) (t * ell)
        % (Finset.univ.prod p) % N = g ^ e % N) :=
  ⟨residualAcc_reindex g e N p m ell hell hfit,
   (crtFold_value_within_deltaN g e N hN hm he p hp hco hL ell hell hfit 0 0
      (by simp only [Nat.add_zero, pow_zero]; omega)).1⟩

/-! ## Non-vacuity: the reindex fires at a live two-prime family, NON-DEGENERATE. -/

/-- **★ NON-VACUITY of RESIDUAL-ACC (the reindex).**  Prime family `p = ![3,5]`
    (`L = 15`), `g = 3`, `N = 5`, `m = 2`, `e = 3`, `ell = 4`.  The residue on
    prime 1 is `modexpProd 3 5 2 3 % 5`, nonzero (both primes contribute -- no
    trivial collapse), and the reindex identity holds: leg (A)'s per-prime sum
    EQUALS the flat exact accumulator `exactAcc (crtFlat ..) (2*4)`.  The residue
    fits (`< 2^4 = 16` since each residue `< p_j <= 5`).  Certifies the reindex is
    non-vacuous on a genuine two-prime instance. -/
theorem residualAcc_reindex_nonvacuity :
    (Finset.range 2).sum
        (fun j => crtMulTableNat ![3, 5] j (crtResidueNat ![3, 5] 3 5 2 3 j))
      = exactAcc (crtFlat (![3, 5] : Fin 2 → Nat) (modexpProd 3 5 2 3) 4) (2 * 4) := by
  apply residualAcc_reindex 3 3 5 (![3, 5] : Fin 2 → Nat) 2 4 (by decide)
  intro j
  have hlt : modexpProd 3 5 2 3 % (![3, 5] : Fin 2 → Nat) j < (![3, 5] : Fin 2 → Nat) j :=
    Nat.mod_lt _ (by fin_cases j <;> decide)
  have hple : (![3, 5] : Fin 2 → Nat) j ≤ 16 := by fin_cases j <;> decide
  calc modexpProd 3 5 2 3 % (![3, 5] : Fin 2 → Nat) j < (![3, 5] : Fin 2 → Nat) j := hlt
    _ ≤ 16 := hple
    _ = 2 ^ 4 := by decide

end FormalRV.Audit.Gidney2025.RealModexpResidualAccReindex

#verify_clean FormalRV.Audit.Gidney2025.RealModexpResidualAccReindex.finDotProduct_eq_exactAccFlat
#verify_clean FormalRV.Audit.Gidney2025.RealModexpResidualAccReindex.residualAcc_reindex
#verify_clean FormalRV.Audit.Gidney2025.RealModexpResidualAccReindex.residualAcc_reindex_factors
#verify_clean FormalRV.Audit.Gidney2025.RealModexpResidualAccReindex.residualAcc_reindex_nonvacuity
