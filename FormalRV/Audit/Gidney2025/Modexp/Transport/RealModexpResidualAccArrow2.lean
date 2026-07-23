/-
  FormalRV.Audit.Gidney2025.RealModexpResidualAccArrow2
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- RESIDUAL-ACC ARROW 2 (the b2 / Delta_N
  truncation leg of the "close-the-two-value-legs" bridge).

  ## Where this sits (the honest MAP, mirrored in ASSEMBLY_MAP.md sec "RESIDUAL-ACC + b2")

  The value-correctness capstone couples leg (A) (the LITERAL `perPrimeFold`
  exact-multiplier PER-PRIME sum) with leg (B) (the reduced RUNWAY band) in TWO
  arrows:

      S_A (A, per-prime EXACT multiplier)
       --[ARROW 1 REINDEX, residualAcc_reindex : PROVEN]-->
      exactAcc (crtFlat p V ell) (t*ell)          (exact FLAT accumulator)
       --[ARROW 2 TRUNCATION, this file, feeding Delta_N]-->
      truncated FLAT accumulator                  (the circuit's Vtilde)

  ARROW 1 (the reindex) is closed in `RealModexpResidualAccReindex.lean`:
  leg (A)'s symbolic per-prime accumulator IS the exact FLAT accumulator
  `exactAcc (crtFlat p V ell) (t*ell)`.

  THIS FILE closes ARROW 2 on the ACCUMULATOR side -- the SAME `crtFlat` object
  ARROW 1 lands, truncated as the circuit truncates it -- as a clean integer
  Delta_N bound, and WELDS it with ARROW 1 into ONE object:

    * `residualAcc_b2_deviation` -- the truncated FLAT accumulate
      `apprAcc (crtFlat p V ell) tbits (t*ell)` (= the circuit's Vtilde: drop the
      low `tbits` of the running sum after each of the `t*ell` adds) deviates from
      the EXACT flat accumulate `exactAcc (crtFlat p V ell) (t*ell)` by at most
      `Delta_N = (t*ell)*2^tbits` in the `modDev` metric.  A DIRECT instance of the
      REUSED CFS deviation ledger `modDev_truncAcc` -- NO hand-rolled induction.

    * `residualAcc_b2_deviation_normalized` -- the paper's normalised form
      `Delta_N / N <= (t*ell) / 2^f` under `2^(tbits+f) <= N` (eq:modevbound).

    * `residualAcc_single_object` -- the STRENGTHENED single-object capstone: the
      LITERAL leg-(A) `perPrimeFold` per-prime sum (i) EQUALS the exact FLAT
      accumulator, (ii) reduced `mod L mod N` is `g^e % N`, AND (iii) is within
      `Delta_N` of the circuit's truncated flat accumulate.  So both legs live on
      ONE flat accumulator `exactAcc (crtFlat p V ell) (t*ell)`, and the truncation
      band is a bound ON THAT SAME OBJECT -- no separate B abstract table.

    * `cReduced_lift_lt_N` -- a GENERIC reusable per-entry fact for the ADDEND-side
      completion (L8): the band-reduced table addend `cReduced * 2^tbits` is `< N`
      (the truncated-modulus reband), the load-bearing input the summed addend
      deviation needs.

  ## HONEST RESIDUAL (the precise remaining induction, NOT closed here)
  ARROW 2 has TWO faces feeding the SAME Delta_N budget:
    (acc side)   truncate the RUNNING SUM per step  -- CLOSED here via modDev_truncAcc.
    (addend side) truncate + `mod L mod N` reband each ADDEND (cBracket -> cReduced),
                  then per-step-mod the accumulator (leg B's exactAccN / foldValue).
  The addend side is the substantial M2e induction: `cReduced` carries its own band
  `% (N>>t)` (NOT a plain `truncShift`: `B/2^t < N/2^t` FAILS when `2^t` does not
  divide `N`, e.g. N=5,t=1,B=4 gives 2=2), so `cReduced != truncShift(bracket)/2^t`
  in general.  Summing that per-entry band deviation over `t*ell` terms into
  `Delta_N` is the ~600-800L pole (it reuses the SAME modDev triangle/translation
  machinery `modDev_apprAccM` uses on the wrap side).  `cReduced_lift_lt_N` +
  `cReduced_lt` (ReducedTable) supply the per-entry inputs; the summed bound is the
  residual.  This file closes the accumulator-side Delta_N (the object ARROW 1 lands)
  and the single-object weld; the addend-side summed band deviation is the named M2e
  residual.

  ## Reuse (per the REUSE & MODULARITY gate) -- NOTHING re-derived
    * `FormalRV.CFS.modDev_truncAcc` / `modDev_truncAcc_normalized` (CFS ledger)
        -- the generic `Delta_N <= A*2^t` (resp. normalised) truncated-accumulate bound.
    * `RealModexpResidualAccReindex.residualAcc_reindex_factors` (ARROW 1 + factoring).
    * `RealModexpReducedTable.cReduced_lt` (per-entry band, for `cReduced_lift_lt_N`).
  NEW GENERIC (reusable): `cReduced_lift_lt_N`.  NEW (welds): `residualAcc_b2_deviation`,
    `residualAcc_b2_deviation_normalized`, `residualAcc_single_object`.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter. ASCII-only.
-/
import FormalRV.Audit.Gidney2025.Modexp.Transport.RealModexpResidualAccReindex
import FormalRV.Audit.Gidney2025.Modexp.Assembly.RealModexpTruncBound
import FormalRV.Audit.Gidney2025.Modexp.Assembly.RealModexpReducedTable
import FormalRV.Shor.CFS.TruncatedDeviation
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.RealModexpResidualAccArrow2

open scoped BigOperators
open FormalRV.CFS
open FormalRV.Audit.Gidney2025.RealModexpCRT
open FormalRV.Audit.Gidney2025.RealModexpTruncBound
open FormalRV.Audit.Gidney2025.RealModexpGap1TableWeld
open FormalRV.Audit.Gidney2025.RealModexpReducedTable
open FormalRV.Audit.Gidney2025.RealModexpResidualAccReindex

/-! ## 0. GENERIC per-entry addend fact (L8 input for the ADDEND-side completion). -/

/-- **GENERIC, reusable (L8 input)**: the band-reduced table addend `cReduced * 2^t`
    is `< N` -- the truncated-modulus reband.  Because `cReduced p N t j k < N >> t`
    (`cReduced_lt`), lifting by `2^t` keeps it under `(N>>t)*2^t <= N`.  This is the
    per-entry bound the ADDEND-side summed Delta_N deviation (the M2e residual) needs;
    stated generically over any prime family / modulus / (j,k). -/
theorem cReduced_lift_lt_N {s : Nat} (p : Fin s → Nat) (N t : Nat) (j : Fin s) (k : Nat)
    (hM : 0 < N / 2 ^ t) : cReduced p N t j k * 2 ^ t < N := by
  have h := cReduced_lt p N t j k hM
  calc cReduced p N t j k * 2 ^ t < (N / 2 ^ t) * 2 ^ t :=
        (Nat.mul_lt_mul_right (Nat.two_pow_pos t)).mpr h
    _ ≤ N := Nat.div_mul_le_self N (2 ^ t)

/-! ## 1. ARROW 2 (accumulator side): the Delta_N truncation bound on the flat object. -/

/-- **★★ RESIDUAL-ACC ARROW 2 (accumulator-side Delta_N).**  The circuit's TRUNCATED
    flat accumulate `apprAcc (crtFlat p V ell) tbits (t*ell)` (= `Vtilde`: after each
    of the `t*ell` adds, drop the low `tbits` bits of the running sum) deviates from
    the EXACT flat accumulate `exactAcc (crtFlat p V ell) (t*ell)` -- the SAME object
    ARROW 1 (`residualAcc_reindex`) identifies leg (A)'s per-prime sum with -- by at
    most `Delta_N = (t*ell)*2^tbits` in the `modDev` metric.

    This is the SECOND arrow of the RESIDUAL-ACC coupling on the accumulator side: it
    bounds the truncation between the exact flat accumulator and the circuit's
    truncated one, closing the truncation leg the capstone's `Delta_N` budget carries.
    A DIRECT instance of the REUSED CFS ledger `modDev_truncAcc` at `A := t*ell`,
    summand `s := crtFlat p V ell` -- NO hand-rolled truncation induction. -/
theorem residualAcc_b2_deviation
    (V N : Nat) (hN : 0 < N) {t : Nat} (p : Fin t → Nat) (ell tbits : Nat) :
    modDev N (exactAcc (crtFlat p V ell) (t * ell))
      (apprAcc (crtFlat p V ell) tbits (t * ell)) ≤ t * ell * 2 ^ tbits :=
  modDev_truncAcc N hN (crtFlat p V ell) tbits (t * ell)

/-- **★ RESIDUAL-ACC ARROW 2, normalised (eq:modevbound).**  Under `2^(tbits+f) <= N`
    (the paper's `tbits = len N - f`), the normalised deviation of the truncated flat
    accumulate from the exact one is at most `(t*ell) / 2^f` -- the paper's
    `Delta_N / N <= |P|*ell*2^{-f}`.  A DIRECT instance of the REUSED
    `modDev_truncAcc_normalized`. -/
theorem residualAcc_b2_deviation_normalized
    (V N : Nat) (hN : 0 < N) {t : Nat} (p : Fin t → Nat) (ell tbits f : Nat)
    (htf : 2 ^ (tbits + f) ≤ N) :
    (modDev N (exactAcc (crtFlat p V ell) (t * ell))
        (apprAcc (crtFlat p V ell) tbits (t * ell)) : ℚ) / N
      ≤ (t * ell : ℕ) / 2 ^ f :=
  modDev_truncAcc_normalized N hN (crtFlat p V ell) tbits f t ell htf

/-! ## 2. THE STRENGTHENED SINGLE-OBJECT CAPSTONE (weld ARROW 1 + ARROW 2). -/

/-- **★★★ RESIDUAL-ACC SINGLE OBJECT (the strengthened value-correctness form).**
    Welding ARROW 1 (`residualAcc_reindex_factors`) with ARROW 2
    (`residualAcc_b2_deviation`), the LITERAL leg-(A) `perPrimeFold` per-prime
    contribution sum:

      (i)   EQUALS the exact FLAT accumulator `exactAcc (crtFlat p V ell) (t*ell)`
            (`V := modexpProd g N m e`)                       [ARROW 1: reindex]
      (ii)  reduced `mod L mod N` is `g^e % N`                 [exact CRT factoring]
      (iii) is within `Delta_N = (t*ell)*2^tbits` of the circuit's TRUNCATED flat
            accumulate `apprAcc (crtFlat p V ell) tbits (t*ell)`    [ARROW 2: truncation]

    So BOTH legs of the value-correctness capstone live on ONE flat accumulator, and
    the truncation band is a `modDev` bound ON THAT SAME OBJECT.  This is the
    strengthened single-object conclusion the RESIDUAL-ACC hop asked for on the
    accumulator side: leg (A)'s symbolic per-prime reconstruction IS the exact flat
    accumulator, it factors to `g^e % N`, and the circuit's truncated accumulate
    approximates it within the controlled `Delta_N`.

    Assumptions are the honest number-theory ones (`2<=N`, `1<=m`, `e<2^m`, primes,
    coprime, `N^m<=L`, `0<ell`, residues fit) -- NO extra structural hypothesis.
    Reuses BOTH welds; no re-derivation. -/
theorem residualAcc_single_object
    (g e N : Nat) (hN : 2 ≤ N) {m : Nat} (hm : 1 ≤ m) (he : e < 2 ^ m)
    {t : Nat} (p : Fin t → Nat) (hp : ∀ i, 1 < p i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (hL : N ^ m ≤ (Finset.univ.prod p))
    (ell : Nat) (hell : 0 < ell)
    (hfit : ∀ j, modexpProd g N m e % p j < 2 ^ ell) (tbits : Nat) :
    -- (i) leg (A)'s per-prime sum = the exact flat accumulator:
    ((Finset.range t).sum
        (fun j => crtMulTableNat p j (crtResidueNat p g N m e j))
      = exactAcc (crtFlat p (modexpProd g N m e) ell) (t * ell))
    -- (ii) the exact flat accumulator factors: % L % N = g^e % N:
    ∧ (exactAcc (crtFlat p (modexpProd g N m e) ell) (t * ell)
        % (Finset.univ.prod p) % N = g ^ e % N)
    -- (iii) ARROW 2: the circuit's truncated flat accumulate is within Delta_N:
    ∧ (modDev N (exactAcc (crtFlat p (modexpProd g N m e) ell) (t * ell))
        (apprAcc (crtFlat p (modexpProd g N m e) ell) tbits (t * ell))
        ≤ t * ell * 2 ^ tbits) := by
  have hfac := residualAcc_reindex_factors g e N hN hm he p hp hco hL ell hell hfit
  exact ⟨hfac.1, hfac.2,
    residualAcc_b2_deviation (modexpProd g N m e) N (by omega) p ell tbits⟩

/-! ## 2b. ARROW 2, ADDEND SIDE -- the per-step-mod truncation of the mod-L GATED bracket.

    The accumulator-side arrow (section 1/2) rides on the CFS `apprAcc` (`>>t <<t` of the
    RUNNING SUM, NO per-step mod).  The PHYSICALLY looked-up circuit fold instead accumulates
    the PRE-REBANDED table `cReduced` per-step-mod the TRUNCATED modulus `N>>t`.  The
    per-step-mod truncated accumulator that models THAT is the CFS `apprAccM`, whose
    UNCONDITIONAL deviation bound `modDev_apprAccM` we REUSE here at the addend-side summand.

    The addend-side summand is the MOD-L GATED bracket
        crtFlatModL p V ell L i := (crtFlat p V ell i) % L
    -- `crtFlat` is the residue-bit-gated EXACT bracket `r_{j,k} * (crtBasis p j * 2^k)`
    (`RealModexpTruncBound.crtFlat_apply`), and `% L` is the per-entry `mod L` reband the
    paper's precomputed table carries (main.tex:396: `[u_j<<k] mod L mod N ...`).

    KEY (per the round directive, NOT the false `cReduced = truncShift` shortcut): the
    addend-side truncation leg reduces DIRECTLY to `modDev_apprAccM` at `s := crtFlatModL`,
    `A := t*ell` -- the per-step-mod `(s i % N)/2^t` mod `N>>t` accumulate IS the paper's
    `cReduced`-flat accumulator (each addend already `< N>>t`, `cReduced_lt`), so NO
    hand-rolled per-entry-band induction is needed for the TRUNCATION face.  What is NOT a
    truncation is the outer `mod L` wraparound (`exactAcc crtFlat` = RAW bracket sum, vs
    `exactAccN crtFlatModL` = the `mod L`-reband summed per-step-mod-N): that is the SEPARATE
    `A*modDev N L 0` term (the mod-L wrap arrow, `crtRawSum_wrap_le_modulus_dev`), NOT part of
    the `Delta_N = A*2^tbits` truncation budget.  Named as a hypothesis below. -/

/-- The ADDEND-side summand: the residue-bit-gated bracket `crtFlat` reduced `mod L` (the
    per-entry `mod L` reband the paper's precomputed table `cReduced` carries).  Because
    `crtFlat i = r_{j,k} * (crtBasis p j * 2^k)` with `r in {0,1}`, this is the gated
    `(crtBasis p j * 2^k) % L` (or `0` when the residue bit is clear). -/
noncomputable def crtFlatModL {t : Nat} (p : Fin t → Nat) (V ell L : Nat) (i : Nat) : Nat :=
  (crtFlat p V ell i) % L

/-- **★★ ARROW 2, ADDEND-SIDE TRUNCATION LEG (reduces to `modDev_apprAccM`).**  The
    per-step-mod truncated accumulate of the mod-L GATED bracket -- i.e. the paper's
    `cReduced`-flat accumulator `apprAccM crtFlatModL tbits N (t*ell)` (each addend already
    band-reduced `< N>>tbits`), shifted back by `2^tbits` -- deviates from the EXACT
    per-step-mod-N accumulate `exactAccN crtFlatModL N (t*ell)` of the SAME mod-L brackets by
    at most `Delta_N = (t*ell)*2^tbits` in the `modDev` metric.

    A DIRECT instance of the REUSED UNCONDITIONAL CFS ledger `modDev_apprAccM` at
    `s := crtFlatModL p V ell L`, `A := t*ell` -- NO hand-rolled per-entry-band induction.
    This is the TRUNCATION face of the addend-side (the `>>t mod (N>>t)` reband of each
    looked-up constant); the outer `mod L` wraparound is the SEPARATE arrow below. -/
theorem residualAcc_addend_truncation
    (V N : Nat) (hN : 0 < N) {t : Nat} (p : Fin t → Nat) (ell L tbits : Nat)
    (h2t : 2 ^ tbits ≤ N) :
    modDev N (exactAccN (crtFlatModL p V ell L) N (t * ell))
      (apprAccM (crtFlatModL p V ell L) tbits N (t * ell) * 2 ^ tbits)
      ≤ t * ell * 2 ^ tbits :=
  modDev_apprAccM (crtFlatModL p V ell L) N tbits hN h2t (t * ell)

/-- **★★ ARROW 2, ADDEND SIDE, WELDED (truncation ⊕ mod-L wrap) into the accumulator object.**
    Welding the accumulator-side exact object `exactAcc (crtFlat p V ell) (t*ell)` (the RAW
    bracket sum ARROW 1 lands) with the addend-side `cReduced`-flat accumulator via the
    `modDev` triangle:

      exactAcc (crtFlat ..)        [raw bracket sum, ARROW 1]
        --[mod-L WRAP arrow, `hwrap` : <= WrapN, the A*modDev N L 0 term]-->
      exactAccN (crtFlatModL ..)   [mod-L reband, per-step-mod-N accumulate]
        --[TRUNCATION leg, `residualAcc_addend_truncation` : <= (t*ell)*2^tbits]-->
      apprAccM (crtFlatModL ..) * 2^tbits   [the paper's cReduced-flat accumulator]

    So the LITERAL leg-B `cReduced`-flat accumulate is within `WrapN + (t*ell)*2^tbits` of the
    RAW bracket accumulator (the object ARROW 1 identifies leg (A)'s per-prime sum with).  The
    truncation term reduces to `modDev_apprAccM` (proven here); the `mod L` wrap term `WrapN`
    is the SEPARATE, honestly-named `crtRawSum_wrap_le_modulus_dev` arrow (`= A*modDev N L 0`,
    Assumption-1-bounded), passed as `hwrap` -- it is NOT a `2^tbits` truncation and NOT part
    of the `Delta_N` truncation budget. -/
theorem residualAcc_addend_deviation
    (V N : Nat) (hN : 0 < N) {t : Nat} (p : Fin t → Nat) (ell L tbits : Nat)
    (h2t : 2 ^ tbits ≤ N) (WrapN : Nat)
    (hwrap : modDev N (exactAcc (crtFlat p V ell) (t * ell))
        (exactAccN (crtFlatModL p V ell L) N (t * ell)) ≤ WrapN) :
    modDev N (exactAcc (crtFlat p V ell) (t * ell))
      (apprAccM (crtFlatModL p V ell L) tbits N (t * ell) * 2 ^ tbits)
      ≤ WrapN + t * ell * 2 ^ tbits := by
  calc modDev N (exactAcc (crtFlat p V ell) (t * ell))
          (apprAccM (crtFlatModL p V ell L) tbits N (t * ell) * 2 ^ tbits)
      ≤ modDev N (exactAcc (crtFlat p V ell) (t * ell))
            (exactAccN (crtFlatModL p V ell L) N (t * ell))
          + modDev N (exactAccN (crtFlatModL p V ell L) N (t * ell))
            (apprAccM (crtFlatModL p V ell L) tbits N (t * ell) * 2 ^ tbits) :=
        modDev_triangle N _ _ _ hN
    _ ≤ WrapN + t * ell * 2 ^ tbits := by
        gcongr
        exact residualAcc_addend_truncation V N hN p ell L tbits h2t

/-! ## 2c. THE FULL SINGLE-OBJECT Delta_N VALUE-CORRECTNESS (accumulator ⊕ addend welded).

    Combining `residualAcc_single_object` (accumulator side) with the addend-side triangle
    `residualAcc_addend_deviation` (both riding on the SAME `exactAcc (crtFlat ..)` object),
    the LITERAL leg-(A) per-prime sum EQUALS the raw bracket accumulator, factors to
    `g^e % N`, and BOTH the accumulator-side truncated object AND the addend-side
    `cReduced`-flat object are within their respective controlled deviations of it -- on ONE
    flat accumulator.  The `mod L` wrap term `WrapN` stays honest and explicit. -/

/-- **★★★ RESIDUAL-ACC FULL SINGLE OBJECT (accumulator ⊕ addend, Delta_N value-correctness).**
    On the SINGLE raw bracket accumulator `Ve := exactAcc (crtFlat p (modexpProd g N m e) ell)
    (t*ell)`:

      (i)   leg (A)'s literal per-prime exact-multiplier sum EQUALS `Ve`  [ARROW 1 reindex]
      (ii)  `Ve % L % N = g^e % N`                                        [exact CRT factoring]
      (iii) the accumulator-side truncated object `apprAcc (crtFlat ..) tbits (t*ell)` is
            within `Delta_N = (t*ell)*2^tbits` of `Ve`                    [ARROW 2 acc side]
      (iv)  the ADDEND-side `cReduced`-flat accumulator
            `apprAccM (crtFlatModL ..) tbits N (t*ell) * 2^tbits` -- the PHYSICALLY looked-up
            per-step-mod truncated fold -- is within `WrapN + (t*ell)*2^tbits` of `Ve`
                                                                          [ARROW 2 addend side]

    BOTH truncation faces are welded onto the ONE object leg (A) reindexes to.  Assumptions
    are the honest number-theory ones plus `2^tbits <= N` and the mod-L wrap bound `hwrap`
    (the `A*modDev N L 0` term, Assumption-1-bounded).  Reuses `residualAcc_single_object`
    (which reuses BOTH accumulator welds) + `residualAcc_addend_deviation` (which reduces the
    truncation leg to `modDev_apprAccM`); NO re-derivation.

    ==============================================================================
    MODEL CAVEAT (composability audit wy78rzqy0, cosmetic).  The objects in THIS theorem's
    TYPE are the NUMBER-THEORY MODEL of the fold VALUE (`exactAcc (crtFlat ..)`, `apprAcc`,
    `apprAccM (crtFlatModL ..)`, `modDev`) -- NOT the literal `EGate.applyNat (perPrimeFold ..)`
    circuit object.  Phrases like "the LITERAL leg-(A) per-prime sum" / "the PHYSICALLY
    looked-up ... fold" describe the VALUE the circuit accumulates, which `residualAcc_reindex`
    ties to leg (A)'s per-prime sum.  The EGate-LEVEL claim (the literal `perPrimeFold` object in
    the theorem's type) lives ONLY in `RealModexpValueCorrect.gidney2025_modexp_value_correct`
    conjunct (A.i).  So this file's single-object statement is on the fold-value model; the
    circuit-object tie is via that capstone.
    ============================================================================== -/
theorem residualAcc_full_single_object
    (g e N : Nat) (hN : 2 ≤ N) {m : Nat} (hm : 1 ≤ m) (he : e < 2 ^ m)
    {t : Nat} (p : Fin t → Nat) (hp : ∀ i, 1 < p i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (hL : N ^ m ≤ (Finset.univ.prod p))
    (ell : Nat) (hell : 0 < ell)
    (hfit : ∀ j, modexpProd g N m e % p j < 2 ^ ell) (tbits : Nat) (h2t : 2 ^ tbits ≤ N)
    (Lmod WrapN : Nat)
    (hwrap : modDev N (exactAcc (crtFlat p (modexpProd g N m e) ell) (t * ell))
        (exactAccN (crtFlatModL p (modexpProd g N m e) ell Lmod) N (t * ell)) ≤ WrapN) :
    -- (i) leg (A)'s per-prime sum = the raw bracket accumulator:
    ((Finset.range t).sum
        (fun j => crtMulTableNat p j (crtResidueNat p g N m e j))
      = exactAcc (crtFlat p (modexpProd g N m e) ell) (t * ell))
    -- (ii) it factors: % L % N = g^e % N:
    ∧ (exactAcc (crtFlat p (modexpProd g N m e) ell) (t * ell)
        % (Finset.univ.prod p) % N = g ^ e % N)
    -- (iii) accumulator-side truncated object within Delta_N:
    ∧ (modDev N (exactAcc (crtFlat p (modexpProd g N m e) ell) (t * ell))
        (apprAcc (crtFlat p (modexpProd g N m e) ell) tbits (t * ell))
        ≤ t * ell * 2 ^ tbits)
    -- (iv) ADDEND-side cReduced-flat accumulator within WrapN + Delta_N:
    ∧ (modDev N (exactAcc (crtFlat p (modexpProd g N m e) ell) (t * ell))
        (apprAccM (crtFlatModL p (modexpProd g N m e) ell Lmod) tbits N (t * ell) * 2 ^ tbits)
        ≤ WrapN + t * ell * 2 ^ tbits) := by
  have hbase := residualAcc_single_object g e N hN hm he p hp hco hL ell hell hfit tbits
  refine ⟨hbase.1, hbase.2.1, hbase.2.2, ?_⟩
  exact residualAcc_addend_deviation (modexpProd g N m e) N (by omega) p ell Lmod tbits h2t
    WrapN hwrap

/-! ## 3. NON-VACUITY.

    (a) ARROW 2 with a GENUINE dropped bit (nonzero-but-bounded deviation), on a
        concrete summand mirroring the flat-accumulator shape (`crtFlat` is
        noncomputable -- ZMod inverse -- so we exhibit the generic Delta_N bound on
        a concrete summand with a real dropped bit, at the `t*ell`-term shape).
    (b) The band-reduced addend fact `cReduced_lift_lt_N` fires on a concrete NONZERO
        reduced-table entry (`cReduced ![3,5] 7 0 0 1 = 5 < 7`, lift `= 5 < 7`).
    (c) The ADDEND-side truncation leg fires on a concrete GATED summand with a real
        dropped bit (per-step-mod `apprAccM`, nonzero bounded deviation). -/

/-- Concrete summand `s 0 = 5` (`= 0b101`, odd: the low bit is genuinely dropped by
    `tbits = 1`), zero elsewhere. -/
def arrow2WitSummand : Nat → Nat := fun i => if i = 0 then 5 else 0

/-- **★ NON-VACUITY of ARROW 2 (real dropped bit, bounded nonzero deviation).**  With
    `t*ell = 1` add, `tbits = 1`, `N = 100`: the truncated accumulate
    `apprAcc arrow2WitSummand 1 1 = 4` differs from the exact `exactAcc .. 1 = 5` (the
    low bit `1` is DROPPED), so `modDev 100 5 4 = 1` -- NONZERO -- yet `<= Delta_N =
    1*2^1 = 2`.  A genuine truncation, non-degenerate, satisfying the SAME
    `modDev_truncAcc` engine `residualAcc_b2_deviation` instantiates. -/
theorem residualAcc_b2_nonvacuity :
    exactAcc arrow2WitSummand (1 * 1) = 5 ∧
    apprAcc arrow2WitSummand 1 (1 * 1) = 4 ∧
    0 < modDev 100 (exactAcc arrow2WitSummand (1 * 1))
                   (apprAcc arrow2WitSummand 1 (1 * 1)) ∧
    modDev 100 (exactAcc arrow2WitSummand (1 * 1))
               (apprAcc arrow2WitSummand 1 (1 * 1)) ≤ 1 * 1 * 2 ^ 1 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  exact modDev_truncAcc 100 (by norm_num) arrow2WitSummand 1 (1 * 1)

/-- **★ NON-VACUITY of the band-lift addend fact.**  On the concrete NONZERO reduced
    entry `cReduced ![3,5] 7 0 0 1 = 5` (`crtBasis 0 = 10`, bracket `= 20`,
    `20 % 15 % 7 = 5`, `>>0 = 5`, `% 7 = 5`), the lifted addend `5 * 2^0 = 5 < 7 = N`
    -- the band-reduced addend genuinely sits under the modulus.  NON-DEGENERATE. -/
theorem cReduced_lift_nonvacuity :
    cReduced ![3, 5] 7 0 0 1 * 2 ^ 0 = 5
      ∧ cReduced ![3, 5] 7 0 0 1 * 2 ^ 0 < 7 := by
  refine ⟨?_, ?_⟩
  · unfold cReduced cBracket crtBasis; decide
  · exact cReduced_lift_lt_N ![3, 5] 7 0 0 1 (by decide)

/-- **★ NON-VACUITY of the ADDEND-side TRUNCATION leg (real dropped bit, per-step-mod).**  On a
    concrete GATED summand `s 0 = 5` (`= 0b101`, low bit genuinely dropped by `tbits = 1`), zero
    elsewhere, `N = 100`, `t*ell -> A = 1` add: the paper's per-step-mod truncated accumulate
    `apprAccM s 1 100 1 = 2` (drops the low bit of `5 % 100 = 5`), lifted `* 2^1 = 4`, differs
    from the exact per-step-mod-N accumulate `exactAccN s 100 1 = 5` -- so `modDev 100 5 4 = 1`,
    NONZERO -- yet `<= A*2^tbits = 1*2^1 = 2`.  The SAME `modDev_apprAccM` engine
    `residualAcc_addend_truncation` instantiates, at a genuine truncation.  NON-DEGENERATE. -/
theorem residualAcc_addend_truncation_nonvacuity :
    exactAccN arrow2WitSummand 100 1 = 5 ∧
    apprAccM arrow2WitSummand 1 100 1 = 2 ∧
    apprAccM arrow2WitSummand 1 100 1 * 2 ^ 1 = 4 ∧
    0 < modDev 100 (exactAccN arrow2WitSummand 100 1)
                   (apprAccM arrow2WitSummand 1 100 1 * 2 ^ 1) ∧
    modDev 100 (exactAccN arrow2WitSummand 100 1)
               (apprAccM arrow2WitSummand 1 100 1 * 2 ^ 1) ≤ 1 * 2 ^ 1 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  exact modDev_apprAccM arrow2WitSummand 100 1 (by norm_num) (by norm_num) 1

end FormalRV.Audit.Gidney2025.RealModexpResidualAccArrow2

#verify_clean FormalRV.Audit.Gidney2025.RealModexpResidualAccArrow2.cReduced_lift_lt_N
#verify_clean FormalRV.Audit.Gidney2025.RealModexpResidualAccArrow2.residualAcc_b2_deviation
#verify_clean FormalRV.Audit.Gidney2025.RealModexpResidualAccArrow2.residualAcc_b2_deviation_normalized
#verify_clean FormalRV.Audit.Gidney2025.RealModexpResidualAccArrow2.residualAcc_single_object
#verify_clean FormalRV.Audit.Gidney2025.RealModexpResidualAccArrow2.residualAcc_addend_truncation
#verify_clean FormalRV.Audit.Gidney2025.RealModexpResidualAccArrow2.residualAcc_addend_deviation
#verify_clean FormalRV.Audit.Gidney2025.RealModexpResidualAccArrow2.residualAcc_full_single_object
#verify_clean FormalRV.Audit.Gidney2025.RealModexpResidualAccArrow2.residualAcc_b2_nonvacuity
#verify_clean FormalRV.Audit.Gidney2025.RealModexpResidualAccArrow2.cReduced_lift_nonvacuity
#verify_clean FormalRV.Audit.Gidney2025.RealModexpResidualAccArrow2.residualAcc_addend_truncation_nonvacuity
