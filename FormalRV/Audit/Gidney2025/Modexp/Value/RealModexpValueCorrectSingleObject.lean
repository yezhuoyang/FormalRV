/-
  FormalRV.Audit.Gidney2025.RealModexpValueCorrectSingleObject
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- THE SINGLE-OBJECT MODEXP VALUE-CORRECTNESS
  CAPSTONE.  Welds the LITERAL `perPrimeFold` EGate half with the number-theory
  single-object (hwrap-free) half, discharging the RESIDUAL-ACC accumulator
  bridge with `residualAcc_reindex`.

  ## Where this sits (closing RESIDUAL-ACC)

  The value-correctness capstone `gidney2025_modexp_value_correct`
  (RealModexpValueCorrect.lean:135) states its two legs on DIFFERENT accumulator
  representations, leaving the accumulator bridge `RESIDUAL-ACC` as a NAMED open
  hop:
    * the LITERAL `EGate.applyNat (perPrimeFold ..)` object lands accumulator
      `(s0 + Sum_{j<t} Tf j (r_pj j)) % trunc` -- the circuit's OWN symbolic
      contribution total (with `Tf := crtMulTableNat p` by the b0 precompute
      assumption `hTable`, `r_pj := crtResidueNat p g N m e`);
    * the Delta_N truncation band rode on a SEPARATE numeric flat accumulator.

  `residualAcc_reindex` (RealModexpResidualAccReindex.lean) is exactly the
  identification the RESIDUAL-ACC hop asked for:
      Sum_{j<t} crtMulTableNat p j (crtResidueNat p g N m e j)
        = exactAcc (crtFlat p (modexpProd g N m e) ell) (t*ell)  =: Ve.
  So once `Tf` is rewritten to `crtMulTableNat p` (b0), the EGate half's SYMBOLIC
  contribution sum IS the numeric flat accumulator `Ve` that the single-object
  (hwrap-free) Delta_N half characterises.

  ## What this file does

  ONE named theorem `gidney2025_modexp_value_correct_single_object` combining all
  three confirmed pieces on the ONE object `Ve`:

    * (A.i)  the LITERAL `EGate.applyNat (perPrimeFold (fun j => perPrimeStepReduced
             obj .. (crtMulTableNat p) ..) t) f` preserves `crtInvSelf`, landing
             accumulator `(s0 + Ve) % trunc`     [EGate half, sum rewritten to Ve];
    * (A.ii) `Ve % L % N = g^e % N`               [EGate half, reindexed to Ve];
    * (iii)  the accumulator-side truncated flat object `apprAcc (crtFlat ..) tbits
             (t*ell)` is within `Delta_N = (t*ell)*2^tbits` of `Ve`
                                          [single-object half, ARROW 2 acc side];
    * (iv)   the ADDEND-side per-step-mod truncated flat object
             `apprAccM (crtFlatModL ..) tbits N (t*ell) * 2^tbits` is within
             `WrapN + (t*ell)*2^tbits` of `Ve`, with the mod-L wrap
             `WrapN := wrapPeriods p V ell Lmod * modDev N Lmod 0` a COMPUTED
             Assumption-1 term (hwrap-FREE)  [single-object half, ARROW 2 addend].

  The LITERAL `perPrimeFold` EGate object stays in the statement (A.i): this is
  what makes it the EGate-LEVEL single-object form -- the circuit's own fold, its
  own accumulator, now welded numerically to `Ve`.

  ## RESIDUAL-ACC is DISCHARGED here (not merely named)

  The capstone's NAMED open hop (identify (A)'s symbolic `Tf j (r_pj j)` sum with
  the numeric `Ve`) is closed by `residualAcc_reindex`: after `subst hTable` the
  sum is over `crtMulTableNat p`, and `residualAcc_reindex` rewrites it to `Ve`.
  Both (A.i)'s accumulator and (A.ii)'s reduction inherit that rewrite, so the
  EGate half and the single-object Delta_N half now share ONE accumulator.

  ## THE FINAL VALUE-CORRECTNESS LEDGER (honest, explicit)

  This is value-correctness MODULO exactly:
    * (b0 hTable) the loop4 table IS the CRT multiplier row (paper precompute);
    * (hstep) the per-prime step preserves the carried `crtInvSelf` (GAP-3);
    * (R4/B1 config) `2<=N`, `1<=m`, `e<2^m`, `1<p i`, coprime, `N^m<=L`,
      `0<ell`, residue-fits, `2^tbits<=N`;
    * (Assumption-1) the mod-L wrap is bounded by
      `wrapPeriods p V ell Lmod * modDev N Lmod 0` -- a COMPUTED term, NOT a free
      hypothesis (the `hwrap` bound is DISCHARGED inside).
  RESIDUAL-ACC is NO LONGER in the ledger (discharged by `residualAcc_reindex`).
  It is NOT claimed unconditional: b0/hstep/config/Assumption-1 stay explicit.

  ## Reuse (per the REUSE & MODULARITY gate) -- NOTHING re-derived
    * `RealModexpValueCorrect.gidney2025_modexp_value_correct`
        (the LITERAL perPrimeFold EGate reconstruction + factoring, A.i/A.ii).
    * `RealModexpResidualAccReindex.residualAcc_reindex`  (RESIDUAL-ACC discharge).
    * `RealModexpResidualAccWrap.residualAcc_full_single_object_hwrap_free`
        (the hwrap-free Delta_N band, conjuncts iii + iv).
  NEW: only the packaging weld + its non-vacuity witness.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter. ASCII-only.
-/
import FormalRV.Audit.Gidney2025.Modexp.Value.RealModexpValueCorrect
import FormalRV.Audit.Gidney2025.Modexp.Transport.RealModexpResidualAccWrap
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.RealModexpValueCorrectSingleObject

open scoped BigOperators
open FormalRV.CFS
open FormalRV.Audit.Gidney2025.RealModexpGap1TableWeld
open FormalRV.Audit.Gidney2025.RealModexpFoldWeldWrap
open FormalRV.Audit.Gidney2025.RealModexpFoldWeld
open FormalRV.Audit.Gidney2025.RealModexpTruncBound
open FormalRV.Audit.Gidney2025.RealModexpResidualAccReindex
open FormalRV.Audit.Gidney2025.RealModexpResidualAccArrow2
open FormalRV.Audit.Gidney2025.RealModexpResidualAccWrap
open FormalRV.Audit.Gidney2025.RealModexpValueCorrect

/-- **★★★ THE SINGLE-OBJECT MODEXP VALUE-CORRECTNESS CAPSTONE (Gidney 2025, arXiv:2505.15917).**

    ONE named theorem welding the three confirmed halves on the SINGLE flat
    accumulator `Ve := exactAcc (crtFlat p (modexpProd g N m e) ell) (t*ell)`.  The
    LITERAL `perPrimeFold` EGate object stays in the statement (conjunct A.i).

    Given the honest ledger
      * (b0 hTable) `Tf = crtMulTableNat p`             -- paper precompute (data content);
      * (hstep) the per-prime step preserves `crtInvSelf` (GAP-3);
      * (R4/B1 config) `2<=N`, `1<=m`, `e<2^m`, `1<p i`, coprime, `N^m<=L`, `0<ell`,
        residue-fits, `2^tbits<=N`;
    the REAL circuit `perPrimeFold (fun j => perPrimeStepReduced obj .. Tf ..) t`
    (whose `Tf` is the CRT table by `hTable`) satisfies, on the ONE object `Ve`:

      (A.i)  it preserves `crtInvSelf`, landing accumulator `(s0 + Ve) % trunc`
             -- the circuit's OWN contribution total, NOW identified with the numeric
             flat accumulator `Ve` via `residualAcc_reindex` (RESIDUAL-ACC discharged);
      (A.ii) `Ve % L % N = g^e % N`                        [exact CRT reconstruction];
      (iii)  the accumulator-side truncated flat object `apprAcc (crtFlat ..) tbits
             (t*ell)` is within `Delta_N = (t*ell)*2^tbits` of `Ve`  [ARROW 2 acc side];
      (iv)   the ADDEND-side per-step-mod truncated flat object
             `apprAccM (crtFlatModL ..) tbits N (t*ell) * 2^tbits` is within
             `wrapPeriods p V ell Lmod * modDev N Lmod 0 + (t*ell)*2^tbits` of `Ve`
             -- the mod-L wrap is a COMPUTED Assumption-1 term, hwrap-FREE
                                                                    [ARROW 2 addend side].

    RESIDUAL-ACC (the accumulator bridge) is DISCHARGED here by `residualAcc_reindex`
    (not merely named).  Value-correctness MODULO {b0, hstep, R4/B1 config,
    Assumption-1 mod-L wrap}; NOT claimed unconditional.

    Reuses `gidney2025_modexp_value_correct` (A.i/A.ii on the LITERAL EGate),
    `residualAcc_reindex` (RESIDUAL-ACC), and
    `residualAcc_full_single_object_hwrap_free` (iii/iv, hwrap-free). -/
theorem gidney2025_modexp_value_correct_single_object
    -- circuit / layout parameters (the free table Tf and its layout):
    (obj : Nat → FormalRV.Shor.MeasUncompute.EGate) (Tf : Nat → Nat → Nat)
    (wE wM n numWin3 : Nat)
    (addrBase : Nat → Nat) (ancBase q_start qbase w1 w2 base flagPos trunc : Nat)
    -- number-theory parameters:
    (g e N : Nat) (hN : 2 ≤ N) {m : Nat} (hm : 1 ≤ m) (he : e < 2 ^ m)
    {t : Nat} (p : Fin t → Nat) (hp : ∀ i, 1 < p i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (hL : N ^ m ≤ (Finset.univ.prod p))
    (ell : Nat) (hell : 0 < ell) (hfit : ∀ j, modexpProd g N m e % p j < 2 ^ ell)
    -- (b0) THE PAPER'S PRECOMPUTE ASSUMPTION (explicit): the loaded table IS the CRT table:
    (hTable : Tf = crtMulTableNat p)
    -- (hstep) the per-prime carried-invariant discharge (with the paper table baked in):
    (hstep : ∀ j s f,
        RealModexpPerPrimeReduced.crtInvSelf (numWin3 * wM) (n + 2) addrBase ancBase q_start qbase
          w1 w2 trunc s f →
        RealModexpPerPrimeReduced.crtInvSelf (numWin3 * wM) (n + 2) addrBase ancBase q_start qbase
          w1 w2 trunc
          ((s + crtMulTableNat p j (crtResidueNat p g N m e j)) % trunc)
          (FormalRV.Shor.MeasUncompute.EGate.applyNat
            (RealModexpPerPrimeReduced.perPrimeStepReduced obj wE wM n numWin3 (crtMulTableNat p)
              addrBase ancBase q_start qbase w1 w2 base flagPos trunc j) f))
    -- (B1 Delta_N config) the truncation bit-width and its honest side condition:
    (tbits : Nat) (h2t : 2 ^ tbits ≤ N)
    -- (Assumption-1) the mod-L reband modulus:
    (Lmod : Nat) :
    -- (A.i) the LITERAL perPrimeFold EGate, accumulator now (s0 + Ve) % trunc:
    ((∀ s f,
      RealModexpPerPrimeReduced.crtInvSelf (numWin3 * wM) (n + 2) addrBase ancBase q_start qbase
        w1 w2 trunc s f →
      RealModexpPerPrimeReduced.crtInvSelf (numWin3 * wM) (n + 2) addrBase ancBase q_start qbase
        w1 w2 trunc
        ((s + exactAcc (crtFlat p (modexpProd g N m e) ell) (t * ell)) % trunc)
        (FormalRV.Shor.MeasUncompute.EGate.applyNat
          (FormalRV.Audit.Gidney2025.RealModexpPerPrimeFold.perPrimeFold
            (fun j => RealModexpPerPrimeReduced.perPrimeStepReduced obj wE wM n numWin3
              Tf addrBase ancBase q_start qbase w1 w2 base flagPos trunc j) t) f))
    -- (A.ii) that flat accumulator Ve, reduced mod L mod N, IS g^e mod N:
    ∧ (exactAcc (crtFlat p (modexpProd g N m e) ell) (t * ell)
        % (Finset.univ.prod p) % N = g ^ e % N))
    -- (iii) accumulator-side truncated flat object within Delta_N of Ve:
    ∧ (modDev N (exactAcc (crtFlat p (modexpProd g N m e) ell) (t * ell))
        (apprAcc (crtFlat p (modexpProd g N m e) ell) tbits (t * ell))
        ≤ t * ell * 2 ^ tbits)
    -- (iv) ADDEND-side per-step-mod truncated flat object within (computed WrapN) + Delta_N of Ve:
    ∧ (modDev N (exactAcc (crtFlat p (modexpProd g N m e) ell) (t * ell))
        (apprAccM (crtFlatModL p (modexpProd g N m e) ell Lmod) tbits N (t * ell) * 2 ^ tbits)
        ≤ wrapPeriods p (modexpProd g N m e) ell Lmod * modDev N Lmod 0
            + t * ell * 2 ^ tbits) := by
  -- The EGate half (A.i/A.ii) on the LITERAL perPrimeFold, with symbolic sum + factoring:
  have hEGate := gidney2025_modexp_value_correct obj Tf wE wM n numWin3 addrBase ancBase
    q_start qbase w1 w2 base flagPos trunc g e N hN hm he p hp hco hL ell hfit hTable hstep
    -- the (B) leg of the EGate half is on independent numeric params; feed harmless ones
    -- (c := 0, tt := tbits, N' := N, W := 0; hc holds since 2^tbits <= N ==> 0 < N/2^tbits):
    (fun _ => 0) tbits N 0 (by omega) h2t
    (fun _ => Nat.div_pos h2t (Nat.two_pow_pos tbits))
  -- RESIDUAL-ACC: the EGate half's symbolic contribution sum = the numeric flat accumulator Ve.
  have hre : (Finset.range t).sum
        (fun j => Tf j (crtResidueNat p g N m e j))
      = exactAcc (crtFlat p (modexpProd g N m e) ell) (t * ell) := by
    subst hTable
    exact residualAcc_reindex g e N p m ell hell hfit
  -- The single-object (hwrap-free) Delta_N half on Ve (conjuncts iii + iv):
  have hSO := residualAcc_full_single_object_hwrap_free g e N hN hm he p hp hco hL ell hell hfit
    tbits h2t Lmod
  -- Assemble: rewrite the EGate half's sum by RESIDUAL-ACC (hre), then attach iii/iv from hSO.
  refine ⟨⟨?_, ?_⟩, hSO.2.2.1, hSO.2.2.2⟩
  · -- (A.i): rewrite the accumulator sum to Ve.
    rw [← hre]; exact hEGate.1.1
  · -- (A.ii): rewrite the factoring conclusion to Ve.
    rw [← hre]; exact hEGate.1.2

/-! ## Non-vacuity: a live concrete instance where the welded object is exercised. -/

/-- **★ NON-VACUITY of the single-object value-correctness capstone.**  On the live
    `![3,5]` (`L=15`), `g=3`, `N=5`, `m=2`, `e=3`, `ell=4` family: the RESIDUAL-ACC
    reindex identity fires (leg (A)'s per-prime sum EQUALS the flat accumulator `Ve`,
    `crtFoldContribution_weld_nonvacuity`-style with a NONZERO residue on prime 1), the
    reconstruction target `g^e mod N = 3^3 % 5 = 2 != 0` is NONZERO, and the GENUINE
    multi-period mod-L wrap is exercised (`wrapWitSummand`: `crtFlat / L = 2`, two full
    periods dropped -- `residualAcc_wrap_nonvacuity`).  All legs non-degenerate.  Reuses
    `residualAcc_reindex_nonvacuity` (RESIDUAL-ACC) + `residualAcc_wrap_nonvacuity` (wrap). -/
theorem gidney2025_modexp_value_correct_single_object_nonvacuity :
    -- (RESIDUAL-ACC) leg (A)'s per-prime sum EQUALS the flat accumulator Ve, NONZERO target:
    ((Finset.range 2).sum
        (fun j => crtMulTableNat ![3, 5] j (crtResidueNat ![3, 5] 3 5 2 3 j))
      = exactAcc (crtFlat (![3, 5] : Fin 2 → Nat) (modexpProd 3 5 2 3) 4) (2 * 4)
      ∧ (3 : Nat) ^ 3 % 5 = 2 ∧ (2 : Nat) ≠ 0)
    -- (mod-L wrap) a GENUINE multi-period drop (crtFlat / L = 2):
    ∧ ((∑ i ∈ Finset.range 1, wrapWitSummand i / 10) = 2
      ∧ 0 < modDev 7 (∑ i ∈ Finset.range 1, wrapWitSummand i)
                     (∑ i ∈ Finset.range 1, (wrapWitSummand i % 10))) :=
  ⟨⟨residualAcc_reindex_nonvacuity, by decide, by decide⟩,
   ⟨residualAcc_wrap_nonvacuity.2.2.1, residualAcc_wrap_nonvacuity.2.2.2.1⟩⟩

/-! ## Verifier gate. -/

#verify_clean gidney2025_modexp_value_correct_single_object
#verify_clean gidney2025_modexp_value_correct_single_object_nonvacuity

end FormalRV.Audit.Gidney2025.RealModexpValueCorrectSingleObject
