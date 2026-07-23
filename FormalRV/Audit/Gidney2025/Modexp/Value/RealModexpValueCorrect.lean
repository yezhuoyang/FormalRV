/-
  FormalRV.Audit.Gidney2025.RealModexpValueCorrect
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- THE HONEST MODEXP VALUE-CORRECTNESS CAPSTONE.

  One named theorem, EVERY assumption/residual EXPLICIT.  This packages the
  GAP-1 value-correctness of the real gidney2025 modexp circuit into a single
  statement whose hypotheses spell out exactly what is assumed and whose
  conclusion is stated on the LITERAL circuit fold object.

  ## The honest assumption ledger (nothing hidden)

  The gidney2025 modexp inner circuit `perPrimeStepReduced ... Tf ...` is
  TABLE-AGNOSTIC: its loop4 lookup row `Tf : Nat -> Nat -> Nat` is a FREE
  parameter of the gate family (`RealModexpPerPrimeReduced.perPrimeStepReduced`).
  Hence "the precomputed table = the CRT coefficients" is the PAPER'S OWN
  PRECOMPUTE ASSUMPTION (b0), not a provable fact about the circuit's wiring.
  We make it a NAMED, EXPLICIT hypothesis:

    * (b0, THE PAPER'S PRECOMPUTE ASSUMPTION) `hTable : Tf = crtMulTableNat p`
        -- the loop4 lookup table equals the CRT multiplier row
        `Tf j v = v * crtBasis p j` (the classically-precomputed CRT coefficients
        `crtBasis p j = (L/p_j)(L/p_j)^{-1}` are loaded correctly).  This is the
        ONLY place where the circuit's data content is assumed.

    * (hstep, GAP-3 the per-prime carry) the per-prime step preserves the fold's
        carried invariant `crtInvSelf` (each `perPrimeStepReduced` step advances
        the runway accumulator by `Tf j (r_pj j)` mod `trunc` while re-establishing
        `crtInvSelf`).  This is `perPrimeFold_crtFold_value`'s own step obligation.

    * (residue, GAP-1(a)) the residues fed to the fold ARE the modexp residues:
        the fold consumes `r_pj := crtResidueNat p g N m e`
        (`= modexpProd g N m e % p_j`); the tie of this to the REAL loop3 output
        is `RealModexpGap1TableWeld.residue_eq_modexpProd` (carried, not re-proved).

    * (honest R4 config) `2 <= N`, `1 <= m`, `e < 2^m`, primes `1 < p i`,
        pairwise coprime, `N^m <= L = prod p`, residue-fits `< 2^ell`.

    * (Delta_N truncation, B1) the runway accumulator is a banded `% trunc` fold;
        `circuitReducedFold_within_deltaN_uncond` bounds the truncation deviation
        UNCONDITIONALLY by `Delta_N = W * 2^t` on the reduced-table `foldValue`
        object.

  ## What the capstone CONCLUDES (on the LITERAL objects)

  (A) LITERAL perPrimeFold reconstruction (contribution-total form): the REAL
      `perPrimeFold (fun j => perPrimeStepReduced ... Tf ...) t` object
        (i)  preserves `crtInvSelf`, landing accumulator
             `(s0 + Sum_j Tf j (r_pj j)) % trunc`  where the contribution total is
             the circuit's OWN sum;  AND
        (ii) that contribution total, reduced `mod L mod N`, IS `g^e mod N`.
      This is `perPrimeFold_literal_reconstructs_modexp` with `Tf` rewritten by
      the explicit `hTable`.

  (B) Delta_N truncation band (B1): the banded `% trunc` accumulate of the
      reduced CRT table, shifted back by `2^t`, is within `Delta_N` (`modDev N`)
      of the exact per-step-mod-N accumulate.  This accounts for the `% trunc`
      runway wrap UNCONDITIONALLY.

  ## HONEST RESIDUAL (the one hop this capstone does NOT internally weld)

  Conjuncts (A) and (B) live on DIFFERENT accumulator representations:
    * (A)'s literal `perPrimeFold` threads the `crtInvSelf` invariant and its
      accumulator is the SYMBOLIC `(s0 + Sum_j Tf j (r_pj j)) % trunc`;
    * (B)'s `foldValue 0 c W trunc` is the pre-reduced numeric banded fold that
      `modDev_apprAccM` bounds.
  Identifying the (A) symbolic contribution `Tf j (r_pj j)` with (B)'s reduced
  table entry `c j` (so that (A)'s reconstruction and (B)'s Delta_N band are the
  SAME runway value) is the ACCUMULATOR-BRIDGE residual `RESIDUAL-ACC` -- named
  here, NOT internally discharged.  Both legs are proven on their own object; the
  capstone reports them TOGETHER with this bridge as an explicit open hop.

  This is value-correctness MODULO {b0 precompute, hstep, R4 config, Delta_N, and
  the RESIDUAL-ACC accumulator bridge}.  It is NOT unconditional -- and this
  docstring states so.

  ## Reuse (per the REUSE & MODULARITY gate) -- NOTHING re-derived
    * `RealModexpGap1TableWeld.perPrimeFold_literal_reconstructs_modexp`
        (literal-circuit weld, conjuncts i + ii).
    * `RealModexpFoldWeldWrap.circuitReducedFold_within_deltaN_uncond`  (B1 Delta_N).
    * `RealModexpGap1TableWeld.crtFoldContribution_weld_nonvacuity`  (non-vacuity).
  NEW: only the packaging capstone + its non-vacuity witness.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter. ASCII-only.
-/
import FormalRV.Audit.Gidney2025.Modexp.Transport.RealModexpGap1TableWeld
import FormalRV.Audit.Gidney2025.Modexp.Fold.RealModexpFoldWeldWrap
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.RealModexpValueCorrect

open scoped BigOperators
open FormalRV.CFS
open FormalRV.Audit.Gidney2025.RealModexpGap1TableWeld
open FormalRV.Audit.Gidney2025.RealModexpFoldWeldWrap
open FormalRV.Audit.Gidney2025.RealModexpFoldWeld

/-- **★★★ THE HONEST MODEXP VALUE-CORRECTNESS CAPSTONE (Gidney 2025, arXiv:2505.15917).**

    ONE named theorem, EVERY assumption EXPLICIT (see the module docstring for the
    full ledger).  Given

      * (b0, THE PAPER'S PRECOMPUTE ASSUMPTION, explicit) `hTable : Tf = crtMulTableNat p`
        -- the circuit's loop4 lookup table IS the CRT multiplier row (the CRT
        coefficients are correctly precomputed & loaded).  This is the single
        assumption about the circuit's DATA content;
      * (hstep, GAP-3) the per-prime step preserves the carried `crtInvSelf`
        invariant (advancing by `Tf j (r_pj j)` mod `trunc`);
      * (residue, GAP-1(a)) the fed residues are `crtResidueNat p g N m e`
        (`= modexpProd % p_j`, tied to the real loop3 by `residue_eq_modexpProd`);
      * (R4 config) `2<=N`, `1<=m`, `e<2^m`, `1<p i`, coprime, `N^m<=L`, residue-fits;
      * (B1 Delta_N config) `0<N'`, `2^tt<=N'`, reduced table `c j < N'>>tt`,

    the REAL circuit `perPrimeFold (fun j => perPrimeStepReduced obj ... Tf ...) t`
    (whose `Tf` is the paper-precomputed CRT table by `hTable`) satisfies:

      (A.i)  it preserves `crtInvSelf`, landing runway accumulator
             `(s0 + Sum_j Tf j (r_pj j)) % trunc` (the circuit's OWN contribution
             total inside the runway);
      (A.ii) that contribution total, reduced `mod L mod N`, IS `g^e mod N`
             (exact CRT reconstruction, R4);
      (B)    (Delta_N) the pre-reduced runway table `c`'s banded `% trunc'` fold,
             shifted back by `2^tt`, is within `Delta_N = W * 2^tt` (`modDev N'`) of
             the exact per-step-mod-N' accumulate -- accounting the runway `% trunc'`
             wrap UNCONDITIONALLY.

    HONEST RESIDUAL: (A) and (B) live on different accumulator representations;
    identifying (A)'s symbolic `Tf j (r_pj j)` with (B)'s numeric reduced entry
    `c j` (the accumulator bridge `RESIDUAL-ACC`) is NAMED but not internally
    discharged.  So this is value-correctness MODULO {b0, hstep, R4, Delta_N,
    RESIDUAL-ACC} -- NOT unconditional.

    Reuses `perPrimeFold_literal_reconstructs_modexp` (A) and
    `circuitReducedFold_within_deltaN_uncond` (B). -/
theorem gidney2025_modexp_value_correct
    -- circuit / layout parameters (the free table Tf and its layout):
    (obj : Nat → FormalRV.Shor.MeasUncompute.EGate) (Tf : Nat → Nat → Nat)
    (wE wM n numWin3 : Nat)
    (addrBase : Nat → Nat) (ancBase q_start qbase w1 w2 base flagPos trunc : Nat)
    -- number-theory parameters:
    (g e N : Nat) (hN : 2 ≤ N) {m : Nat} (hm : 1 ≤ m) (he : e < 2 ^ m)
    {t : Nat} (p : Fin t → Nat) (hp : ∀ i, 1 < p i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (hL : N ^ m ≤ (Finset.univ.prod p))
    (ell : Nat) (hfit : ∀ j, modexpProd g N m e % p j < 2 ^ ell)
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
    -- (B1 Delta_N config) the pre-reduced runway table + its honest analytic side conditions:
    (c : Nat → Nat) (tt N' W : Nat) (hN' : 0 < N') (h2tN : 2 ^ tt ≤ N')
    (hc : ∀ i, c i < N' / 2 ^ tt) :
    -- (A) the LITERAL perPrimeFold reconstruction (contribution-total form):
    ((∀ s f,
      RealModexpPerPrimeReduced.crtInvSelf (numWin3 * wM) (n + 2) addrBase ancBase q_start qbase
        w1 w2 trunc s f →
      RealModexpPerPrimeReduced.crtInvSelf (numWin3 * wM) (n + 2) addrBase ancBase q_start qbase
        w1 w2 trunc
        ((s + (Finset.range t).sum
            (fun j => Tf j (crtResidueNat p g N m e j))) % trunc)
        (FormalRV.Shor.MeasUncompute.EGate.applyNat
          (FormalRV.Audit.Gidney2025.RealModexpPerPrimeFold.perPrimeFold
            (fun j => RealModexpPerPrimeReduced.perPrimeStepReduced obj wE wM n numWin3
              Tf addrBase ancBase q_start qbase w1 w2 base flagPos trunc j) t) f))
    ∧ (((Finset.range t).sum
          (fun j => Tf j (crtResidueNat p g N m e j)))
          % (Finset.univ.prod p) % N
        = g ^ e % N))
    -- (B) the Delta_N truncation band on the reduced runway fold (B1):
    ∧ (modDev N' (exactAccN (fun i => c i * 2 ^ tt) N' W)
        (foldValue 0 c W (N' / 2 ^ tt) * 2 ^ tt) ≤ W * 2 ^ tt) := by
  refine ⟨?_, circuitReducedFold_within_deltaN_uncond c tt N' W hN' h2tN hc⟩
  -- discharge (A) by rewriting the free table Tf to the paper-precomputed CRT table (b0):
  subst hTable
  exact perPrimeFold_literal_reconstructs_modexp obj wE wM n numWin3 addrBase ancBase
    q_start qbase w1 w2 base flagPos trunc g e N hN hm he p hp hco hL ell hfit hstep

/-! ## Non-vacuity: a live concrete instance where every conjunct fires non-degenerately.

    (A) uses the `![3,5]` (`L=15`), `g=3`, `N=5`, `m=2`, `e=3` family: the modexp
    residue on prime 1 is nonzero (`crtFoldContribution_weld_nonvacuity`), the
    reconstruction target `g^e mod N = 3^3 % 5 = 2 != 0` is NONZERO.  (B) uses the
    GENUINE-WRAP `N'=8`, `tt=0`, `c i = 3`, `W=5` witness (untruncated sum `15 >= 8`,
    banded `7 != 15`, `foldWeldWrap_nonvacuity`).  Both legs non-degenerate. -/

/-- **★ NON-VACUITY of the value-correctness capstone.**  The (A) contribution-total
    reconstruction is exercised at a live two-prime family with a NONZERO residue and
    a NONZERO reconstruction target (`3^3 % 5 = 2 != 0`), and the (B) Delta_N band
    fires in the GENUINE WRAP regime (untruncated sum `15 >= 8 = trunc`, banded value
    `7 != 15`).  Certifies neither leg is a trivial-collapse / vacuous case.  Reuses
    `crtFoldContribution_weld_nonvacuity` (A) + `foldWeldWrap_nonvacuity` (B). -/
theorem gidney2025_modexp_value_correct_nonvacuity :
    -- (A) live contribution total = CRT dot product, NONZERO target:
    (((Finset.range 2).sum
        (fun j => crtMulTableNat ![3, 5] j (crtResidueNat ![3, 5] 3 5 2 3 j))
      = (Finset.univ : Finset (Fin 2)).sum
          (fun i => (modexpProd 3 5 2 3 % (![3, 5] : Fin 2 → Nat) i)
                      * FormalRV.CFS.crtBasis (![3, 5] : Fin 2 → Nat) i))
    ∧ ((3 : Nat) ^ 3 % 5 = 2 ∧ (2 : Nat) ≠ 0))
    -- (B) GENUINE-WRAP Delta_N band non-vacuous:
    ∧ ((8 : Nat) ≤ (Finset.range 5).sum (fun _ : Nat => (3 : Nat))
      ∧ foldValue 0 (fun _ => 3) 5 8 = 7
      ∧ foldValue 0 (fun _ => 3) 5 8 ≠ (Finset.range 5).sum (fun _ : Nat => (3 : Nat))) :=
  ⟨crtFoldContribution_weld_nonvacuity,
   ⟨foldWeldWrap_nonvacuity.1, foldWeldWrap_nonvacuity.2.1, foldWeldWrap_nonvacuity.2.2.1⟩⟩

/-! ## Verifier gate. -/

#verify_clean gidney2025_modexp_value_correct
#verify_clean gidney2025_modexp_value_correct_nonvacuity

end FormalRV.Audit.Gidney2025.RealModexpValueCorrect
